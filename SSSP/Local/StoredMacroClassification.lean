import SSSP.Local.StateGraph
import SSSP.Primitives.ScaledBottleneckIndex
import SSSP.Primitives.DependentTable

/-! Constant-cost macro classification from cached packed owner identifiers and
an actual scaled reconstruction-tree index. The semantic bottleneck appears
only in correctness certificates. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

structure StoredOwnerBottleneck {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (D : OwnerDecomp G T b) (factor : ℕ) where
  count : ℕ
  size : ℕ
  index : KruskalMergeIndex count size
  packedOwner : Fin G.n → Fin count
  owner_injective : ∀u v,packedOwner u=packedOwner v ↔ D.owner u=D.owner v
  exact : ∀u v,(index.queryReal (packedOwner u) (packedOwner v)).val=
    (factor : ℝ)^3*D.sigma (D.owner u) (D.owner v)

noncomputable def readStoredMacroFlag {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} {factor : ℕ}
    (input : StoredOwnerBottleneck D factor) (e : Fin G.m) :
    Comp {flag : Bool // flag=decide (D.owner (G.u e)≠D.owner (G.v e) ∧
      G.w e≤(factor : ℝ)^3*D.sigma (D.owner (G.u e)) (D.owner (G.v e)))} := by
  let u:=Comp.emit .arrayRead (G.u e)
  let v:=Comp.emit .arrayRead (G.v e)
  let pu:=Comp.emit .arrayRead (input.packedOwner u.val)
  let pv:=Comp.emit .arrayRead (input.packedOwner v.val)
  let different:=Comp.emit .wordCmp (decide (pu.val≠pv.val))
  let limit:=input.index.queryReal pu.val pv.val
  let weight:=Comp.emit .arrayRead (G.w e)
  let small:=Comp.realLe weight.val limit.val
  let flag:=Comp.emit .wordBit (different.val && small.val)
  have he : flag.val=decide (D.owner (G.u e)≠D.owner (G.v e) ∧
      G.w e≤(factor : ℝ)^3*D.sigma (D.owner (G.u e)) (D.owner (G.v e))) := by
    change (decide (input.packedOwner (G.u e)≠input.packedOwner (G.v e)) &&
      decide (G.w e≤(input.index.queryReal (input.packedOwner (G.u e))
        (input.packedOwner (G.v e))).val))=_
    rw [input.exact]
    have hd : (input.packedOwner (G.u e)≠input.packedOwner (G.v e)) ↔
      D.owner (G.u e)≠D.owner (G.v e) := not_congr (input.owner_injective _ _)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,hd]
  exact {
    val :=⟨flag.val,he⟩
    trace :=u.trace++v.trace++pu.trace++pv.trace++different.trace++limit.trace++
      weight.trace++small.trace++flag.trace }

theorem readStoredMacroFlag_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} {factor : ℕ}
    (input : StoredOwnerBottleneck D factor) (e : Fin G.m) :
    (readStoredMacroFlag input e).cost≤20*treeQueryOverhead+15 := by
  have h:=input.index.queryReal_cost (input.packedOwner (G.u e)) (input.packedOwner (G.v e))
  unfold readStoredMacroFlag
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+1+1+1+1+(input.index.queryReal _ _).cost+1+(Comp.realLe _ _).cost+1≤_
  rw [Comp.realLe_cost]
  omega

noncomputable def buildStoredMacroFlags {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} {factor : ℕ}
    (input : StoredOwnerBottleneck D factor) :
    Comp (∀e : Fin G.m,{flag : Bool // flag=decide (D.owner (G.u e)≠D.owner (G.v e) ∧
      G.w e≤(factor : ℝ)^3*D.sigma (D.owner (G.u e)) (D.owner (G.v e)))}) :=
  buildDependentTable (readStoredMacroFlag input)

theorem buildStoredMacroFlags_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} {factor : ℕ}
    (input : StoredOwnerBottleneck D factor) :
    (buildStoredMacroFlags input).cost≤(20*treeQueryOverhead+17)*G.m := by
  rw [buildStoredMacroFlags,buildDependentTable_cost]
  have h : ((List.finRange G.m).map (fun e => (readStoredMacroFlag input e).cost)).sum≤
      ((List.finRange G.m).map (fun _ => 20*treeQueryOverhead+15)).sum :=
    List.sum_le_sum (fun e he => readStoredMacroFlag_cost input e)
  simp only [List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul] at h
  nlinarith

end SSSP.Local
