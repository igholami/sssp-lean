import SSSP.Local.LocalMacroFreeGraph
import SSSP.Local.BlockGeometry
import SSSP.Outer.EmbeddedTreeBlock

/-! Local block closures consume the supplied block MST table and propagate
actual input labels through its rooted tree, then scatter the computed labels. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P))
  (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)

noncomputable def radialBlockEmbed (B : Fin P.numBlocks) (i : Fin (blockSize P B)) : Fin n :=
  index (blockStateEquiv P B i).val

theorem radialBlockEmbed_injective (B : Fin P.numBlocks) :
    Function.Injective (radialBlockEmbed P index B) := by
  intro i j hij
  apply (blockStateEquiv P B).injective
  apply Subtype.ext
  exact index.injective hij

theorem radialBlockEmbed_range (B : Fin P.numBlocks) (v : Fin n) :
    P.blockOf (index.symm v) = B ↔ ∃ i, radialBlockEmbed P index B i = v := by
  constructor
  · intro hv
    let i := (blockStateEquiv P B).symm ⟨index.symm v,hv⟩
    refine ⟨i,?_⟩
    change index (blockStateEquiv P B i).val = v
    rw [show (blockStateEquiv P B i).val = index.symm v from
      congrArg Subtype.val ((blockStateEquiv P B).apply_symm_apply ⟨index.symm v,hv⟩)]
    exact index.apply_symm_apply v
  · rintro ⟨i,rfl⟩
    change P.blockOf (index.symm (index (blockStateEquiv P B i).val)) = B
    rw [index.symm_apply_apply]
    exact (blockStateEquiv P B i).property

theorem radialInternal_macroFree_kind {x y : StateVertex P} {k : ArcKind G.m}
    (ha : P.HasArc x y k) (hfree : k.isMacro = false)
    (hblock : P.InSameBlock x y) : ∃ e, k = .intrastate e := by
  by_cases hi : k.isIntrastate = true
  · cases k with
    | intrastate e => exact ⟨e,rfl⟩
    | _ => simp [ArcKind.isIntrastate] at hi
  · have hni : k.isIntrastate = false := Bool.eq_false_iff.mpr hi
    have hlt := P.macroFree_nonIntrastate_pot_lt ha hfree hni
    have heq := P.inSameBlock_preserves_pot hblock
    rw [heq] at hlt
    exact False.elim (RadialParams.lexLt_irrefl _ hlt)

noncomputable def radialEmbeddedTreeBlock
    (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)
    (B : Fin P.numBlocks) :
    EmbeddedTreeBlock (radialMacroFreeGraph P index arcs)
      (fun v => P.blockOf (index.symm v) = B) := by
  refine {
    graph := blockMultigraph P B
    tree := trees B
    isMST := htrees B
    root := ⟨0,blockSize_pos P B⟩
    embed := radialBlockEmbed P index B
    injective := radialBlockEmbed_injective P index B
    range_iff := radialBlockEmbed_range P index B
    local_arc := ?_
    internal_arc := ?_ }
  · intro i j e he
    apply (radialMacroFreeGraph_mem P index arcs harcs
      (blockStateEquiv P B i).val (blockStateEquiv P B j).val _).mpr
    refine ⟨.intrastate (blockOriginalEdge P B e),blockEdgeStep_hasArc P B i j e he,rfl,?_⟩
    exact blockOriginalEdge_weight P B e
  · intro u v w hu hv he
    obtain ⟨i,hi⟩ := (radialBlockEmbed_range P index B u).mp hu
    obtain ⟨j,hj⟩ := (radialBlockEmbed_range P index B v).mp hv
    subst u
    subst v
    obtain ⟨k,ha,hfree,hw⟩ := (radialMacroFreeGraph_mem P index arcs harcs
      (blockStateEquiv P B i).val (blockStateEquiv P B j).val w).mp he
    have hblock : P.InSameBlock (blockStateEquiv P B i).val (blockStateEquiv P B j).val :=
      (P.blockOf_eq_iff _ _).mp
        ((blockStateEquiv P B i).property.trans (blockStateEquiv P B j).property.symm)
    obtain ⟨e,rfl⟩ := radialInternal_macroFree_kind P ha hfree hblock
    obtain ⟨f,hf,hfw⟩ := blockHasArc_edgeStep P B i j e ha
    exact ⟨i,j,f,rfl,rfl,hf,hfw.trans hw.symm⟩

include harcs in
theorem radialReverseMacroFreeGraph_transpose (u v : Fin n) (w : ℝ) :
    (v,w) ∈ (radialReverseMacroFreeGraph P index arcs).adj u ↔
      (u,w) ∈ (radialMacroFreeGraph P index arcs).adj v := by
  have hr := radialReverseMacroFreeGraph_mem P index arcs harcs (index.symm u) (index.symm v) w
  have hf := radialMacroFreeGraph_mem P index arcs harcs (index.symm v) (index.symm u) w
  have her := congrArg₂
    (fun (a b : Fin n) => (b,w) ∈ (radialReverseMacroFreeGraph P index arcs).adj a)
    (index.apply_symm_apply u) (index.apply_symm_apply v)
  have hef := congrArg₂
    (fun (a b : Fin n) => (b,w) ∈ (radialMacroFreeGraph P index arcs).adj a)
    (index.apply_symm_apply v) (index.apply_symm_apply u)
  exact Eq.mp (congrArg₂ Iff her hef) (hr.trans hf.symm)

noncomputable def radialReverseEmbeddedTreeBlock
    (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)
    (B : Fin P.numBlocks) :
    EmbeddedTreeBlock (radialReverseMacroFreeGraph P index arcs)
      (fun v => P.blockOf (index.symm v) = B) := by
  let N := radialEmbeddedTreeBlock P index arcs harcs trees htrees B
  refine {
    graph := N.graph
    tree := N.tree
    isMST := N.isMST
    root := N.root
    rooted := N.rooted
    embed := N.embed
    injective := N.injective
    range_iff := N.range_iff
    local_arc := ?_
    internal_arc := ?_ }
  · intro i j e he
    apply (radialReverseMacroFreeGraph_transpose P index arcs harcs _ _ _).mpr
    exact N.local_arc j i e (N.graph.edgeStep_symm he)
  · intro u v w hu hv he
    obtain ⟨j,i,e,hj,hi,hstep,hw⟩ := N.internal_arc v u w hv hu
      ((radialReverseMacroFreeGraph_transpose P index arcs harcs _ _ _).mp he)
    exact ⟨i,j,e,hi,hj,N.graph.edgeStep_symm hstep,hw⟩

/-- The two orientations use the same retained MSTs and scatter every computed
local label; no semantic bottleneck array is returned by these operations. -/
noncomputable def closeRadialBlock
    (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)
    (B : Fin P.numBlocks) (labels : Fin n → WithTop ℝ) : Comp (Fin n → WithTop ℝ) :=
  (radialEmbeddedTreeBlock P index arcs harcs trees htrees B).close labels

theorem closeRadialBlock_cost
    (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)
    (B : Fin P.numBlocks) (labels : Fin n → WithTop ℝ) :
    (closeRadialBlock P index arcs harcs trees htrees B labels).cost ≤ 106 * blockSize P B + 4 :=
  (radialEmbeddedTreeBlock P index arcs harcs trees htrees B).close_cost labels

/-- Changing a proof-only region predicate retains all computed graph, tree,
identifier, and query data definitionally. -/
def changeEmbeddedRegion {H : WeightedDigraph} {region : Fin H.k → Prop}
    (N : EmbeddedTreeBlock H region) (region' : Fin H.k → Prop)
    (hregion : ∀ v, region' v ↔ region v) : EmbeddedTreeBlock H region' where
  graph := N.graph
  tree := N.tree
  isMST := N.isMST
  root := N.root
  rooted := N.rooted
  embed := N.embed
  injective := N.injective
  range_iff := fun v => (hregion v).trans (N.range_iff v)
  local_arc := N.local_arc
  internal_arc := fun u v w hu hv => N.internal_arc u v w ((hregion u).mp hu) ((hregion v).mp hv)

noncomputable def radialStoredEmbeddedTreeBlock
    (block : StateVertex P → Fin P.numBlocks) (hblock : ∀ x, block x = P.blockOf x)
    (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)
    (B : Fin P.numBlocks) :
    EmbeddedTreeBlock (radialMacroFreeGraph P index arcs)
      (fun v => block (index.symm v) = B) :=
  changeEmbeddedRegion (radialEmbeddedTreeBlock P index arcs harcs trees htrees B)
    (fun v => block (index.symm v) = B) (by intro v; rw [hblock])

noncomputable def radialStoredReverseEmbeddedTreeBlock
    (block : StateVertex P → Fin P.numBlocks) (hblock : ∀ x, block x = P.blockOf x)
    (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)
    (B : Fin P.numBlocks) :
    EmbeddedTreeBlock (radialReverseMacroFreeGraph P index arcs)
      (fun v => block (index.symm v) = B) :=
  changeEmbeddedRegion (radialReverseEmbeddedTreeBlock P index arcs harcs trees htrees B)
    (fun v => block (index.symm v) = B) (by intro v; rw [hblock])

end SSSP.Local
