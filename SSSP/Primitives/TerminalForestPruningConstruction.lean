import SSSP.Primitives.TerminalForestPruningDenseCopy
import SSSP.Primitives.KeptForestCost
import SSSP.Primitives.KeptForestProperties
import SSSP.Primitives.PackedForestLCA
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical

structure TerminalPrunedForest {rawK states : ℕ} (F : RootedForest rawK)
    (terminal : Fin states→Fin rawK) (rawHeight : Fin rawK→ℝ) where
  packing : RetainedPacking F terminal
  rewired : KeptForest.ComputedKeptForest F packing.marks.retained
  forest : RootedForest packing.size
  height : Fin packing.size→ℝ
  parent_embed : ∀i,(forest.parent i).map packing.embed=rewired.forest.parent (packing.embed i)
  depth_embed : ∀i,forest.depth i=rewired.forest.depth (packing.embed i)
  height_eq : ∀i,height i=rawHeight (packing.embed i)

noncomputable def buildPrunedForestWithPacking {rawK states : ℕ} {F : RootedForest rawK}
    {terminal : Fin states→Fin rawK} (data : RetainedPacking F terminal)
    (rewired : KeptForest.ComputedKeptForest F data.marks.retained) (rawHeight : Fin rawK→ℝ) :
    Comp (TerminalPrunedForest F terminal rawHeight) :=
  Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero=>
  Comp.bind (Comp.emitN .arrayWrite (4*data.size)
    ({parent:=fun _=>none,depth:=fun _=>0,height:=fun _=>zero} : DenseForestArrays data.size)) fun initial=>
    let copies:=copyDenseForest data rewired rawHeight (List.finRange data.size) initial
    have he : ∀i,(copies.val.parent i,copies.val.depth i,copies.val.height i)=
        ((readDenseParent data rewired (data.embed i)).val,rewired.forest.depth (data.embed i),rawHeight (data.embed i)) := by
      intro i
      rw [copyDenseForest_val]
      simp only [List.mem_finRange,↓reduceIte]
    have hp : ∀i,(copies.val.parent i).map data.embed=rewired.forest.parent (data.embed i) :=
      fun i=>(congrArg (Option.map data.embed) (congrArg Prod.fst (he i))).trans (readDenseParent_spec data rewired _)
    have hd : ∀i,copies.val.depth i=rewired.forest.depth (data.embed i):=
      fun i=>congrArg (fun entry=>entry.2.1) (he i)
    have hh : ∀i,copies.val.height i=rawHeight (data.embed i):=
      fun i=>congrArg (fun entry=>entry.2.2) (he i)
    let forest : RootedForest data.size := {
      parent:=copies.val.parent
      depth:=copies.val.depth
      depth_root:=fun i hroot=>
        (hd i).trans (rewired.forest.depth_root (data.embed i)
          ((hp i).symm.trans (congrArg (Option.map data.embed) hroot)))
      depth_parent:=fun i j hparent=>
        (hd i).trans ((rewired.forest.depth_parent (data.embed i) (data.embed j)
          ((hp i).symm.trans (congrArg (Option.map data.embed) hparent))).trans
            (congrArg (fun d=>d+1) (hd j).symm)) }
    {val:=⟨data,rewired,forest,copies.val.height,hp,hd,hh⟩,trace:=copies.trace}

theorem buildPrunedForestWithPacking_cost {rawK states : ℕ} {F : RootedForest rawK}
    {terminal : Fin states→Fin rawK} (data : RetainedPacking F terminal)
    (rewired : KeptForest.ComputedKeptForest F data.marks.retained) (rawHeight : Fin rawK→ℝ) :
    (buildPrunedForestWithPacking data rewired rawHeight).cost≤17*data.size+1 := by
  let initial : DenseForestArrays data.size:={parent:=fun _=>none,depth:=fun _=>0,height:=fun _=>0}
  have hc:=copyDenseForest_cost data rewired rawHeight (List.finRange data.size) initial
  simp only [List.length_finRange] at hc
  unfold buildPrunedForestWithPacking
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,Comp.emitN_val]
  change 1+(4*data.size+(copyDenseForest data rewired rawHeight (List.finRange data.size) initial).cost)≤_
  omega

/-- Complete actual terminal/branch pruning: flags, live-child counts, dense
packing, nearest-retained-parent/depth propagation, and readonly height copy. -/
noncomputable def buildTerminalPrunedForest {rawK states : ℕ} (F : RootedForest rawK)
    (terminal : Fin states→Fin rawK) (rawHeight : Fin rawK→ℝ) :
    Comp (TerminalPrunedForest F terminal rawHeight) :=
  Comp.bind (buildRetainedPacking F terminal) fun packing=>
  Comp.bind (KeptForest.buildComputedKeptForest F packing.marks.retained) fun rewired=>
    buildPrunedForestWithPacking packing rewired rawHeight

theorem buildTerminalPrunedForest_cost {rawK states : ℕ} (F : RootedForest rawK)
    (terminal : Fin states→Fin rawK) (rawHeight : Fin rawK→ℝ) :
    (buildTerminalPrunedForest F terminal rawHeight).cost≤110*rawK+2*states+3 := by
  let packing:=(buildRetainedPacking F terminal).val
  let rewired:=(KeptForest.buildComputedKeptForest F packing.marks.retained).val
  have hp:=buildRetainedPacking_cost F terminal
  have hr:=KeptForest.buildComputedKeptForest_cost F packing.marks.retained
  have hc:=buildPrunedForestWithPacking_cost packing rewired rawHeight
  have hn:=packing.size_le_raw
  simp only [buildTerminalPrunedForest,Comp.bind_cost']
  change (buildRetainedPacking F terminal).cost+
    ((KeptForest.buildComputedKeptForest F packing.marks.retained).cost+
      (buildPrunedForestWithPacking packing rewired rawHeight).cost)≤_
  omega

namespace TerminalPrunedForest
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
  {rawHeight : Fin rawK→ℝ} (data : TerminalPrunedForest F terminal rawHeight)

abbrev size : ℕ:=data.packing.size

abbrev embed : Fin data.size→Fin rawK:=data.packing.embed

abbrev terminalLeaf : Fin states→Fin data.size:=data.packing.terminalLeaf

theorem embed_injective : Function.Injective data.embed:=data.packing.embed_injective

theorem embed_terminalLeaf (s : Fin states) : data.embed (data.terminalLeaf s)=terminal s:=
  data.packing.embed_terminalLeaf s

theorem terminalLeaf_injective (hinj : Function.Injective terminal) : Function.Injective data.terminalLeaf:=
  data.packing.terminalLeaf_injective hinj

theorem parent_nearest (i : Fin data.size) :
    (data.forest.parent i).map data.embed=(F.parent (data.embed i)).bind data.rewired.nearest := by
  rw [data.parent_embed,data.rewired.parent_nearest]
  simp only [data.packing.embed_retained,↓reduceIte]

theorem lca_raw (s t : Fin states) :
    (data.forest.lca (data.terminalLeaf s) (data.terminalLeaf t)).map data.embed=F.lca (terminal s) (terminal t) := by
  have hp : ∀i,data.rewired.forest.parent (data.embed i)=(data.forest.parent i).map data.embed:=
    fun i=>(data.parent_embed i).symm
  have hd : ∀i,data.rewired.forest.depth (data.embed i)=data.forest.depth i:=fun i=>(data.depth_embed i).symm
  have hl:=data.rewired.forest.lca_embed data.forest data.embed data.embed_injective hp hd
    (data.terminalLeaf s) (data.terminalLeaf t)
  rw [data.embed_terminalLeaf,data.embed_terminalLeaf] at hl
  rw [hl,data.rewired.lca_nearest _ _ (data.packing.terminal_retained s) (data.packing.terminal_retained t)]
  cases hraw : F.lca (terminal s) (terminal t) with
  | none=>rfl
  | some v=>
      have hk : data.packing.marks.retained v=true := by
        rw [data.packing.marks.retained_eq]
        exact terminal_lca_kept F data.packing.marks.terminalFlags (terminal s) (terminal t) v
          ((data.packing.marks.terminalFlags_eq _).mpr ⟨s,rfl⟩)
          ((data.packing.marks.terminalFlags_eq _).mpr ⟨t,rfl⟩) hraw
      change data.rewired.nearest v=some v
      rw [data.rewired.nearest_eq]
      exact KeptForest.nearestKept_self F data.packing.marks.retained v hk
end TerminalPrunedForest
end SSSP.Primitives.TerminalForestPruning
