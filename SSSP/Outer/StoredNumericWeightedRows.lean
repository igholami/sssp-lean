import SSSP.Outer.StoredMacroFreeWeightedReverse
import SSSP.Outer.NumericBlockCrossEdges

/-! Copy weighted rows out of retained numeric arc records for block buckets.
Forward and reverse modes change only which stored endpoint occupies each field. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}

def storedNumericWeightedRow (reverse : Bool) (row : StoredAugmentedArc data) : NumericWeightedRow data.size :=
  if reverse then (row.target,row.source,row.length) else (row.source,row.target,row.length)

noncomputable def copyStoredNumericWeightedRows (reverse : Bool) :
    List (StoredAugmentedArc data) → Comp (List (NumericWeightedRow data.size))
  | [] => Comp.pure []
  | row::rest =>Comp.bind (Comp.emitN .arrayRead 3 (storedNumericWeightedRow reverse row)) fun fields =>
    Comp.bind (copyStoredNumericWeightedRows reverse rest) fun tail => Comp.emitN .arrayWrite 3 (fields::tail)

@[simp] theorem copyStoredNumericWeightedRows_val (reverse : Bool) (rows : List (StoredAugmentedArc data)) :
    (copyStoredNumericWeightedRows reverse rows).val=rows.map (storedNumericWeightedRow reverse) := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp only [copyStoredNumericWeightedRows,Comp.bind_val',Comp.emitN_val,List.map_cons,ih]

@[simp] theorem copyStoredNumericWeightedRows_cost (reverse : Bool) (rows : List (StoredAugmentedArc data)) :
    (copyStoredNumericWeightedRows reverse rows).cost=6*rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp only [copyStoredNumericWeightedRows,Comp.bind_cost',Comp.emitN_cost,List.length_cons,ih];omega

variable (network : StoredAugmentedNetwork data)
noncomputable def buildStoredNumericWeightedRows (reverse : Bool) : Comp (List (NumericWeightedRow data.size)) :=
  Comp.bind (readStoredMacroFreeRows network (List.finRange network.arcs.size)) fun rows =>
    copyStoredNumericWeightedRows reverse rows

theorem buildStoredNumericWeightedRows_cost (reverse : Bool) :
    (buildStoredNumericWeightedRows network reverse).cost ≤ 13*network.arcs.size := by
  have hc := readStoredMacroFreeRows_cost network (List.finRange network.arcs.size)
  have hl := readStoredMacroFreeRows_length network (List.finRange network.arcs.size)
  simp only [List.length_finRange] at hc hl
  rw [buildStoredNumericWeightedRows,Comp.bind_cost',copyStoredNumericWeightedRows_cost]
  omega

theorem buildStoredNumericWeightedRows_length (reverse : Bool) :
    (buildStoredNumericWeightedRows network reverse).val.length ≤ network.arcs.size := by
  rw [buildStoredNumericWeightedRows,Comp.bind_val',copyStoredNumericWeightedRows_val,List.length_map]
  simpa only [List.length_finRange] using readStoredMacroFreeRows_length network (List.finRange network.arcs.size)

theorem storedNumericWeightedRows_forward_mem (u v : Fin data.size) (w : ℝ) :
    (u,v,w)∈(buildStoredNumericWeightedRows network false).val ↔
      (v,w)∈(storedMacroFreeWeightedGraph network).adj u := by
  change (u,v,w)∈(copyStoredNumericWeightedRows false
    (readStoredMacroFreeRows network (List.finRange network.arcs.size)).val).val ↔
      (v,w)∈(buildWeightedGraph StoredAugmentedArc.source StoredAugmentedArc.target
        StoredAugmentedArc.length (readStoredMacroFreeRows network (List.finRange network.arcs.size)).val
        (fun row _ => row.length_eq.symm ▸ augArcLen_nonneg D cert hmst row.kind)).val.adj u
  rw [copyStoredNumericWeightedRows_val,List.mem_map,buildWeightedGraph_mem]
  simp only [storedNumericWeightedRow,Bool.false_eq_true,ite_false,Prod.mk.injEq]

theorem storedNumericWeightedRows_reverse_mem (u v : Fin data.size) (w : ℝ) :
    (u,v,w)∈(buildStoredNumericWeightedRows network true).val ↔
      (v,w)∈(storedReverseMacroFreeWeightedGraph network).adj u := by
  change (u,v,w)∈(copyStoredNumericWeightedRows true
    (readStoredMacroFreeRows network (List.finRange network.arcs.size)).val).val ↔
      (v,w)∈(buildWeightedGraph StoredAugmentedArc.target StoredAugmentedArc.source
        StoredAugmentedArc.length (readStoredMacroFreeRows network (List.finRange network.arcs.size)).val
        (fun row _ => row.length_eq.symm ▸ augArcLen_nonneg D cert hmst row.kind)).val.adj u
  rw [copyStoredNumericWeightedRows_val,List.mem_map,buildWeightedGraph_mem]
  simp only [storedNumericWeightedRow,ite_true,Prod.mk.injEq]
end SSSP.Outer
