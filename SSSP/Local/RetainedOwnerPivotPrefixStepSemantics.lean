import SSSP.Local.RetainedOwnerPivotPrefixStep

/-! Proof-only list views of the initialized part of the pivot-ID column. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem append_prefix_view {α : Type} {reserved : ℕ}
    (table : RetainedScalarPrefix capacity α reserved) (owned : ScalarPrefixOwnership live table)
    (value : α) (room : table.written<reserved) :
    (appendRetainedScalarPrefix table owned value room).val.cells.toList.take
      (appendRetainedScalarPrefix table owned value room).val.written=
        table.cells.toList.take table.written++[value] :=by
  rw [appendRetainedScalarPrefix_written,appendRetainedScalarPrefix_cells,Array.toList_set]
  rw [List.take_succ_eq_append_getElem (by
    simpa only [List.length_set,Array.length_toList,table.size_eq] using room)]
  rw [List.take_set_of_le (le_refl _)]
  simp only [List.getElem_set_self]

namespace PivotPrefixState
variable {input : RetainedMSTSelectionInput G T root capacity live}
abbrev contents (state : PivotPrefixState input) : List (Fin G.n) :=state.table.cells.toList.take state.table.written

 theorem append_contents (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) :
    (state.append v room).val.contents=state.contents++[v] :=append_prefix_view state.table state.owned v room
end PivotPrefixState

 theorem collectPivotAt_contents (input : RetainedMSTSelectionInput G T root capacity live)
    (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) :
    (collectPivotAt input state v room).val.contents=state.contents++
      (if state.source.values.markedValue v then [v] else []) :=by
  unfold collectPivotAt
  simp only [Comp.bind_val',readRetainedScalar_val,Comp.branchValue_val]
  split
  · rename_i selected
    change state.source.values.markedValue v=true at selected
    simp only [selected,↓reduceIte,PivotPrefixState.append_contents]
  · rename_i skipped
    change ¬state.source.values.markedValue v=true at skipped
    simp only [Comp.pure_val,skipped,Bool.false_eq_true,↓reduceIte,List.append_nil]

end SSSP.Local.RetainedOwnerResidual
