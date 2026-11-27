import SSSP.Primitives.RetainedAugmentedEuler
import SSSP.Primitives.RetainedEulerValues
import SSSP.Primitives.RetainedBlockParameter

/-! Materialize the occurrence/logarithm columns from an actual retained tour.
All lengths and the micro-block width come from charged word computations. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedLCAFrontTables {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    {tree : RetainedAugmentedTree forest before live} (traversal : RetainedAugmentedEuler tree) where
  positions : RetainedOccurrenceAllocation tree.sizeWord traversal.tour.column traversal.tour.after
    (traversal.tour.column.span::traversal.childLists.next.span::traversal.childLists.heads.span::tree.depths.span::tree.parents.span::live)
  logLengthWord : ℕ
  logLength_eq : logLengthWord=2*tree.sizeWord+1
  logs : RetainedFloorLogAllocation logLengthWord positions.after
    (positions.span::traversal.tour.column.span::traversal.childLists.next.span::traversal.childLists.heads.span::tree.depths.span::tree.parents.span::live)
  widthWord : ℕ
  width_eq : widthWord=blockParam tree.sizeWord

noncomputable def buildRetainedLCAFrontTables {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    {tree : RetainedAugmentedTree forest before live} (traversal : RetainedAugmentedEuler tree)
    (space : traversal.tour.after.cursor+3+tree.sizeWord+3+(2*tree.sizeWord+1)≤capacity) :
    Comp (RetainedLCAFrontTables traversal) :=by
  let inventory:=traversal.tour.column.span::traversal.childLists.next.span::traversal.childLists.heads.span::tree.depths.span::tree.parents.span::live
  let positionCall:=Comp.emit .call ()
  let positions:=buildRetainedFirstOccurrences tree.sizeWord traversal.tour.column traversal.tour.after inventory
    traversal.tour.owned traversal.tour.entry_lt (traversal.tour.covers tree.root_all_ancestors)
    traversal.tour.bounded traversal.tour.owned.2 (by omega)
  have positionCursor : positions.val.after.cursor=traversal.tour.after.cursor+3+tree.sizeWord :=by
    rw [positions.val.cursor_eq,positions.val.span.limit_eq,positions.val.span.payload_eq,
      positions.val.header_eq]
    have length:=positions.val.table.column.span_length_eq
    rw [positions.val.table.span_eq] at length
    omega
  let twice:=Comp.wordAdd tree.sizeWord tree.sizeWord
  let length:=Comp.wordAdd twice.val 1
  have lengthEq : length.val=2*tree.sizeWord+1 :=by simp only [length,twice,Comp.wordAdd_val,two_mul]
  have positive : 0<tree.sizeWord :=by rw [tree.size_eq];omega
  let logCall:=Comp.emit .call ()
  let logs:=buildRetainedFloorLog length.val (by rw [lengthEq];omega) positions.val.after
    (positions.val.span::inventory) positions.val.bounded positions.val.table.owned.2
    (by rw [positionCursor,lengthEq];exact space)
  let widthCall:=Comp.emit .call ()
  let width:=buildRetainedBlockParameter tree.sizeWord logs.val.column logs.val.owned logs.val.correct
    (by rw [lengthEq];omega)
  exact ⟨⟨positions.val,length.val,lengthEq,logs.val,width.val.val,width.val.property⟩,
    positionCall.trace++positions.trace++twice.trace++length.trace++logCall.trace++logs.trace++widthCall.trace++width.trace⟩
end SSSP.Primitives
