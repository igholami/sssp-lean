import SSSP.Primitives.RetainedFloorLogLoop

/-! Materialize a floor-log table from a cached length register. Only the
first two cells receive zero; all further cells use the charged recurrence.
The returned array aliases the completely written reservation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedFloorLogAllocation {capacity : ℕ} (count : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  column : RetainedScalarArray capacity ℕ count
  owned : ScalarArrayOwnership (column.span::live) column
  header_eq : column.span.header=before.cursor
  cursor_eq : after.cursor=column.span.limit
  old_before : ∀span∈live,span.limit≤column.span.header
  correct : ∀i : Fin count,column.cells[i.val]'(by rw [column.size_eq];exact i.isLt)=Nat.log 2 i.val

noncomputable def buildRetainedFloorLog {capacity : ℕ} (count : ℕ) (minimum : 2≤count)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+count≤capacity) :
    Comp (RetainedFloorLogAllocation count before live) :=by
  let reserveCall:=Comp.emit .call ()
  let allocation:=reserveRetainedScalarPrefix .word 0 before live bounded disjoint count space
  let zero:=Comp.wordAdd 0 0
  let first:=appendRetainedScalarPrefix allocation.val.table allocation.val.owned zero.val (by change 0<count;omega)
  have secondRoom : first.val.written<count :=by change 1<count;omega
  let second:=appendRetainedScalarPrefix first.val (appendRetainedScalarPrefix_owned _ _ _ _) zero.val secondRoom
  have empty : allocation.val.table.written=0 :=rfl
  let initial : RetainedFloorLogState count (allocation.val.table.span::live) := {
    table:=second.val
    owned:=appendRetainedScalarPrefix_owned _ _ _ _
    start:=by change 2≤2;omega
    correct:=by
      intro i readable
      have small : i.val<2 :=readable
      have cases : i.val=0 ∨ i.val=1 :=by omega
      rcases cases with atZero|atOne
      · have previous : i.val<first.val.written :=by change i.val<1;omega
        rw [appendRetainedScalarPrefix_previous _ _ _ _ i previous]
        change first.val.cells[i.val]'_=Nat.log 2 i.val
        simp only [atZero,Nat.log_zero_right]
        exact appendRetainedScalarPrefix_at allocation.val.table allocation.val.owned zero.val _
      · simpa only [second,first,zero,Comp.wordAdd_val,atOne,Nat.log_one_right,appendRetainedScalarPrefix_written,empty,Nat.zero_add] using
          (appendRetainedScalarPrefix_at first.val (appendRetainedScalarPrefix_owned _ _ _ _) zero.val secondRoom) }
  let loopCall:=Comp.emit .call ()
  let run:=initial.run
  have sameSpan : run.val.column.span=allocation.val.table.span :=by
    exact (RetainedFloorLogState.run_span initial).trans rfl
  let result : RetainedFloorLogAllocation count before live := {
    after:=allocation.val.after
    column:=run.val.column
    owned:=by rw [sameSpan];exact run.val.owned
    header_eq:=by rw [sameSpan];exact allocation.val.header_eq
    cursor_eq:=by rw [sameSpan];exact allocation.val.cursor_eq
    old_before:=by rw [sameSpan];exact allocation.val.old_before
    correct:=run.val.correct }
  exact ⟨result,reserveCall.trace++allocation.trace++zero.trace++first.trace++second.trace++loopCall.trace++run.trace⟩


theorem buildRetainedFloorLog_cost {capacity : ℕ} (count : ℕ) (minimum : 2≤count)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+count≤capacity) :
    (buildRetainedFloorLog count minimum before live bounded disjoint space).cost≤16*count+28 :=by
  have loopBound : ∀(inventory : List (ScalarSpan capacity)) (state : RetainedFloorLogState count inventory),state.run.cost≤16*count+4 :=by
    intro inventory state
    have actual:=state.run_cost
    unfold RetainedFloorLogState.remaining at actual
    omega
  unfold buildRetainedFloorLog Comp.cost
  simp only [List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.emit_cost,reserveRetainedScalarPrefix_cost,Comp.wordAdd_cost,appendRetainedScalarPrefix_cost]
  apply Nat.le_trans (Nat.add_le_add_left (loopBound _ _) _)
  omega

end SSSP.Primitives
