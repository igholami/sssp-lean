import SSSP.Primitives.RetainedPrefixCompletion
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Floor-log preprocessing reads the previously written half-index cell.
Logarithms occur only in erased correctness invariants. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedFloorLogState {capacity : ℕ} (count : ℕ) (live : List (ScalarSpan capacity)) where
  table : RetainedScalarPrefix capacity ℕ count
  owned : ScalarPrefixOwnership live table
  start : 2≤table.written
  correct : ∀i : Fin count,i.val<table.written→table.cells[i.val]'(by rw [table.size_eq];exact i.isLt)=Nat.log 2 i.val

namespace RetainedFloorLogState
variable {capacity count : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def advance (state : RetainedFloorLogState count live) (room : state.table.written<count) :
    Comp (RetainedFloorLogState count live) :=by
  let half:=Comp.wordShiftRight state.table.written 1
  have halfEq : half.val=state.table.written/2 :=by simp only [half,Comp.wordShiftRight,Comp.emit_val,Nat.shiftRight_eq_div_pow]
  have previous : half.val<state.table.written :=by
    rw [halfEq]
    exact Nat.div_lt_self (by have lower:=state.start;omega) (by decide)
  let loaded:=readRetainedScalarPrefix state.table state.owned ⟨half.val,by omega⟩ previous
  let next:=Comp.wordAdd loaded.val 1
  let appended:=appendRetainedScalarPrefix state.table state.owned next.val room
  have nextEq : next.val=Nat.log 2 state.table.written :=by
    simp only [next,Comp.wordAdd_val,loaded,readRetainedScalarPrefix_val]
    rw [state.correct ⟨half.val,by omega⟩ previous]
    change Nat.log 2 half.val+1=Nat.log 2 state.table.written
    rw [halfEq]
    exact (Nat.log_of_one_lt_of_le (by decide) state.start).symm
  let result : RetainedFloorLogState count live := {
    table:=appended.val
    owned:=appendRetainedScalarPrefix_owned _ _ _ _
    start:=by rw [appendRetainedScalarPrefix_written];have lower:=state.start;omega
    correct:=by
      intro i readable
      have upper : i.val<state.table.written+1 :=by
        simpa only [appended,appendRetainedScalarPrefix_written] using readable
      by_cases last : i.val=state.table.written
      · simpa only [appended,last,appendRetainedScalarPrefix_at] using nextEq
      · have old : i.val<state.table.written :=by omega
        rw [appendRetainedScalarPrefix_previous _ _ _ _ i old]
        exact state.correct i old }
  exact ⟨result,half.trace++loaded.trace++next.trace++appended.trace⟩

@[simp] theorem advance_written (state : RetainedFloorLogState count live) (room : state.table.written<count) :
    (state.advance room).val.table.written=state.table.written+1 :=rfl

@[simp] theorem advance_span (state : RetainedFloorLogState count live) (room : state.table.written<count) :
    (state.advance room).val.table.span=state.table.span :=rfl

@[simp] theorem advance_cost (state : RetainedFloorLogState count live) (room : state.table.written<count) :
    (state.advance room).cost=11 :=by
  unfold advance Comp.cost
  simp only [List.length_append]
  rfl
end RetainedFloorLogState
end SSSP.Primitives
