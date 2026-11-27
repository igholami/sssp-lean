import SSSP.Primitives.RetainedOccurrenceInvariant
import SSSP.Model.ControlPrimitives

/-! Actual reverse-tour scan state. The indexed functions below are erased
views used in proofs; runtime work uses the addressed scalar readers/writers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

def scalarColumnValues {capacity size : ℕ} (column : RetainedScalarArray capacity ℕ size) (i : Fin size) : ℕ :=
  column.cells[i.val]'(by rw [column.size_eq];exact i.isLt)

structure RetainedOccurrenceState {capacity count : ℕ} (vertices : ℕ)
    (tour : RetainedScalarArray capacity ℕ count) (live : List (ScalarSpan capacity))
    (positionSpan : ScalarSpan capacity) where
  remaining : ℕ
  remaining_le : remaining≤count
  positions : RetainedScalarArray capacity ℕ vertices
  owned : ScalarArrayOwnership live positions
  span_eq : positions.span=positionSpan
  invariant : ReverseOccurrenceInvariant (scalarColumnValues tour) remaining (scalarColumnValues positions)

namespace RetainedOccurrenceState
variable {capacity vertices count : ℕ} {tour : RetainedScalarArray capacity ℕ count}
    {live : List (ScalarSpan capacity)} {positionSpan : ScalarSpan capacity}

noncomputable def advance (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (state : RetainedOccurrenceState vertices tour live positionSpan) (positive : 0<state.remaining) :
    Comp (RetainedOccurrenceState vertices tour live positionSpan) :=by
  let index:=Comp.wordSub state.remaining 1
  have index_lt : index.val<count :=by
    change state.remaining-1<count
    have upper:=state.remaining_le
    omega
  let position : Fin count:=⟨index.val,index_lt⟩
  let loaded:=readRetainedScalar tour tourOwned position
  have loaded_lt : loaded.val<vertices :=by
    rw [readRetainedScalar_val]
    exact tourBound position
  let vertex : Fin vertices:=⟨loaded.val,loaded_lt⟩
  let written:=writeRetainedScalar state.positions state.owned vertex index.val
  have values : scalarColumnValues written.val=Function.update (scalarColumnValues state.positions) vertex index.val :=by
    funext v
    have stored:=writeRetainedScalar_at state.positions state.owned vertex v index.val
    by_cases same : v=vertex
    · subst v
      simpa only [scalarColumnValues,Function.update_self,ite_true] using stored
    · have different : vertex≠v :=Ne.symm same
      simpa only [scalarColumnValues,Function.update_of_ne same,different,ite_false] using stored
  have visited : scalarColumnValues tour position=vertex.val :=by
    exact (readRetainedScalar_val tour tourOwned position).symm
  have previous : position.val+1=state.remaining :=by
    change state.remaining-1+1=state.remaining
    omega
  let result : RetainedOccurrenceState vertices tour live positionSpan := {
    remaining:=index.val
    remaining_le:=index_lt.le
    positions:=written.val
    owned:=writeRetainedScalar_owned _ _ _ _
    span_eq:=by rw [writeRetainedScalar_span];exact state.span_eq
    invariant:=by
      rw [values]
      exact state.invariant.overwrite position previous vertex visited }
  exact ⟨result,index.trace++loaded.trace++written.trace⟩

@[simp] theorem advance_remaining (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (state : RetainedOccurrenceState vertices tour live positionSpan) (positive : 0<state.remaining) :
    (advance tourOwned tourBound state positive).val.remaining=state.remaining-1 :=rfl

@[simp] theorem advance_cost (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (state : RetainedOccurrenceState vertices tour live positionSpan) (positive : 0<state.remaining) :
    (advance tourOwned tourBound state positive).cost=9 :=by
  unfold advance Comp.cost
  simp only [List.length_append]
  rfl
end RetainedOccurrenceState
end SSSP.Primitives
