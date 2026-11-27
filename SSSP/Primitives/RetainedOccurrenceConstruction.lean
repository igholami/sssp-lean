import SSSP.Primitives.RetainedOccurrenceLoop
import SSSP.Primitives.RetainedScalarInitialization

/-! Allocate a position column in the caller's arena, initialize its sentinel
cells, and run the charged backward Euler scan. Only the current written
column escapes; allocation-time array snapshots remain internal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedOccurrenceAllocation {capacity count : ℕ} (vertices : ℕ)
    (tour : RetainedScalarArray capacity ℕ count) (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  span : ScalarSpan capacity
  table : RetainedFirstPositions vertices tour (span::live) span
  header_eq : span.header=before.cursor
  cursor_eq : after.cursor=span.limit
  old_before : ∀old∈live,old.limit≤span.header
  bounded : ∀current∈span::live,current.limit≤after.cursor

noncomputable def buildRetainedFirstOccurrences {capacity count : ℕ} (vertices : ℕ)
    (tour : RetainedScalarArray capacity ℕ count) (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (covered : ∀v : Fin vertices,∃p : Fin count,scalarColumnValues tour p=v.val)
    (bounded : ∀current∈live,current.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+vertices≤capacity) :
    Comp (RetainedOccurrenceAllocation vertices tour before live) :=by
  let limit:=Comp.wordAdd tour.span.length 0
  have limitEq : limit.val=count :=by rw [Comp.wordAdd_val,Nat.add_zero,tour.span_length_eq]
  let allocateCall:=Comp.emit .call ()
  let allocation:=initializeRetainedScalarArray .word limit.val before live bounded disjoint vertices space
  have values : scalarColumnValues allocation.val.table=(fun _ : Fin vertices=>count) :=by
    funext vertex
    rw [scalarColumnValues,initializeRetainedScalarArray_at]
    exact limitEq
  let initial : RetainedOccurrenceState vertices tour (allocation.val.table.span::live) allocation.val.table.span := {
    remaining:=limit.val
    remaining_le:=limitEq.le
    positions:=allocation.val.table
    owned:=allocation.val.owned
    span_eq:=rfl
    invariant:=by rw [values,limitEq];exact ReverseOccurrenceInvariant.initial _ }
  let loopCall:=Comp.emit .call ()
  let run:=initial.run (allocation.val.preserveOwnership tour tourOwned) tourBound covered
  let result : RetainedOccurrenceAllocation vertices tour before live := {
    after:=allocation.val.after
    span:=allocation.val.table.span
    table:=run.val
    header_eq:=allocation.val.header_eq
    cursor_eq:=allocation.val.cursor_eq
    old_before:=allocation.val.old_before
    bounded:=by
      intro current member
      rcases List.mem_cons.mp member with same|old
      · subst current;exact allocation.val.cursor_eq.symm.le
      · have previous:=allocation.val.old_before current old
        have header:=allocation.val.table.span.payload_eq
        have finish:=allocation.val.table.span.limit_eq
        have cursor:=allocation.val.cursor_eq
        omega }
  exact ⟨result,limit.trace++allocateCall.trace++allocation.trace++loopCall.trace++run.trace⟩

theorem buildRetainedFirstOccurrences_cost {capacity count : ℕ} (vertices : ℕ)
    (tour : RetainedScalarArray capacity ℕ count) (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (covered : ∀v : Fin vertices,∃p : Fin count,scalarColumnValues tour p=v.val)
    (bounded : ∀current∈live,current.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+vertices≤capacity) :
    (buildRetainedFirstOccurrences vertices tour before live tourOwned tourBound covered bounded disjoint space).cost≤
      8*vertices+14*count+22 :=by
  have loopBound : ∀(inventory : List (ScalarSpan capacity)) (permission : ScalarArrayOwnership inventory tour)
      (span : ScalarSpan capacity) (state : RetainedOccurrenceState vertices tour inventory span),
      (state.run permission tourBound covered).cost≤14*count+4 :=by
    intro inventory permission span state
    have actual:=state.run_cost permission tourBound covered
    have upper:=state.remaining_le
    omega
  unfold buildRetainedFirstOccurrences Comp.cost
  simp only [List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.wordAdd_cost,Comp.emit_cost,initializeRetainedScalarArray_cost]
  apply Nat.le_trans (Nat.add_le_add_left (loopBound _ _ _ _) _)
  omega
end SSSP.Primitives
