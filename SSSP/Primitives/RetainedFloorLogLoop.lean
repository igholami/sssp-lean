import SSSP.Primitives.RetainedFloorLogState
import SSSP.Model.While
import SSSP.Model.CertifiedStep

/-! Charged tail loop for the retained floor-log table. The next cell is
computed from a charged half-index read, never from the specification log. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedFloorLogOutput {capacity : ℕ} (count : ℕ) (live : List (ScalarSpan capacity)) where
  column : RetainedScalarArray capacity ℕ count
  owned : ScalarArrayOwnership live column
  correct : ∀i : Fin count,column.cells[i.val]'(by rw [column.size_eq];exact i.isLt)=Nat.log 2 i.val

namespace RetainedFloorLogState
variable {capacity count : ℕ} {live : List (ScalarSpan capacity)}

def remaining (state : RetainedFloorLogState count live) : ℕ :=count-state.table.written

noncomputable def step (state : RetainedFloorLogState count live) :
    Comp (Comp.CertifiedStep (β:=RetainedFloorLogOutput count live)
      (fun next current : RetainedFloorLogState count live=>next.remaining<current.remaining) state) :=by
  let tested:=Comp.wordEq state.table.written state.table.span.length
  let branch:=Comp.branchValue tested.val
  if finished : branch.val=true then
    have full : state.table.written=count :=by
      have same:=of_decide_eq_true (show decide (state.table.written=state.table.span.length)=true from finished)
      exact same.trans state.table.span_length_eq
    let output : RetainedFloorLogOutput count live := {
      column:=state.table.completed full
      owned:=state.owned
      correct:=fun i=>state.correct i (by rw [full];exact i.isLt) }
    exact ⟨⟨.inl output,by intro next impossible;cases impossible⟩,tested.trace++branch.trace⟩
  else
    have room : state.table.written<count :=by
      have unequal : state.table.written≠state.table.span.length :=by
        intro same
        apply finished
        exact decide_eq_true same
      have upper:=state.table.written_le
      have length:=state.table.span_length_eq
      omega
    let advanced:=state.advance room
    have progress : advanced.val.remaining<state.remaining :=by
      unfold remaining
      rw [advance_written]
      omega
    exact ⟨⟨.inr advanced.val,by intro next same;cases same;exact progress⟩,
      tested.trace++branch.trace++advanced.trace⟩

theorem step_cost (state : RetainedFloorLogState count live) : (step state).cost≤13 :=by
  unfold step
  dsimp only
  split_ifs <;> simp only [Comp.cost,List.length_append]
  · change 1+1≤13;omega
  · change 1+1+(state.advance _).cost≤13
    rw [advance_cost]

theorem step_complete_cost (state : RetainedFloorLogState count live) (full : state.table.written=count) :
    (step state).cost=2 :=by
  have same : state.table.written=state.table.span.length :=full.trans state.table.span_length_eq.symm
  unfold step
  simp only [Comp.wordEq_val,Comp.branchValue_val,same,decide_true,↓reduceDIte]
  rfl

noncomputable def run (state : RetainedFloorLogState count live) : Comp (RetainedFloorLogOutput count live) :=
  Comp.whileWF (fun current=>Comp.map Comp.CertifiedStep.out (step current)) remaining
    (fun current next outcome=>(step current).val.progress next outcome) state

theorem run_cost (state : RetainedFloorLogState count live) :
    state.run.cost≤16*state.remaining+4 :=by
  have one:=state.step_cost
  rw [run,Comp.whileWF]
  simp only [Comp.map,Comp.emit_val]
  split
  · rename_i output outcome
    simp only [Comp.cost,List.length_append]
    change 1+state.step.cost+1≤16*state.remaining+4
    by_cases full : state.table.written=count
    · rw [step_complete_cost state full]
      omega
    · have positive : 1≤state.remaining :=by
        unfold remaining
        have upper:=state.table.written_le
        omega
      omega
  · rename_i next outcome
    simp only [Comp.cost,List.length_append]
    change 1+state.step.cost+1+1+next.run.cost≤16*state.remaining+4
    have progress:=state.step.val.progress next outcome
    have rest:=run_cost next
    omega
termination_by state.remaining
decreasing_by exact progress


theorem step_span (state : RetainedFloorLogState count live) :
    match state.step.val.out with
    | .inl output=>output.column.span=state.table.span
    | .inr next=>next.table.span=state.table.span :=by
  unfold step
  dsimp only
  split_ifs
  · rfl
  · exact advance_span state _

theorem run_span (state : RetainedFloorLogState count live) :
    state.run.val.column.span=state.table.span :=by
  rw [run,Comp.whileWF]
  simp only [Comp.map,Comp.emit_val]
  split
  · rename_i output outcome
    have span:=step_span state
    rw [outcome] at span
    exact span
  · rename_i next outcome
    have span:=step_span state
    rw [outcome] at span
    have progress:=state.step.val.progress next outcome
    exact (run_span next).trans span
termination_by state.remaining
decreasing_by exact progress

end RetainedFloorLogState
end SSSP.Primitives
