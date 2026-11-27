import SSSP.Primitives.RetainedOccurrenceState
import SSSP.Model.CertifiedStep

/-! Charged reverse-tour loop and its first-occurrence query reader. Returned
positions are values of the written column, not values computed from coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedFirstPositions {capacity count : ℕ} (vertices : ℕ)
    (tour : RetainedScalarArray capacity ℕ count) (live : List (ScalarSpan capacity))
    (positionSpan : ScalarSpan capacity) where
  column : RetainedScalarArray capacity ℕ vertices
  owned : ScalarArrayOwnership live column
  span_eq : column.span=positionSpan
  below : ∀v : Fin vertices,scalarColumnValues column v<count
  correct : ∀v : Fin vertices,scalarColumnValues tour ⟨scalarColumnValues column v,below v⟩=v.val
  minimal : ∀(v : Fin vertices) (p : Fin count),scalarColumnValues tour p=v.val→scalarColumnValues column v≤p.val

namespace RetainedFirstPositions
variable {capacity count vertices : ℕ} {tour : RetainedScalarArray capacity ℕ count}
    {live : List (ScalarSpan capacity)} {positionSpan : ScalarSpan capacity}

@[inline] noncomputable def read (table : RetainedFirstPositions vertices tour live positionSpan)
    (vertex : Fin vertices) : Comp (Fin count) :=
  Comp.bindProduced (readRetainedScalar table.column table.owned vertex) fun position same=>
    Comp.pure ⟨position,by rw [←same,readRetainedScalar_val];exact table.below vertex⟩

@[simp] theorem read_cost (table : RetainedFirstPositions vertices tour live positionSpan)
    (vertex : Fin vertices) : (table.read vertex).cost=4 :=by
  simp only [read,Comp.bindProduced_cost,readRetainedScalar_cost,Comp.pure_cost,Nat.add_zero]

@[simp] theorem read_val (table : RetainedFirstPositions vertices tour live positionSpan)
    (vertex : Fin vertices) : (table.read vertex).val.val=scalarColumnValues table.column vertex :=by
  simp only [read,Comp.bindProduced_val,Comp.pure_val,readRetainedScalar_val,scalarColumnValues]
end RetainedFirstPositions

namespace RetainedOccurrenceState
variable {capacity vertices count : ℕ} {tour : RetainedScalarArray capacity ℕ count}
    {live : List (ScalarSpan capacity)} {positionSpan : ScalarSpan capacity}

noncomputable def step (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (covered : ∀v : Fin vertices,∃p : Fin count,scalarColumnValues tour p=v.val)
    (state : RetainedOccurrenceState vertices tour live positionSpan) :
    Comp (Comp.CertifiedStep (β:=RetainedFirstPositions vertices tour live positionSpan)
      (fun next current : RetainedOccurrenceState vertices tour live positionSpan=>next.remaining<current.remaining) state) :=by
  let guard:=Comp.wordZeroGuard state.remaining
  if done : guard.val=true then
    have empty : state.remaining=0 :=of_decide_eq_true done
    have complete:=state.invariant
    rw [empty] at complete
    have each:=complete.complete covered
    let result : RetainedFirstPositions vertices tour live positionSpan := {
      column:=state.positions
      owned:=state.owned
      span_eq:=state.span_eq
      below:=fun v=>(each v).choose
      correct:=fun v=>(each v).choose_spec.1
      minimal:=fun v=>(each v).choose_spec.2 }
    exact ⟨.done result,guard.trace⟩
  else
    have positive : 0<state.remaining :=by
      have nonzero : state.remaining≠0 :=by intro zero;apply done;exact decide_eq_true zero
      omega
    let advanced:=advance tourOwned tourBound state positive
    have progress : advanced.val.remaining<state.remaining :=by rw [advance_remaining];omega
    exact ⟨.next advanced.val progress,guard.trace++advanced.trace⟩

theorem step_cost (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (covered : ∀v : Fin vertices,∃p : Fin count,scalarColumnValues tour p=v.val)
    (state : RetainedOccurrenceState vertices tour live positionSpan) :
    (step tourOwned tourBound covered state).cost≤11 :=by
  unfold step
  dsimp only
  split_ifs
  · exact (Comp.wordZeroGuard_cost _).le.trans (by omega)
  · simp only [Comp.cost,List.length_append]
    change (Comp.wordZeroGuard state.remaining).cost+(advance tourOwned tourBound state _).cost≤11
    rw [Comp.wordZeroGuard_cost,advance_cost]

theorem step_empty_cost (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (covered : ∀v : Fin vertices,∃p : Fin count,scalarColumnValues tour p=v.val)
    (state : RetainedOccurrenceState vertices tour live positionSpan) (empty : state.remaining=0) :
    (step tourOwned tourBound covered state).cost=2 :=by
  unfold step
  simp only [Comp.wordZeroGuard_val,empty,decide_true,↓reduceDIte]
  exact Comp.wordZeroGuard_cost _

noncomputable def run (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (covered : ∀v : Fin vertices,∃p : Fin count,scalarColumnValues tour p=v.val)
    (state : RetainedOccurrenceState vertices tour live positionSpan) :
    Comp (RetainedFirstPositions vertices tour live positionSpan) :=
  Comp.whileWF (fun current=>Comp.map Comp.CertifiedStep.out (step tourOwned tourBound covered current))
    remaining (fun current next outcome=>(step tourOwned tourBound covered current).val.progress next outcome) state

theorem run_cost (tourOwned : ScalarArrayOwnership live tour)
    (tourBound : ∀p : Fin count,scalarColumnValues tour p<vertices)
    (covered : ∀v : Fin vertices,∃p : Fin count,scalarColumnValues tour p=v.val)
    (state : RetainedOccurrenceState vertices tour live positionSpan) :
    (run tourOwned tourBound covered state).cost≤14*state.remaining+4 :=by
  have one:=step_cost tourOwned tourBound covered state
  rw [run,Comp.whileWF]
  simp only [Comp.map,Comp.emit_val]
  split
  · rename_i result outcome
    simp only [Comp.cost,List.length_append]
    change 1+(step tourOwned tourBound covered state).cost+1≤14*state.remaining+4
    by_cases empty : state.remaining=0
    · rw [step_empty_cost tourOwned tourBound covered state empty];omega
    · omega
  · rename_i next outcome
    simp only [Comp.cost,List.length_append]
    change 1+(step tourOwned tourBound covered state).cost+1+1+(run tourOwned tourBound covered next).cost≤14*state.remaining+4
    have progress:=(step tourOwned tourBound covered state).val.progress next outcome
    have rest:=run_cost tourOwned tourBound covered next
    omega
termination_by state.remaining
decreasing_by exact progress
end RetainedOccurrenceState
end SSSP.Primitives
