import SSSP.Primitives.RetainedEulerStep

/-! Complete tail DFS loop. The mathematical measure is erased; executed
steps decide only using charged word guards and retained pointer reads. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedEulerState
open SSSP.Model
variable {capacity n total : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {childBefore : ScalarArena capacity} {childLive : List (ScalarSpan capacity)}
    {forest : RootedForest n} {children : RetainedChildLists parents childBefore childLive}
    {expected : List ℕ} {live : List (ScalarSpan capacity)} {outputSpan : ScalarSpan capacity}

noncomputable def run
    (length : expected.length=total)
    (childCorrect : ∀v : Fin n,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (state : RetainedEulerState (total:=total) forest children expected live outputSpan) :
    Comp (RetainedEulerOutput (total:=total) expected live outputSpan) :=
  Comp.whileWF (fun current=>Comp.map Comp.CertifiedStep.out (step length childCorrect current))
    measure (fun current next outcome=>(step length childCorrect current).val.progress next outcome) state

theorem run_cost
    (length : expected.length=total)
    (childCorrect : ∀v : Fin n,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (state : RetainedEulerState (total:=total) forest children expected live outputSpan) :
    (run length childCorrect state).cost≤45*state.measure+4 :=by
  have one:=step_cost length childCorrect state
  rw [run,Comp.whileWF]
  simp only [Comp.map,Comp.emit_val]
  split
  · rename_i result outcome
    simp only [Comp.cost,List.length_append]
    change 1+(step length childCorrect state).cost+1≤45*state.measure+4
    by_cases empty : state.stack.height=0
    · rw [step_empty_cost length childCorrect state empty]
      omega
    · have positive : 1≤state.measure :=by have bounded:=state.height_le_measure;omega
      omega
  · rename_i next outcome
    simp only [Comp.cost,List.length_append]
    change 1+(step length childCorrect state).cost+1+1+(run length childCorrect next).cost≤45*state.measure+4
    have progress:=(step length childCorrect state).val.progress next outcome
    have rest:=run_cost length childCorrect next
    omega
termination_by state.measure
decreasing_by exact progress
end SSSP.Primitives.RetainedEulerState
