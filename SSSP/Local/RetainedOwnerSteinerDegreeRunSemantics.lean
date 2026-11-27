import SSSP.Local.RetainedOwnerSteinerDegreeEffects
import SSSP.Local.RetainedOwnerSteinerDegreeRun

/-! The completed degree scan is precisely the sum of the endpoint indicators
of active retained parent edges. Prefix lists occur only in this proposition. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def degreeContribution (input : RetainedMSTSelectionInput G T root capacity live)
    (values : State input) (totalMarks : ℕ) (v u : Fin G.n) : ℕ :=
  if ActiveParent input values totalMarks v then
    (if v=u then 1 else 0)+(if (rootedOfTree T root).parent v=some u then 1 else 0) else 0

 theorem runSteinerDegrees_spec (input : RetainedMSTSelectionInput G T root capacity live) (totalMarks : ℕ) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : DegreeState input),
    (runSteinerDegrees input totalMarks remaining bound state).val.values=state.values ∧
      ∀u,(runSteinerDegrees input totalMarks remaining bound state).val.degreeValue u=state.degreeValue u+
        (((List.finRange G.n).take remaining).map fun v=>degreeContribution input state.values totalMarks v u).sum :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [runSteinerDegrees]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,
        List.take_zero,List.map_nil,List.sum_nil,Nat.add_zero,true_and]
      intro u
      trivial
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let position : Fin G.n:=⟨remaining,indexBound⟩
      let next:=(steinerDegreeStep input totalMarks state position).val
      have valuesSame : next.values=state.values:=steinerDegreeStep_values input totalMarks state position
      have tail:=ih (by omega) next
      rw [runSteinerDegrees]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.emit_val,Nat.add_sub_cancel,Comp.invoke_val]
      change (runSteinerDegrees input totalMarks remaining (by omega) next).val.values=state.values ∧_
      constructor
      · exact tail.1.trans valuesSame
      · intro u
        rw [tail.2 u,valuesSame]
        change (steinerDegreeStep input totalMarks state position).val.degreeValue u+
          (((List.finRange G.n).take remaining).map fun v=>degreeContribution input state.values totalMarks v u).sum=_
        rw [steinerDegreeStep_value]
        change (state.degreeValue u+degreeContribution input state.values totalMarks position u)+_=_
        rw [List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using indexBound)]
        simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
          List.getElem_finRange,Nat.add_zero]
        change (state.degreeValue u+degreeContribution input state.values totalMarks position u)+_=
          state.degreeValue u+(_+degreeContribution input state.values totalMarks position u)
        omega

end SSSP.Local.RetainedOwnerResidual
