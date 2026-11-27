import SSSP.Local.RetainedOwnerPivotFlagStepSemantics

/-! Exact coverage of the pivot-bit pass. Frozen source values appear only
in this erased statement; the implementation retains only the current cells. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem runPivotFlags_spec (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : DegreeState input),
    (runPivotFlags input remaining bound state).val.degree=state.degree ∧
    (runPivotFlags input remaining bound state).val.values.pending=state.values.pending ∧
      ∀u,(runPivotFlags input remaining bound state).val.values.markedValue u=
        if u.val<remaining then pivotFlagValue (state.values.markedValue u) (state.degreeValue u)
          else state.values.markedValue u :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [runPivotFlags]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val]
      refine ⟨by trivial,by trivial,?_⟩
      intro u
      simp only [Nat.not_lt_zero,↓reduceIte]
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let position : Fin G.n:=⟨remaining,indexBound⟩
      let next:=(pivotFlagStep input state position).val
      have tail:=ih (by omega) next
      rw [runPivotFlags]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.emit_val,Nat.add_sub_cancel,Comp.invoke_val]
      change (runPivotFlags input remaining (by omega) next).val.degree=state.degree ∧_
      constructor
      · exact tail.1.trans (pivotFlagStep_degree input state position)
      constructor
      · exact tail.2.1.trans (pivotFlagStep_pending input state position)
      intro u
      rw [tail.2.2 u]
      have degree : next.degreeValue u=state.degreeValue u :=by
        simp only [next,DegreeState.degreeValue,pivotFlagStep_degree]
      rw [degree]
      by_cases earlier : u.val<remaining
      · have distinct : position≠u :=by
          intro same
          have indices:=congrArg Fin.val same
          change remaining=u.val at indices
          omega
        have marker : next.values.markedValue u=state.values.markedValue u :=by
          simpa only [distinct,↓reduceIte] using pivotFlagStep_marked input state position u
        rw [marker]
        simp only [earlier,show u.val<remaining+1 by omega,↓reduceIte]
      · simp only [earlier,↓reduceIte]
        change (pivotFlagStep input state position).val.values.markedValue u=_
        rw [pivotFlagStep_marked]
        by_cases same : position=u
        · subst u
          simp only [ite_true,position,show remaining<remaining+1 by omega,↓reduceIte]
        · have different : remaining≠u.val :=by
            intro equal
            apply same
            exact Fin.ext equal
          have later : ¬u.val<remaining+1 :=by omega
          simp only [same,later,↓reduceIte]

 theorem buildPivotFlags_spec (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : DegreeState input) :
    (buildPivotFlags input initial).val.degree=initial.degree ∧
    (buildPivotFlags input initial).val.values.pending=initial.values.pending ∧
      ∀u,(buildPivotFlags input initial).val.values.markedValue u=
        pivotFlagValue (initial.values.markedValue u) (initial.degreeValue u) :=by
  have h:=runPivotFlags_spec input G.n (by rw [input.graph.nWord_eq]) initial
  unfold buildPivotFlags
  simp only [Comp.bindCertified_val,ReadonlyGraphInput.readNodeCount_val,Comp.invoke_val]
  refine ⟨h.1,h.2.1,?_⟩
  intro u
  simpa only [u.isLt,↓reduceIte] using h.2.2 u

end SSSP.Local.RetainedOwnerResidual
