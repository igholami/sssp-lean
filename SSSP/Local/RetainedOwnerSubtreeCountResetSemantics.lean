import SSSP.Local.RetainedOwnerSubtreeCountReset

/-! The reset uses current A₀ cells and preserves them. It overwrites exactly
the initialized prefix of the reused word column. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[simp] theorem resetMarkCountAt_marked (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (zeroWord : ℕ) (v : Fin G.n) :
    (resetMarkCountAt input state zeroWord v).val.marked=state.marked :=rfl

 theorem resetMarkCountAt_pending (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (zeroWord : ℕ) (v u : Fin G.n) :
    (resetMarkCountAt input state zeroWord v).val.pendingValue u=
      if v=u then zeroWord+(if state.markedValue v then 1 else 0) else state.pendingValue u :=by
  unfold resetMarkCountAt
  simp only [Comp.bind_val',readRetainedScalar_val,incrementMarked_val]
  exact State.setPending_value _ _ _ _

 theorem resetSubtreeCounts_spec (input : RetainedMSTSelectionInput G T root capacity live) (zeroWord : ℕ) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : State input),
    (resetSubtreeCounts input zeroWord remaining bound state).val.marked=state.marked ∧
      ∀u,(resetSubtreeCounts input zeroWord remaining bound state).val.pendingValue u=
        if u.val<remaining then zeroWord+(if state.markedValue u then 1 else 0) else state.pendingValue u :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [resetSubtreeCounts]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,Nat.not_lt_zero,
        ↓reduceIte,true_and]
      intro u
      trivial
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let position : Fin G.n:=⟨remaining,indexBound⟩
      let next:=(resetMarkCountAt input state zeroWord position).val
      have tail:=ih (by omega) next
      rw [resetSubtreeCounts]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.emit_val,Nat.add_sub_cancel,Comp.invoke_val]
      change (resetSubtreeCounts input zeroWord remaining (by omega) next).val.marked=state.marked ∧_
      constructor
      · exact tail.1.trans (resetMarkCountAt_marked input state zeroWord position)
      · intro u
        rw [tail.2 u]
        have marks : next.markedValue u=state.markedValue u :=by
          simp only [next,State.markedValue,resetMarkCountAt_marked]
        rw [marks]
        by_cases earlier : u.val<remaining
        · simp only [earlier,↓reduceIte,show u.val<remaining+1 by omega]
        · simp only [earlier,↓reduceIte]
          change (resetMarkCountAt input state zeroWord position).val.pendingValue u=_
          rw [resetMarkCountAt_pending]
          by_cases same : position=u
          · subst u
            simp only [ite_true,position,show remaining<remaining+1 by omega,↓reduceIte]
          · have different : remaining≠u.val :=by
              intro equal
              apply same
              exact Fin.ext equal
            have later : ¬u.val<remaining+1 :=by omega
            simp only [same,later,↓reduceIte]

end SSSP.Local.RetainedOwnerResidual
