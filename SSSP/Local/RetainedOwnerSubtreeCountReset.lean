import SSSP.Local.RetainedOwnerSubtreeCountStep

/-! Reuse the existing residual column for subtree mark counts. Every cell is
actually overwritten from the retained mark bit before accumulation starts. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def resetSubtreeCounts (input : RetainedMSTSelectionInput G T root capacity live)
    (zeroWord remaining : ℕ) (bound : remaining ≤ input.graph.nWord) (state : State input) : Comp (State input) :=
  Comp.bind (Comp.wordZeroGuard remaining) fun guard =>
    if stopped : guard.val=true then Comp.pure state else
      have positive : 0<remaining :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply stopped
        rw [guard.property,zero]
        rfl
      (Comp.emit .wordSub (remaining-1)).bindCertified fun previous previous_eq =>
        have before : previous < G.n :=by
          have size:=input.graph.nWord_eq
          simp only [Comp.emit_val] at previous_eq
          omega
        have nextBound : previous ≤ input.graph.nWord :=by
          simp only [Comp.emit_val] at previous_eq
          omega
        Comp.bind (resetMarkCountAt input state zeroWord ⟨previous,before⟩) fun next =>
          Comp.invoke fun _=>resetSubtreeCounts input zeroWord previous nextBound next
termination_by remaining
decreasing_by
  simp only [Comp.emit_val] at previous_eq
  omega

 theorem resetSubtreeCounts_cost (input : RetainedMSTSelectionInput G T root capacity live) (zeroWord : ℕ) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : State input),
      (resetSubtreeCounts input zeroWord remaining bound state).cost ≤ 14*remaining+2 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [resetSubtreeCounts]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        decide_true,↓reduceDIte,Comp.pure_cost]
      omega
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let position : Fin G.n:=⟨remaining,indexBound⟩
      have tailBound:=ih (by omega) (resetMarkCountAt input state zeroWord position).val
      rw [resetSubtreeCounts]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte,
        Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Nat.add_sub_cancel,
        resetMarkCountAt_cost,Comp.invoke_cost,Comp.invoke_val]
      change 2+(1+(10+(1+(resetSubtreeCounts input zeroWord remaining (by omega)
        (resetMarkCountAt input state zeroWord position).val).cost)))≤_
      omega

end SSSP.Local.RetainedOwnerResidual
