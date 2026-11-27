import SSSP.Local.RetainedOwnerResidualStep

/-! Execute the actual retained parent order backwards. The only recursion
budget is the returned node-count word; every test, decrement, index load,
step call, and recursive call is recorded. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def run (input : RetainedMSTSelectionInput G T root capacity live) (blockWord remaining : ℕ)
    (bound : remaining≤ input.graph.nWord) (state : State input) : Comp (State input) :=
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
        have nextBound : previous≤ input.graph.nWord :=by
          simp only [Comp.emit_val] at previous_eq
          omega
        Comp.bind (input.readOrder ⟨previous,before⟩) fun node =>
        Comp.bind (Comp.invoke fun _=>step input blockWord state node) fun next =>
          Comp.invoke fun _=>run input blockWord previous nextBound next
termination_by remaining
decreasing_by
  simp only [Comp.emit_val] at previous_eq
  omega

set_option backward.isDefEq.respectTransparency false in
 theorem run_cost (input : RetainedMSTSelectionInput G T root capacity live) (blockWord : ℕ) :
    ∀remaining (bound : remaining≤ input.graph.nWord) (state : State input),
      (run input blockWord remaining bound state).cost≤ 36*remaining+2 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [run]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        decide_true,↓reduceDIte,Comp.pure_cost]
      omega
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining < G.n :=by have:=input.graph.nWord_eq;omega
      let position : Fin G.n:=⟨remaining,indexBound⟩
      let node:=(input.readOrder position).val
      have stepBound:=step_cost input blockWord state node
      have tailBound:=ih (by omega) (step input blockWord state node).val
      rw [run]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte,
        Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Nat.add_sub_cancel,
        RetainedMSTSelectionInput.readOrder_cost,Comp.invoke_cost,Comp.invoke_val]
      change 2+(1+(4+((1+(step input blockWord state node).cost)+
        (1+(run input blockWord remaining (by omega) (step input blockWord state node).val).cost))))≤_
      omega

end SSSP.Local.RetainedOwnerResidual
