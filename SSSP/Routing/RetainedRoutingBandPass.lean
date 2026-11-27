import SSSP.Routing.RetainedRoutingBandStepCost

/-! Forward band scan with an actual returned cursor register. No erased
prefix sum is evaluated to manufacture an operational array length. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def runRoutingBandPass {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (fuel cursor : ℕ) (bounds : cursor+fuel≤n)
    (state : RoutingBandColumns capacity n cursor live) :
    Comp ((processed : ℕ)×RoutingBandColumns capacity n processed live) :=
  (Comp.wordZeroGuard fuel).bind fun guard=>
  if stopped : guard.val=true then Comp.pure ⟨cursor,state⟩ else
    have positive : 0<fuel :=by
      by_contra not
      have zero : fuel=0 :=by omega
      exact stopped (by rw [guard.property,zero];rfl)
    let row : Fin n:=⟨cursor,by omega⟩
    let weight:=Comp.invoke fun _=>readWeight row
    let updated:=Comp.invoke fun _=>RoutingBandColumns.process row state exponent weight.val
    let next:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub (fuel-1)
    let tail:=runRoutingBandPass readWeight exponent remaining.val next.val
      (by change cursor+1+(fuel-1)≤n;omega) updated.val
    ⟨tail.val,weight.trace++updated.trace++next.trace++remaining.trace++[Op.call]++tail.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega

 theorem runRoutingBandPass_cursor {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (fuel cursor : ℕ) (bounds : cursor+fuel≤n)
    (state : RoutingBandColumns capacity n cursor live) :
    (runRoutingBandPass readWeight exponent fuel cursor bounds state).val.1=cursor+fuel :=by
  induction fuel generalizing cursor with
  | zero=>rw [runRoutingBandPass];simp [Comp.bind_val',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    rw [runRoutingBandPass]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
      decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val,Comp.emit_val,Nat.add_sub_cancel]
    rw [ih]
    omega

end SSSP.Routing
