import SSSP.Routing.RetainedRoutingBandPass

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem runRoutingBandPass_cost {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (fuel cursor : ℕ) (bounds : cursor+fuel≤n)
    (state : RoutingBandColumns capacity n cursor live)
    (B : ℕ) (body : ∀i,(readWeight i).cost≤B) :
    (runRoutingBandPass readWeight exponent fuel cursor bounds state).cost≤(B+5*exponent+24)*fuel+2 :=by
  induction fuel generalizing cursor with
  | zero=>rw [runRoutingBandPass];simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    let row : Fin n:=⟨cursor,by omega⟩
    let weight:=Comp.invoke fun _=>readWeight row
    let updated:=Comp.invoke fun _=>RoutingBandColumns.process row state exponent weight.val
    let next:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub (fuel+1-1)
    have nextBound : next.val+remaining.val≤n :=by change cursor+1+(fuel+1-1)≤n;omega
    have tail:=ih next.val (by change cursor+1+fuel≤n;omega) updated.val
    change (runRoutingBandPass readWeight exponent remaining.val next.val nextBound updated.val).cost≤
      (B+5*exponent+24)*fuel+2 at tail
    have weightCost : weight.cost≤B+1 :=by
      have h:=body row
      dsimp only [weight]
      rw [Comp.invoke_cost]
      omega
    have updateCost : updated.cost≤5*exponent+18 :=by
      have h:=RoutingBandColumns.process_cost row state exponent weight.val
      dsimp only [updated]
      rw [Comp.invoke_cost]
      omega
    have notStopped : ¬(Comp.wordZeroGuard (fuel+1)).val.val=true :=by
      rw [Comp.wordZeroGuard_val]
      simp
    have costEq : (runRoutingBandPass readWeight exponent (fuel+1) cursor bounds state).cost=
        5+weight.cost+updated.cost+(runRoutingBandPass readWeight exponent remaining.val next.val nextBound updated.val).cost :=by
      rw [runRoutingBandPass,Comp.bind_cost',dif_neg notStopped,Comp.wordZeroGuard_cost]
      change 2+(weight.trace++updated.trace++next.trace++remaining.trace++[Op.call]++
        (runRoutingBandPass readWeight exponent remaining.val next.val nextBound updated.val).trace).length=_
      simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
      have hn : next.trace.length=1 :=rfl
      have hr : remaining.trace.length=1 :=rfl
      omega
    rw [costEq]
    simp only [Nat.mul_succ]
    omega

end SSSP.Routing
