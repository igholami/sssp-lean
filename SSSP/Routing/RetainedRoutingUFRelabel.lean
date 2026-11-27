import SSSP.Routing.RetainedRoutingUF
import SSSP.Model.ControlPrimitives

/-! Relabel one smaller component through its actual next-pointer column.
The cached size controls the loop; tails point to themselves, so every next
read is a bounded Fin r and no null-pointer subtraction is performed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def relabelRoutingChain {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (next : RetainedScalarArray capacity (Fin r) r) (nextOwned : ScalarArrayOwnership live next)
    (fuel : ℕ) (vertex target : Fin r)
    (comp : RetainedScalarArray capacity (Fin r) r) (compOwned : ScalarArrayOwnership live comp)
    (apart : next.span.Disjoint comp.span) :
    Comp {current : RetainedScalarArray capacity (Fin r) r //current.span=comp.span} :=
  (Comp.wordZeroGuard fuel).bind fun guard=>
  if stopped : guard.val=true then Comp.pure ⟨comp,rfl⟩ else
    have positive : 0<fuel :=by
      by_contra not
      have zero : fuel=0 :=by omega
      exact stopped (by rw [guard.property,zero];rfl)
    let nextVertex:=readRetainedScalar next nextOwned vertex
    let written:=writeRetainedScalar comp compOwned vertex target
    let remaining:=Comp.emit .wordSub (fuel-1)
    let rest:=relabelRoutingChain next nextOwned remaining.val nextVertex.val target written.val
      (writeRetainedScalar_owned _ _ _ _) (by rw [writeRetainedScalar_span];exact apart)
    ⟨⟨rest.val.val,rest.val.property.trans (writeRetainedScalar_span comp compOwned vertex target)⟩,
      nextVertex.trace++written.trace++remaining.trace++[Op.call]++rest.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega

theorem relabelRoutingChain_cost {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (next : RetainedScalarArray capacity (Fin r) r) (nextOwned : ScalarArrayOwnership live next)
    (fuel : ℕ) (vertex target : Fin r)
    (comp : RetainedScalarArray capacity (Fin r) r) (compOwned : ScalarArrayOwnership live comp)
    (apart : next.span.Disjoint comp.span) :
    (relabelRoutingChain next nextOwned fuel vertex target comp compOwned apart).cost≤12*fuel+2 :=by
  induction fuel generalizing vertex comp with
  | zero=>rw [relabelRoutingChain];simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    rw [relabelRoutingChain,Comp.bind_cost']
    simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel]
    let nextVertex:=readRetainedScalar next nextOwned vertex
    let written:=writeRetainedScalar comp compOwned vertex target
    have tail:=ih nextVertex.val written.val (writeRetainedScalar_owned _ _ _ _)
      (by rw [writeRetainedScalar_span];exact apart)
    have readCost:=readRetainedScalar_cost next nextOwned vertex
    have writeCost:=writeRetainedScalar_cost comp compOwned vertex target
    dsimp only [nextVertex,written] at tail
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    simp only [Comp.cost] at tail readCost writeCost
    omega

end SSSP.Routing
