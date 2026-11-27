import SSSP.Routing.RetainedRoutingBandProcessRefinement
import SSSP.Routing.RetainedRoutingBandPass

/-! Erased reference of the complete actual indexed band scan. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def routingBandReferencePass {n : ℕ} (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (fuel cursor : ℕ) (bounds : cursor+fuel≤n) (reference : RoutingBandReference) : RoutingBandReference :=
  match fuel with
  | 0=>reference
  | k+1=>routingBandReferencePass readWeight exponent k (cursor+1) (by omega)
      (routingBandReferenceStep exponent (readWeight ⟨cursor,by omega⟩).val reference)

 theorem runRoutingBandPass_refines {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (fuel cursor : ℕ) (bounds : cursor+fuel≤n)
    (state : RoutingBandColumns capacity n cursor live) (reference : RoutingBandReference)
    (refines : RoutingBandRefines state reference) :
    RoutingBandRefines (runRoutingBandPass readWeight exponent fuel cursor bounds state).val.2
      (routingBandReferencePass readWeight exponent fuel cursor bounds reference) :=by
  induction fuel generalizing cursor reference with
  | zero=>
    have stopped : (Comp.wordZeroGuard 0).val.val=true :=by rw [Comp.wordZeroGuard_val];rfl
    rw [runRoutingBandPass,Comp.bind_val',dif_pos stopped]
    exact refines
  | succ fuel ih=>
    let row : Fin n:=⟨cursor,by omega⟩
    let weight:=Comp.invoke fun _=>readWeight row
    let updated:=Comp.invoke fun _=>RoutingBandColumns.process row state exponent weight.val
    let next:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub (fuel+1-1)
    have nextBound : next.val+remaining.val≤n :=by change cursor+1+(fuel+1-1)≤n;omega
    let nextReference:=routingBandReferenceStep exponent (readWeight row).val reference
    have post:=routingBandProcess_refines row state reference refines exponent (readWeight row).val
    have tail:=ih next.val (by change cursor+1+fuel≤n;omega) updated.val nextReference post
    have notStopped : ¬(Comp.wordZeroGuard (fuel+1)).val.val=true :=by rw [Comp.wordZeroGuard_val];simp
    rw [runRoutingBandPass,Comp.bind_val',dif_neg notStopped]
    change RoutingBandRefines (runRoutingBandPass readWeight exponent remaining.val next.val nextBound updated.val).val.2
      (routingBandReferencePass readWeight exponent remaining.val next.val nextBound nextReference)
    exact tail

end SSSP.Routing
