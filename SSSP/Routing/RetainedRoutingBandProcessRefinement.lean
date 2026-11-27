import SSSP.Routing.RetainedRoutingBandResetRefinement

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingBandProcess_fit {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (cursor : Fin n) (state : RoutingBandColumns capacity n cursor.val live)
    (reference : RoutingBandReference) (refines : RoutingBandRefines state reference)
    (exponent : ℕ) (weight : ℝ) (positive : 0<state.used) (fits : weight<state.upper) :
    RoutingBandRefines (RoutingBandColumns.process cursor state exponent weight).val
      {reference with classesRev:=state.currentBand::reference.classesRev} :=by
  have nonzero : state.used≠0 :=by omega
  have classEq:=routingPrefixWrite state.assigned state.assignedOwned cursor state.currentBand
  simp only [RoutingBandColumns.process,Comp.wordZeroGuard_val,nonzero,decide_false,Bool.false_eq_true,
    ↓reduceIte,Comp.realLt,Comp.emit_val,fits,decide_true]
  refine ⟨refines.used_eq,refines.anchors_eq,?_,refines.current_eq⟩
  change (writeRetainedScalar state.assigned state.assignedOwned cursor state.currentBand).val.cells.toList.take (cursor.val+1)=
    (state.currentBand::reference.classesRev).reverse
  simpa only [refines.classes_eq,List.reverse_cons] using classEq

 theorem routingBandProcess_refines {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (cursor : Fin n) (state : RoutingBandColumns capacity n cursor.val live)
    (reference : RoutingBandReference) (refines : RoutingBandRefines state reference)
    (exponent : ℕ) (weight : ℝ) :
    RoutingBandRefines (RoutingBandColumns.process cursor state exponent weight).val
      (routingBandReferenceStep exponent weight reference) :=by
  have current:=refines.current_eq
  cases hcurrent : reference.current with
  | none=>
    have zero : state.used=0 :=by simpa only [hcurrent] using current
    have post:=routingBandReset_refines cursor state reference refines exponent weight
    simpa only [routingBandReferenceStep,hcurrent,RoutingBandColumns.process,Comp.wordZeroGuard_val,
      zero,decide_true,↓reduceIte,Comp.invoke_val] using post
  | some pair=>
    rcases pair with ⟨index,upper⟩
    have cur : 0<state.used ∧state.currentBand=index ∧state.upper=upper :=by
      simpa only [hcurrent] using current
    have nonzero : state.used≠0 :=by have:=cur.1;omega
    by_cases fits : weight<upper
    · have actualFits : weight<state.upper :=by simpa only [cur.2.2] using fits
      have post:=routingBandProcess_fit cursor state reference refines exponent weight cur.1 actualFits
      simpa only [routingBandReferenceStep,hcurrent,fits,↓reduceIte,cur.2.1] using post
    · have actualFits : ¬weight<state.upper :=by simpa only [cur.2.2] using fits
      have post:=routingBandReset_refines cursor state reference refines exponent weight
      simpa only [routingBandReferenceStep,hcurrent,fits,↓reduceIte,RoutingBandColumns.process,
        Comp.wordZeroGuard_val,nonzero,decide_false,Bool.false_eq_true,Comp.realLt,Comp.emit_val,actualFits,Comp.invoke_val] using post

end SSSP.Routing
