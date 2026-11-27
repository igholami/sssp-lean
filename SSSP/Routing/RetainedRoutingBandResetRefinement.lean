import SSSP.Routing.RetainedRoutingBandReference

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingBandReset_refines {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (cursor : Fin n) (state : RoutingBandColumns capacity n cursor.val live)
    (reference : RoutingBandReference) (refines : RoutingBandRefines state reference)
    (exponent : ℕ) (weight : ℝ) :
    RoutingBandRefines (RoutingBandColumns.reset cursor state exponent weight).val
      (routingBandReferenceReset exponent weight reference) :=by
  have cap : state.used<n :=by have:=state.used_le;exact lt_of_le_of_lt this cursor.isLt
  let slot : Fin n:=⟨state.used,cap⟩
  have anchorEq:=routingPrefixWrite state.anchors state.anchorsOwned slot weight
  have classEq:=routingPrefixWrite state.assigned state.assignedOwned cursor state.used
  refine ⟨?_,?_,?_,?_⟩
  · change state.used+1=(weight::reference.anchorsRev).length
    rw [List.length_cons,refines.used_eq]
  · change (writeRetainedScalar state.anchors state.anchorsOwned slot weight).val.cells.toList.take (state.used+1)=
      (weight::reference.anchorsRev).reverse
    simpa only [slot,refines.anchors_eq,List.reverse_cons] using anchorEq
  · change (writeRetainedScalar state.assigned state.assignedOwned cursor state.used).val.cells.toList.take (cursor.val+1)=
      (reference.anchorsRev.length::reference.classesRev).reverse
    simpa only [refines.classes_eq,refines.used_eq,List.reverse_cons] using classEq
  · change 0<state.used+1 ∧state.used=reference.anchorsRev.length ∧
      (Comp.doubleReal exponent weight).val=(2:ℝ)^exponent*weight
    exact ⟨by omega,refines.used_eq,Comp.doubleReal_val _ _⟩

end SSSP.Routing
