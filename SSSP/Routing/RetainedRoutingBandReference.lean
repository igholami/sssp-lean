import SSSP.Routing.RetainedRoutingBandStep
import SSSP.Routing.RetainedRoutingPrefixWrite

/-! Erased reference state for the actual band columns. Lists here are
mathematical views of initialized prefixes, never runtime storage. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingBandReference where
  current : Option (ℕ×ℝ)
  anchorsRev : List ℝ
  classesRev : List ℕ

noncomputable def routingBandReferenceReset (exponent : ℕ) (weight : ℝ)
    (reference : RoutingBandReference) : RoutingBandReference where
  current:=some (reference.anchorsRev.length,(2:ℝ)^exponent*weight)
  anchorsRev:=weight::reference.anchorsRev
  classesRev:=reference.anchorsRev.length::reference.classesRev

noncomputable def routingBandReferenceStep (exponent : ℕ) (weight : ℝ)
    (reference : RoutingBandReference) : RoutingBandReference :=
  match reference.current with
  | none=>routingBandReferenceReset exponent weight reference
  | some (index,upper)=>if weight<upper then {reference with classesRev:=index::reference.classesRev}
    else routingBandReferenceReset exponent weight reference

structure RoutingBandRefines {capacity n processed : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingBandColumns capacity n processed live) (reference : RoutingBandReference) : Prop where
  used_eq : state.used=reference.anchorsRev.length
  anchors_eq : state.anchors.cells.toList.take state.used=reference.anchorsRev.reverse
  classes_eq : state.assigned.cells.toList.take processed=reference.classesRev.reverse
  current_eq : match reference.current with
    | none=>state.used=0
    | some (index,upper)=>0<state.used ∧state.currentBand=index ∧state.upper=upper

end SSSP.Routing
