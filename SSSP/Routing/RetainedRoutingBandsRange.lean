import SSSP.Routing.RetainedRoutingBandRange

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingBandInitialReference_valid : RoutingBandReferenceValid routingBandInitialReference :=by
  refine ⟨?_,True.intro⟩
  intro index member
  cases member

 theorem buildRoutingBands_class_bound {capacity : ℕ} (n : ℕ)
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) (i : Fin n) :
    ((buildRoutingBands n readWeight exponent before live bounded disjoint space).val.readAssigned i).val<
      (buildRoutingBands n readWeight exponent before live bounded disjoint space).val.current.used :=by
  let data:=(buildRoutingBands n readWeight exponent before live bounded disjoint space).val
  have refines:=buildRoutingBands_refines n readWeight exponent before live bounded disjoint space
  have valid:=routingBandReferencePass_valid readWeight exponent n 0 (by omega) routingBandInitialReference
    routingBandInitialReference_valid
  have done : i.val<data.processed :=by rw [data.processed_eq];exact i.isLt
  rw [RoutingBandsResult.readAssigned_val]
  exact routingBandRefines_class_bound data.current _ refines valid i done

end SSSP.Routing
