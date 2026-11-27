import SSSP.Routing.RetainedRoutingBandPassRefinement
import SSSP.Routing.RetainedRoutingBands

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def routingBandInitialReference : RoutingBandReference :=⟨none,[],[]⟩

 theorem buildRoutingBandColumns_refines {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) :
    RoutingBandRefines (buildRoutingBandColumns n before live bounded disjoint space).val.current routingBandInitialReference :=by
  let data:=(buildRoutingBandColumns n before live bounded disjoint space).val
  have zero : data.current.used=0 :=by have:=data.current.used_le;omega
  change RoutingBandRefines data.current routingBandInitialReference
  refine ⟨zero,?_,?_,zero⟩
  · simp only [zero,List.take_zero,routingBandInitialReference,List.reverse_nil]
  · simp only [List.take_zero,routingBandInitialReference,List.reverse_nil]

 theorem buildRoutingBands_refines {capacity : ℕ} (n : ℕ)
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) :
    RoutingBandRefines (buildRoutingBands n readWeight exponent before live bounded disjoint space).val.current
      (routingBandReferencePass readWeight exponent n 0 (by omega) routingBandInitialReference) :=by
  let initial:=buildRoutingBandColumns n before live bounded disjoint space
  have start:=buildRoutingBandColumns_refines n before live bounded disjoint space
  have final:=runRoutingBandPass_refines readWeight exponent n 0 (by omega) initial.val.current routingBandInitialReference start
  unfold buildRoutingBands
  simp only [Comp.invoke_val]
  exact final

end SSSP.Routing
