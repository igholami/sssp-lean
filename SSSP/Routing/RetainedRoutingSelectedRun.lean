import SSSP.Routing.RetainedRoutingSelectedPass
import SSSP.Routing.RetainedRoutingMergeRunRefinement

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem buildRoutingMergeRun_selected_reference {capacity r count : ℕ}
    (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+30+13*r≤capacity) :
    RoutingMergeSelectedRefines readEvent (buildRoutingMergeRun readEvent before live bounded disjoint space).val.current
      (routingKruskalPassReference readEvent count 0 (by omega) (kruskalInit r)) :=by
  let initial:=buildRoutingMergeColumns r before live bounded disjoint space
  have initialCore:=buildRoutingMergeColumns_core r before live bounded disjoint space
  have initialSelected:=buildRoutingMergeColumns_selected readEvent before live bounded disjoint space
  have final:=runRoutingMergePass_selected readEvent count 0 (by omega) initial.val.current
    (kruskalInit r) initialCore initialSelected (slInit_inv r)
  unfold buildRoutingMergeRun
  simp only [Comp.invoke_val]
  exact final

 theorem buildRoutingMergeRun_selected_paper {capacity r count : ℕ}
    (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (w : Sym2 (Fin r)→ℝ)
    (weights : ∀i,(readEvent i).val.weight=w s((readEvent i).val.source,(readEvent i).val.target))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+30+13*r≤capacity) :
    RoutingMergeSelectedRefines readEvent (buildRoutingMergeRun readEvent before live bounded disjoint space).val.current
      (kruskalLoop w (kruskalInit r) (routingKruskalRows readEvent count 0 (by omega))).val :=by
  have final:=buildRoutingMergeRun_selected_reference readEvent before live bounded disjoint space
  rwa [routingKruskalPass_paper readEvent w weights] at final

end SSSP.Routing
