import SSSP.Local.RetainedCorridorTotalsDepthCost
import SSSP.Local.RetainedCorridorWalkPathCost

/-! Sharp cost of the actual combined corridor maximum/length walk. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}
 theorem walkCorridorTotals_cost_path {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTSelectionInput G T root capacity live)
    (fuel : ℕ) (x y : Fin G.n) (best : CorridorCandidate G) (total : ℝ) (enough : (treePath T x y).edges≤fuel) :
    (walkCorridorTotals input fuel x y best total).cost≤44*(treePath T x y).edges+2 :=by
  obtain ⟨a,ax,ay,budget⟩:=exists_corridorPathBudget T root x y
  have adequate : corridorDepthBudget (rootedOfTree T root) a x y≤fuel:=by rw [budget];exact enough
  have bound:=walkCorridorTotals_cost_ancestor input fuel x y a best total ax ay adequate
  simpa only [budget] using bound

 theorem walkCorridorTotals_cost_nodeWord {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (total : ℝ) :
    (walkCorridorTotals input input.graph.nWord x y best total).cost≤44*(treePath T x y).edges+2 :=by
  apply walkCorridorTotals_cost_path
  have bound:=(treePath T x y).nodup_edges_lt (treePath_nodup T x y)
  rw [input.graph.nWord_eq]
  exact bound.le

end SSSP.Local
