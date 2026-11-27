import SSSP.Routing.RetainedDijkstraDistanceInvariant
import SSSP.Routing.RetainedDijkstraRelaxationLabels

/-! Shortest-distance safety of the actual extract and relaxation stores.
These lemmas are erased analysis, and add no tests or assumptions to execution. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

 theorem relaxEdge_admissible {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (state : RetainedDijkstraState capacity G.n live)
    (source origin : Fin G.n) (edge : Fin G.m) (incident : edge∈G.adj origin)
    (distance : ℝ) (exactFrom : (distance : WithTop ℝ)=G.dist source origin)
    (oldLower : ∀query,G.dist source query≤label state query) :
    ∀query,G.dist source query≤
      label (state.relaxEdge (G.otherEnd origin edge) edge distance (G.w edge)).val query :=by
  apply label_relaxEdge_lower state _ edge distance (G.w edge) (G.dist source) oldLower
  have edgeStep:=G.edgeStep_otherEnd ((G.adj_mem origin edge).mp incident)
  have bound:=G.dist_le_add_edge (s:=source) edgeStep
  rw [←exactFrom,←WithTop.coe_add] at bound
  exact bound

 theorem relaxEdge_settled_view {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity n live) {m : ℕ}
    (vertex : Fin n) (edge : Fin m) (distance weight : ℝ) (query : Fin n) :
    settled (state.relaxEdge vertex edge distance weight).val query=settled state query :=by
  unfold settled
  simp only [readRetainedScalar_val,RetainedDijkstraState.relaxEdge_settled]

 theorem extractReady_exact_settled {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (state : RetainedDijkstraState capacity G.n live)
    (source : Fin G.n) (invariant : DistanceInvariant G source state)
    (nonempty : state.heap.sizeWord≠0) :
    ∀query,settled (state.extractReady nonempty).val.2.2 query=true→
      label (state.extractReady nonempty).val.2.2 query=G.dist source query :=by
  intro query processed
  rw [label_extractReady]
  unfold settled at processed
  rw [RetainedDijkstraState.extractReady_settledRead] at processed
  by_cases same : (state.extractReady nonempty).val.2.1=query
  · subst query
    rw [extracted_label state invariant.queue nonempty]
    exact extracted_distance state invariant.queue source nonempty invariant.source_zero
      invariant.admissible invariant.frontier
  · rw [if_neg same] at processed
    exact invariant.exact_settled query processed

 theorem relaxEdge_exact_settled {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (state : RetainedDijkstraState capacity G.n live)
    (source : Fin G.n) (vertex : Fin G.n) (edge : Fin G.m) (distance weight : ℝ)
    (oldExact : ∀query,settled state query=true→label state query=G.dist source query) :
    ∀query,settled (state.relaxEdge vertex edge distance weight).val query=true→
      label (state.relaxEdge vertex edge distance weight).val query=G.dist source query :=by
  intro query processed
  rw [relaxEdge_settled_view] at processed
  rw [label_relaxEdge_processed state vertex edge distance weight query processed]
  exact oldExact query processed

end SSSP.Routing.DijkstraAnalysis
