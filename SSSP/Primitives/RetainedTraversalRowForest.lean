import SSSP.Primitives.RetainedTraversalNeighborForest
import SSSP.Primitives.RetainedTraversalRowPreservationOn
import SSSP.Primitives.RetainedIncidenceEdgeStep
import SSSP.Primitives.RetainedTraversalPreparedRow

/-! Correctness of all parent/edge/depth stores in a complete executed row.
Source coherence is supplied by the checked incidence constructor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

 theorem visitIncidence_forest (input : ReadonlyGraphInput capacity G layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (handle : Fin handles) (coherent : incidenceSourceSpec count_eq handle=current)
    (frame : RetainedTraversalRowFrame layout current params) (facts : frame.state.ForestFacts) :
    (visitIncidence input count_eq eligible handle frame).val.state.ForestFacts :=by
  have incident:=incidence_edgeStep count_eq handle
  rw [coherent] at incident
  rw [visitIncidence_val]
  dsimp only
  split_ifs
  · exact enqueueNeighbor_forest frame _ _ _ facts incident
  all_goals exact facts

 theorem walkRow_forest (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ handles)
    (coherent : ∀handle∈buckets.chainFrom position,incidenceSourceSpec count_eq handle=current)
    (frame : RetainedTraversalRowFrame layout current params) (facts : frame.state.ForestFacts) :
    (walkRow input buckets count_eq eligible position bounded frame).val.state.ForestFacts :=by
  apply walkRow_preservesOn input buckets count_eq eligible (fun next=>next.state.ForestFacts)
    position bounded _ frame facts
  intro handle belongs next invariant
  exact visitIncidence_forest input count_eq eligible handle (coherent handle belongs) next invariant
end SSSP.Primitives.RetainedTraversalRowFrame
