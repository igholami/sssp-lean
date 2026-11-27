import SSSP.Primitives.RetainedTraversalRowCoverage

/-! A finished vertex scan discovers every accepted stored incidence target. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem scanVertex_coverage (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (current : Fin G.n) (seen : state.ownerAt current≠0)
    (query : Fin handles) (belongs : query∈buckets.chain (Fin.cast node_eq.symm current))
    (accepted : (eligible current (incidenceTargetSpec count_eq query) (incidenceEdgeSpec count_eq query)).val=true) :
    (scanVertex input buckets count_eq node_eq eligible state current seen).val.ownerAt
      (incidenceTargetSpec count_eq query)≠0 :=by
  let prepared:=state.prepareRow current seen
  let head:=readRetainedScalar buckets.heads buckets.heads_owned (Fin.cast node_eq.symm current)
  have head_eq : head.val=buckets.head (Fin.cast node_eq.symm current) :=readRetainedScalar_val _ _ _
  have bounded : head.val≤handles :=by rw [head_eq];exact buckets.head_le _
  have belongsHead : query∈buckets.chainFrom head.val :=by
    simpa only [head_eq,RetainedHandleBuckets.chain] using belongs
  exact RetainedTraversalRowFrame.walkRow_coverage input buckets count_eq eligible head.val bounded
    prepared.val.frame query belongsHead accepted
end SSSP.Primitives.RetainedTraversalState
