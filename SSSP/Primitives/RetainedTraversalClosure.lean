import SSSP.Primitives.RetainedTraversalProcessedClosure

/-! At FIFO exhaustion every discovered vertex's entire accepted row has been
processed. This is a consequence of the actual cursor, not a traversal oracle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem drain_closed (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (closed : ProcessedClosed buckets count_eq node_eq eligible state)
    (vertex : Fin G.n) (seen : (state.drain input buckets count_eq node_eq eligible).val.ownerAt vertex≠0)
    (handle : Fin handles) (belongs : handle∈buckets.chain (Fin.cast node_eq.symm vertex))
    (accepted : (eligible vertex (incidenceTargetSpec count_eq handle) (incidenceEdgeSpec count_eq handle)).val=true) :
    (state.drain input buckets count_eq node_eq eligible).val.ownerAt (incidenceTargetSpec count_eq handle)≠0 :=by
  let output:=(state.drain input buckets count_eq node_eq eligible).val
  have invariant:=drain_processedClosed input buckets count_eq node_eq eligible state closed
  have exhausted:=drain_exhausted input buckets count_eq node_eq eligible state
  have member : vertex.val∈(traversalQueueView output.queue).take output.headWord :=by
    have queued:=(output.owner_iff vertex).mp seen
    change output.headWord=output.queue.written at exhausted
    rw [exhausted,←traversalQueueView_length output.queue,List.take_length]
    exact queued
  exact invariant vertex member handle belongs accepted
end SSSP.Primitives.RetainedTraversalState
