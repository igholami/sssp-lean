import SSSP.Primitives.RetainedTraversalStart
import SSSP.Primitives.RetainedTraversalDrainAmortized

/-! Starting another component appends its source after the old queue. It
therefore preserves the mathematical work already discharged by earlier
components. No processed-prefix computation is performed by the algorithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem startComponent_queue (state : RetainedTraversalState G layout) (source : Fin G.n)
    (code : ℕ) (positive : 0 < code) (fits : code ≤ G.n)
    (unseen : state.owner.cells[source.val]'(by rw [state.owner.size_eq];exact source.isLt) = 0) :
    traversalQueueView (state.startComponent source code positive fits unseen).val.queue=
      traversalQueueView state.queue++[source.val] :=by
  unfold startComponent
  rw [enqueue_queue]
  exact RetainedScalarPrefix.append_values _ _ _ _

 theorem startComponent_pending (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (node_eq : nodes=G.n) (B : ℕ)
    (state : RetainedTraversalState G layout) (source : Fin G.n)
    (code : ℕ) (positive : 0 < code) (fits : code ≤ G.n)
    (unseen : state.owner.cells[source.val]'(by rw [state.owner.size_eq];exact source.isLt) = 0) :
    pendingWork buckets node_eq B (state.startComponent source code positive fits unseen).val=
      pendingWork buckets node_eq B state :=by
  have sameHead : (state.startComponent source code positive fits unseen).val.headWord=state.headWord :=rfl
  unfold pendingWork traversalRemainingWork
  rw [sameHead,startComponent_queue,List.take_append_of_le_length
    (by rw [traversalQueueView_length];exact state.head_le)]
end SSSP.Primitives.RetainedTraversalState
