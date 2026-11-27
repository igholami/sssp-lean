import SSSP.Primitives.RetainedTraversalVertexRow

/-! Discovery only appends queue entries. These are erased prefix facts about
actual stores; they do not construct a second execution or a runtime list. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

 theorem enqueueNeighbor_queue (frame : RetainedTraversalRowFrame layout current params)
    (neighbor : Fin G.n) (edge : Fin G.m)
    (unseen : frame.state.owner.cells[neighbor.val]'(by rw [frame.state.owner.size_eq];exact neighbor.isLt)=0) :
    traversalQueueView (frame.enqueueNeighbor neighbor edge unseen).val.state.queue=
      traversalQueueView frame.state.queue++[neighbor.val] :=by
  unfold enqueueNeighbor
  rw [RetainedTraversalState.enqueue_queue]
  exact RetainedScalarPrefix.append_values _ _ _ _

 theorem visitIncidence_queue_prefix (input : ReadonlyGraphInput capacity G layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (handle : Fin handles) (frame : RetainedTraversalRowFrame layout current params) :
    traversalQueueView frame.state.queue <+:
      traversalQueueView (visitIncidence input count_eq eligible handle frame).val.state.queue :=by
  rw [visitIncidence_val]
  dsimp only
  split_ifs
  · rw [enqueueNeighbor_queue]
    exact List.prefix_append _ _
  all_goals exact List.prefix_refl _

 theorem walkRow_queue_prefix (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ handles) (frame : RetainedTraversalRowFrame layout current params) :
    traversalQueueView frame.state.queue <+:
      traversalQueueView (walkRow input buckets count_eq eligible position bounded frame).val.state.queue :=by
  apply walkRow_preserves input buckets count_eq eligible
    (fun next=>traversalQueueView frame.state.queue <+: traversalQueueView next.state.queue)
    _ position bounded frame (List.prefix_refl _)
  intro handle next before
  exact before.trans (visitIncidence_queue_prefix input count_eq eligible handle next)
end SSSP.Primitives.RetainedTraversalRowFrame

namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem scanVertex_queue_prefix (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0) :
    traversalQueueView state.queue <+:
      traversalQueueView (scanVertex input buckets count_eq node_eq eligible state current seen).val.queue :=by
  unfold scanVertex
  simp only [Comp.invoke_val]
  simpa only [prepareRow_state] using
    (RetainedTraversalRowFrame.walkRow_queue_prefix input buckets count_eq eligible _ _
      (state.prepareRow current seen).val.frame)
end SSSP.Primitives.RetainedTraversalState
