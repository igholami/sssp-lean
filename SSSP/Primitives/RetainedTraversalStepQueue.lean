import SSSP.Primitives.RetainedTraversalStep
import SSSP.Primitives.TraversalRemainingWork

/-! The executed FIFO step consumes exactly its old head. The immutable prefix
of the append-only queue identifies every processed vertex without repetition. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem readQueued_value (state : RetainedTraversalState G layout) (index : Fin state.queue.written) :
    (state.readQueued index).val.val=(traversalQueueView state.queue)[index.val]'
      (by rw [traversalQueueView_length];exact index.isLt) :=by
  change (readRetainedScalarPrefix state.queue state.queue_owned
    ⟨index.val,index.isLt.trans_le state.queue.written_le⟩ index.isLt).val=_
  rw [readRetainedScalarPrefix_val]
  simp only [traversalQueueView,RetainedScalarPrefix.values,List.getElem_ofFn]

 theorem step_queue_prefix (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    traversalQueueView state.queue <+:
      traversalQueueView (step input buckets count_eq node_eq eligible state active).val.val.queue :=by
  unfold step
  simpa only [dequeue_queue] using
    (scanVertex_queue_prefix input buckets count_eq node_eq eligible (state.dequeue active).val.2
      (state.dequeue active).val.1 (state.dequeue_seen active))

 theorem step_processed_queue (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    (traversalQueueView (step input buckets count_eq node_eq eligible state active).val.val.queue).take
        (state.headWord+1)=
      (traversalQueueView state.queue).take state.headWord++[(state.dequeue active).val.1.val] :=by
  have priorPrefix := step_queue_prefix input buckets count_eq node_eq eligible state active
  obtain ⟨suffix,equal⟩ := priorPrefix
  rw [←equal,List.take_append_of_le_length (by rw [traversalQueueView_length];omega)]
  have indexBound : state.headWord < (traversalQueueView state.queue).length :=by
    rw [traversalQueueView_length];exact active
  rw [List.take_succ_eq_append_getElem indexBound]
  congr 2
  exact (readQueued_value state ⟨state.headWord,active⟩).symm

 theorem dequeue_fresh (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    (state.dequeue active).val.1.val ∉ (traversalQueueView state.queue).take state.headWord :=by
  intro member
  have sourceEq :=readQueued_value state ⟨state.headWord,active⟩
  change (state.dequeue active).val.1.val=_ at sourceEq
  rw [sourceEq] at member
  obtain ⟨index,indexBound,equal⟩:=List.getElem_of_mem member
  have less : index < state.headWord :=by
    have lengthBound:=List.length_take_le state.headWord (traversalQueueView state.queue)
    omega
  have lengthBound : state.headWord < (traversalQueueView state.queue).length :=by
    rw [traversalQueueView_length];exact active
  rw [List.getElem_take] at equal
  have same:=state.queue_nodup.eq_of_getElem_eq (less.trans lengthBound) lengthBound equal
  omega
end SSSP.Primitives.RetainedTraversalState
