import SSSP.Primitives.RetainedTraversalQueueFacts
import SSSP.Model.ControlPrimitives

/-! Queue reads and cursor advance come from actual prefix cells and charged
word addition. Queue membership is only an erased range/seen certificate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

@[inline] def readQueued (state : RetainedTraversalState G layout) (i : Fin state.queue.written) : Comp (Fin G.n) :=by
  let index : Fin G.n:=⟨i.val,i.isLt.trans_le state.queue.written_le⟩
  let run:=readRetainedScalarPrefix state.queue state.queue_owned index i.isLt
  have member : run.val ∈ traversalQueueView state.queue :=by
    rw [readRetainedScalarPrefix_val]
    change _ ∈ state.queue.values
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  exact ⟨⟨run.val,state.queue_valid _ member⟩,run.trace⟩

@[simp] theorem readQueued_cost (state : RetainedTraversalState G layout) (i : Fin state.queue.written) :
    (state.readQueued i).cost=4 :=
  readRetainedScalarPrefix_cost state.queue state.queue_owned
    ⟨i.val,i.isLt.trans_le state.queue.written_le⟩ i.isLt

theorem readQueued_member (state : RetainedTraversalState G layout) (i : Fin state.queue.written) :
    (state.readQueued i).val.val ∈ traversalQueueView state.queue :=by
  change (readRetainedScalarPrefix state.queue state.queue_owned
    ⟨i.val,i.isLt.trans_le state.queue.written_le⟩ i.isLt).val ∈ _
  rw [readRetainedScalarPrefix_val]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem readQueued_seen (state : RetainedTraversalState G layout) (i : Fin state.queue.written) :
    state.owner.cells[(state.readQueued i).val.val]'
      (by rw [state.owner.size_eq];exact (state.readQueued i).val.isLt) ≠ 0 :=
  (state.owner_iff (state.readQueued i).val).mpr (state.readQueued_member i)

@[inline] def dequeue (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    Comp (Fin G.n × RetainedTraversalState G layout) :=by
  let vertex:=state.readQueued ⟨state.headWord,active⟩
  let advanced:=Comp.wordAdd state.headWord 1
  let next : RetainedTraversalState G layout:={state with
    headWord:=advanced.val
    head_le:=by change state.headWord+1≤state.queue.written;omega}
  exact ⟨(vertex.val,next),vertex.trace++advanced.trace⟩

@[simp] theorem dequeue_cost (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    (state.dequeue active).cost=5 :=by
  unfold dequeue
  simp only [Comp.cost,List.length_append]
  change (state.readQueued ⟨state.headWord,active⟩).cost+(Comp.wordAdd state.headWord 1).cost=5
  rw [readQueued_cost,Comp.wordAdd_cost]

@[simp] theorem dequeue_head (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    (state.dequeue active).val.2.headWord=state.headWord+1 :=rfl
@[simp] theorem dequeue_queue (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    (state.dequeue active).val.2.queue=state.queue :=rfl
@[simp] theorem dequeue_owner (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    (state.dequeue active).val.2.owner=state.owner :=rfl

theorem dequeue_seen (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    (state.dequeue active).val.2.owner.cells[(state.dequeue active).val.1.val]'
      (by rw [(state.dequeue active).val.2.owner.size_eq];exact (state.dequeue active).val.1.isLt) ≠ 0 :=
  state.readQueued_seen ⟨state.headWord,active⟩
end SSSP.Primitives.RetainedTraversalState
