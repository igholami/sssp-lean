import SSSP.Primitives.RetainedTraversalState
import SSSP.Primitives.RetainedPrefixAllocationFrame
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Primitives.RetainedScalarGeneration

/-! Actual traversal allocation: one unread queue and four zero-filled scalar
columns. The zero certificates are erased proofs of the executed fills. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedTraversalStorage {capacity : ℕ} (sizeWord : ℕ)
    (before : ScalarArena capacity) (prior : List (ScalarSpan capacity)) where
  queue : RetainedPrefixAllocation ℕ sizeWord before prior
  owner : RetainedScalarAllocation ℕ sizeWord queue.after (queue.table.span::prior)
  parent : RetainedScalarAllocation ℕ sizeWord owner.after (owner.table.span::queue.table.span::prior)
  edge : RetainedScalarAllocation ℕ sizeWord parent.after
    (parent.table.span::owner.table.span::queue.table.span::prior)
  depth : RetainedScalarAllocation ℕ sizeWord edge.after
    (edge.table.span::parent.table.span::owner.table.span::queue.table.span::prior)
  queue_empty : queue.table.written=0
  owner_zero : ∀i : Fin sizeWord,owner.table.cells[i.val]'(by rw [owner.table.size_eq];exact i.isLt)=0
  parent_zero : ∀i : Fin sizeWord,parent.table.cells[i.val]'(by rw [parent.table.size_eq];exact i.isLt)=0
  edge_zero : ∀i : Fin sizeWord,edge.table.cells[i.val]'(by rw [edge.table.size_eq];exact i.isLt)=0
  depth_zero : ∀i : Fin sizeWord,depth.table.cells[i.val]'(by rw [depth.table.size_eq];exact i.isLt)=0

namespace RetainedTraversalStorage
variable {capacity sizeWord : ℕ} {before : ScalarArena capacity} {prior : List (ScalarSpan capacity)}

@[simp] theorem cursor (storage : RetainedTraversalStorage sizeWord before prior) :
    storage.depth.after.cursor=before.cursor+15+5*sizeWord :=by
  rw [storage.depth.after_cursor,storage.edge.after_cursor,storage.parent.after_cursor,
    storage.owner.after_cursor,storage.queue.after_cursor]
  ring

@[inline] def layout {n : ℕ} (storage : RetainedTraversalStorage sizeWord before prior) (same : sizeWord=n) :
    RetainedTraversalLayout capacity n prior where
  after:=storage.depth.after
  queueSpan:=storage.queue.table.span
  ownerSpan:=storage.owner.table.span
  parentSpan:=storage.parent.table.span
  edgeSpan:=storage.edge.table.span
  depthSpan:=storage.depth.table.span
  queue_length:=storage.queue.table.span_length_eq.trans same
  owner_length:=storage.owner.table.span_length_eq.trans same
  parent_length:=storage.parent.table.span_length_eq.trans same
  edge_length:=storage.edge.table.span_length_eq.trans same
  depth_length:=storage.depth.table.span_length_eq.trans same
  bounded:=storage.depth.live_bounded
  disjoint:=storage.depth.owned.2
end RetainedTraversalStorage

@[inline] noncomputable def allocateRetainedTraversalStorage {capacity : ℕ} (sizeWord : ℕ)
    (before : ScalarArena capacity) (prior : List (ScalarSpan capacity))
    (bounded : ∀span∈prior,span.limit≤before.cursor) (disjoint : prior.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+15+5*sizeWord≤capacity) :
    Comp (RetainedTraversalStorage sizeWord before prior) :=by
  let queue:=Comp.invoke fun _=>reserveRetainedScalarPrefix .word 0 before prior bounded disjoint sizeWord (by omega)
  have ownerSpace : queue.val.after.cursor+3+sizeWord≤capacity :=by rw [queue.val.after_cursor];omega
  let owner:=Comp.invoke fun _=>initializeRetainedScalarArray .word 0 queue.val.after
    (queue.val.table.span::prior) queue.val.live_bounded queue.val.owned.2 sizeWord ownerSpace
  have parentSpace : owner.val.after.cursor+3+sizeWord≤capacity :=by
    rw [owner.val.after_cursor,queue.val.after_cursor];omega
  let parent:=Comp.invoke fun _=>initializeRetainedScalarArray .word 0 owner.val.after
    (owner.val.table.span::queue.val.table.span::prior) owner.val.live_bounded owner.val.owned.2 sizeWord parentSpace
  have edgeSpace : parent.val.after.cursor+3+sizeWord≤capacity :=by
    rw [parent.val.after_cursor,owner.val.after_cursor,queue.val.after_cursor];omega
  let edge:=Comp.invoke fun _=>initializeRetainedScalarArray .word 0 parent.val.after
    (parent.val.table.span::owner.val.table.span::queue.val.table.span::prior)
    parent.val.live_bounded parent.val.owned.2 sizeWord edgeSpace
  have depthSpace : edge.val.after.cursor+3+sizeWord≤capacity :=by
    rw [edge.val.after_cursor,parent.val.after_cursor,owner.val.after_cursor,queue.val.after_cursor];omega
  let depth:=Comp.invoke fun _=>initializeRetainedScalarArray .word 0 edge.val.after
    (edge.val.table.span::parent.val.table.span::owner.val.table.span::queue.val.table.span::prior)
    edge.val.live_bounded edge.val.owned.2 sizeWord depthSpace
  refine ⟨{
    queue:=queue.val
    owner:=owner.val
    parent:=parent.val
    edge:=edge.val
    depth:=depth.val
    queue_empty:=rfl
    owner_zero:=?_
    parent_zero:=?_
    edge_zero:=?_
    depth_zero:=?_},queue.trace++owner.trace++parent.trace++edge.trace++depth.trace⟩
  · exact initializeRetainedScalarArray_at .word 0 queue.val.after
      (queue.val.table.span::prior) queue.val.live_bounded queue.val.owned.2 sizeWord ownerSpace
  · exact initializeRetainedScalarArray_at .word 0 owner.val.after
      (owner.val.table.span::queue.val.table.span::prior) owner.val.live_bounded owner.val.owned.2 sizeWord parentSpace
  · exact initializeRetainedScalarArray_at .word 0 parent.val.after
      (parent.val.table.span::owner.val.table.span::queue.val.table.span::prior)
      parent.val.live_bounded parent.val.owned.2 sizeWord edgeSpace
  · exact initializeRetainedScalarArray_at .word 0 edge.val.after
      (edge.val.table.span::parent.val.table.span::owner.val.table.span::queue.val.table.span::prior)
      edge.val.live_bounded edge.val.owned.2 sizeWord depthSpace

 theorem allocateRetainedTraversalStorage_cost {capacity : ℕ} (sizeWord : ℕ)
    (before : ScalarArena capacity) (prior : List (ScalarSpan capacity))
    (bounded : ∀span∈prior,span.limit≤before.cursor) (disjoint : prior.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+15+5*sizeWord≤capacity) :
    (allocateRetainedTraversalStorage sizeWord before prior bounded disjoint space).cost=32*sizeWord+76 :=by
  unfold allocateRetainedTraversalStorage
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.invoke_cost,reserveRetainedScalarPrefix_cost,initializeRetainedScalarArray_cost]
  omega
end SSSP.Primitives
