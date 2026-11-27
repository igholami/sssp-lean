import SSSP.Primitives.RetainedScalarArray
import SSSP.Primitives.RetainedPrefixValues
import SSSP.Model.Graph

/-! Current scalar columns for a shared graph traversal. Queue contents below
are an erased observation of the written prefix, never a runtime list. The
same traversal supports selected-tree rooting, components and final tight-edge
parent recovery. Layouts retain only allocated descriptors, not old arrays. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedTraversalLayout (capacity n : ℕ) (prior : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  queueSpan : ScalarSpan capacity
  ownerSpan : ScalarSpan capacity
  parentSpan : ScalarSpan capacity
  edgeSpan : ScalarSpan capacity
  depthSpan : ScalarSpan capacity
  queue_length : queueSpan.length = n
  owner_length : ownerSpan.length = n
  parent_length : parentSpan.length = n
  edge_length : edgeSpan.length = n
  depth_length : depthSpan.length = n
  bounded : ∀ span ∈ depthSpan :: edgeSpan :: parentSpan :: ownerSpan :: queueSpan :: prior,
    span.limit ≤ after.cursor
  disjoint : (depthSpan :: edgeSpan :: parentSpan :: ownerSpan :: queueSpan :: prior).Pairwise ScalarSpan.Disjoint

@[inline] def RetainedTraversalLayout.live {capacity n : ℕ} {prior : List (ScalarSpan capacity)}
    (layout : RetainedTraversalLayout capacity n prior) : List (ScalarSpan capacity) :=
  layout.depthSpan :: layout.edgeSpan :: layout.parentSpan :: layout.ownerSpan :: layout.queueSpan :: prior

/-- This view is used solely in propositions and traversal correctness proofs. -/
def traversalQueueView {capacity n : ℕ} (queue : RetainedScalarPrefix capacity ℕ n) : List ℕ :=
  queue.values

structure RetainedTraversalState {capacity : ℕ} (G : Multigraph) {prior : List (ScalarSpan capacity)}
    (layout : RetainedTraversalLayout capacity G.n prior) where
  queue : RetainedScalarPrefix capacity ℕ G.n
  owner : RetainedScalarArray capacity ℕ G.n
  parent : RetainedScalarArray capacity ℕ G.n
  edge : RetainedScalarArray capacity ℕ G.n
  depth : RetainedScalarArray capacity ℕ G.n
  queue_span : queue.span = layout.queueSpan
  owner_span : owner.span = layout.ownerSpan
  parent_span : parent.span = layout.parentSpan
  edge_span : edge.span = layout.edgeSpan
  depth_span : depth.span = layout.depthSpan
  headWord : ℕ
  head_le : headWord ≤ queue.written
  queue_valid : ∀ value ∈ traversalQueueView queue, value < G.n
  queue_nodup : (traversalQueueView queue).Nodup
  owner_iff : ∀ vertex : Fin G.n,
    owner.cells[vertex.val]'(by rw [owner.size_eq];exact vertex.isLt) ≠ 0 ↔ vertex.val ∈ traversalQueueView queue
  owner_bound : ∀ vertex : Fin G.n,owner.cells[vertex.val]'(by rw [owner.size_eq];exact vertex.isLt) ≤ G.n
  parent_bound : ∀ vertex : Fin G.n,parent.cells[vertex.val]'(by rw [parent.size_eq];exact vertex.isLt) ≤ G.n
  edge_bound : ∀ vertex : Fin G.n,edge.cells[vertex.val]'(by rw [edge.size_eq];exact vertex.isLt) ≤ G.m
  depth_bound : ∀ vertex : Fin G.n,
    owner.cells[vertex.val]'(by rw [owner.size_eq];exact vertex.isLt) ≠ 0 →
      depth.cells[vertex.val]'(by rw [depth.size_eq];exact vertex.isLt) < queue.written

namespace RetainedTraversalState
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem queue_owned (state : RetainedTraversalState G layout) : ScalarPrefixOwnership layout.live state.queue :=by
  refine ⟨?_,layout.disjoint⟩
  rw [state.queue_span]
  simp [RetainedTraversalLayout.live]
 theorem owner_owned (state : RetainedTraversalState G layout) : ScalarArrayOwnership layout.live state.owner :=by
  refine ⟨?_,layout.disjoint⟩
  rw [state.owner_span]
  simp [RetainedTraversalLayout.live]
 theorem parent_owned (state : RetainedTraversalState G layout) : ScalarArrayOwnership layout.live state.parent :=by
  refine ⟨?_,layout.disjoint⟩
  rw [state.parent_span]
  simp [RetainedTraversalLayout.live]
 theorem edge_owned (state : RetainedTraversalState G layout) : ScalarArrayOwnership layout.live state.edge :=by
  refine ⟨?_,layout.disjoint⟩
  rw [state.edge_span]
  simp [RetainedTraversalLayout.live]
 theorem depth_owned (state : RetainedTraversalState G layout) : ScalarArrayOwnership layout.live state.depth :=by
  refine ⟨?_,layout.disjoint⟩
  rw [state.depth_span]
  simp [RetainedTraversalLayout.live]
end RetainedTraversalState
end SSSP.Primitives
