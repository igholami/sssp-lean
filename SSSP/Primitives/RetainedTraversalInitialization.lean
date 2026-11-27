import SSSP.Primitives.RetainedTraversalStorage
import SSSP.Primitives.RetainedTraversalQueueFacts
import SSSP.Primitives.RetainedScalarReadTransport
import SSSP.Primitives.RetainedPrefixTransport
import SSSP.Primitives.RetainedTraversalForestFacts
import SSSP.Primitives.ReadonlyGraphPrefixExtension

/-! Executed traversal initialization. Allocation snapshots are local to this
constructor: only descriptors, supplied readonly input columns and the current
mutable columns are returned. All length changes below are erased transports. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure InitializedRetainedTraversal {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior) where
  layout : RetainedTraversalLayout capacity G.n prior
  graph : ReadonlyGraphInput capacity G layout.live
  state : RetainedTraversalState G layout
  forestFacts : state.ForestFacts
  owner_zero : ∀vertex : Fin G.n,
    state.owner.cells[vertex.val]'(by rw [state.owner.size_eq];exact vertex.isLt)=0

@[inline] def RetainedTraversalStorage.borrowGraph {capacity sizeWord : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior)
    (storage : RetainedTraversalStorage sizeWord input.arena prior) (same : sizeWord=G.n) :
    ReadonlyGraphInput capacity G (storage.layout same).live :=
  ((((input.extendPrefix storage.queue).extend storage.owner).extend storage.parent).extend storage.edge).extend storage.depth

noncomputable def initializeRetainedTraversal {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior)
    (space : input.arena.cursor+15+5*input.nWord≤capacity) :
    Comp (InitializedRetainedTraversal input) :=by
  let allocated:=allocateRetainedTraversalStorage input.nWord input.arena prior input.bounded input.disjoint space
  let storage:=allocated.val
  let layout:=storage.layout input.nWord_eq
  let head:=Comp.wordAdd 0 0
  let queue:=storage.queue.table.castLength input.nWord_eq
  let owner:=storage.owner.table.castLength input.nWord_eq
  let parent:=storage.parent.table.castLength input.nWord_eq
  let edge:=storage.edge.table.castLength input.nWord_eq
  let depth:=storage.depth.table.castLength input.nWord_eq
  have empty : queue.written=0 :=by
    rw [RetainedScalarPrefix.castLength_written]
    exact storage.queue_empty
  have noQueued : traversalQueueView queue=[] :=List.eq_nil_of_length_eq_zero (by rw [traversalQueueView_length,empty])
  have ownerZero : ∀i : Fin G.n,owner.cells[i.val]'(by rw [owner.size_eq];exact i.isLt)=0 :=
    RetainedScalarArray.castLength_constant storage.owner.table input.nWord_eq 0 storage.owner_zero
  have parentZero : ∀i : Fin G.n,parent.cells[i.val]'(by rw [parent.size_eq];exact i.isLt)=0 :=
    RetainedScalarArray.castLength_constant storage.parent.table input.nWord_eq 0 storage.parent_zero
  have edgeZero : ∀i : Fin G.n,edge.cells[i.val]'(by rw [edge.size_eq];exact i.isLt)=0 :=
    RetainedScalarArray.castLength_constant storage.edge.table input.nWord_eq 0 storage.edge_zero
  let state : RetainedTraversalState G layout:={
    queue:=queue
    owner:=owner
    parent:=parent
    edge:=edge
    depth:=depth
    queue_span:=RetainedScalarPrefix.castLength_span _ _
    owner_span:=RetainedScalarArray.castLength_span _ _
    parent_span:=RetainedScalarArray.castLength_span _ _
    edge_span:=RetainedScalarArray.castLength_span _ _
    depth_span:=RetainedScalarArray.castLength_span _ _
    headWord:=head.val
    head_le:=by simp only [head,Comp.wordAdd_val,empty];exact le_rfl
    queue_valid:=by intro value member;rw [noQueued] at member;exact False.elim (List.not_mem_nil member)
    queue_nodup:=by rw [noQueued];exact List.nodup_nil
    owner_iff:=by intro vertex;rw [ownerZero,noQueued];simp
    owner_bound:=by intro vertex;rw [ownerZero];exact Nat.zero_le _
    parent_bound:=by intro vertex;rw [parentZero];exact Nat.zero_le _
    edge_bound:=by intro vertex;rw [edgeZero];exact Nat.zero_le _
    depth_bound:=by intro vertex seen;exact False.elim (seen (ownerZero vertex)) }
  exact ⟨⟨layout,RetainedTraversalStorage.borrowGraph input storage input.nWord_eq,state,RetainedTraversalState.forestFacts_of_zero state parentZero edgeZero,ownerZero⟩,allocated.trace++head.trace⟩

 theorem initializeRetainedTraversal_cost {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior)
    (space : input.arena.cursor+15+5*input.nWord≤capacity) :
    (initializeRetainedTraversal input space).cost=32*input.nWord+77 :=by
  unfold initializeRetainedTraversal
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,allocateRetainedTraversalStorage_cost,Comp.wordAdd_cost]
end SSSP.Primitives
