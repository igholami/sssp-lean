import SSSP.Primitives.RetainedTraversalState

/-! Erased finite-queue arguments. Queue capacity follows from actual owner
cells and distinct written IDs; no runtime cardinality or search is performed. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

@[simp] theorem traversalQueueView_length {capacity n : ℕ} (queue : RetainedScalarPrefix capacity ℕ n) :
    (traversalQueueView queue).length = queue.written :=RetainedScalarPrefix.values_length queue

 theorem traversalQueueView_append {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (queue : RetainedScalarPrefix capacity ℕ n) (owned : ScalarPrefixOwnership live queue)
    (value : ℕ) (room : queue.written < n) :
    traversalQueueView (appendRetainedScalarPrefix queue owned value room).val = traversalQueueView queue ++ [value] :=
  RetainedScalarPrefix.append_values queue owned value room

namespace RetainedTraversalState
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem queue_room (state : RetainedTraversalState G layout) (vertex : Fin G.n)
    (unseen : state.owner.cells[vertex.val]'(by rw [state.owner.size_eq];exact vertex.isLt) = 0) :
    state.queue.written < G.n :=by
  have absent : vertex.val ∉ traversalQueueView state.queue :=by
    intro member
    exact (state.owner_iff vertex).mpr member unseen
  have distinct : (vertex.val :: traversalQueueView state.queue).Nodup :=
    List.nodup_cons.mpr ⟨absent,state.queue_nodup⟩
  have small : ∀ value ∈ vertex.val :: traversalQueueView state.queue, value < G.n :=by
    intro value member
    rcases List.mem_cons.mp member with equal|old
    · simpa only [equal] using vertex.isLt
    · exact state.queue_valid value old
  have subset : (vertex.val :: traversalQueueView state.queue).toFinset ⊆ Finset.range G.n :=by
    intro value member
    exact Finset.mem_range.mpr (small value (List.mem_toFinset.mp member))
  have bound := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup distinct,Finset.card_range,List.length_cons,traversalQueueView_length] at bound
  omega
end RetainedTraversalState
end SSSP.Primitives
