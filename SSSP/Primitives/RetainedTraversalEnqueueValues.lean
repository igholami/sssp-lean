import SSSP.Primitives.RetainedTraversalEnqueueCost

/-! Erased observations of the exact columns returned by a discovery step.
These expose the charged stores without unfolding the complete state proof. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}
variable (state : RetainedTraversalState G layout) (vertex : Fin G.n)
    (code parentCode edgeCode depthWord : ℕ)
    (positive : 0 < code) (codeBound : code ≤ G.n) (parentBound : parentCode ≤ G.n)
    (edgeBound : edgeCode ≤ G.m) (depthBound : depthWord ≤ state.queue.written)
    (unseen : state.owner.cells[vertex.val]'(by rw [state.owner.size_eq];exact vertex.isLt) = 0)

local notation "execution" => state.enqueue vertex code parentCode edgeCode depthWord
  positive codeBound parentBound edgeBound depthBound unseen

theorem enqueue_owner : (execution).val.owner=
    (writeRetainedScalar state.owner state.owner_owned vertex code).val :=rfl

theorem enqueue_parent : (execution).val.parent=
    (writeRetainedScalar state.parent state.parent_owned vertex parentCode).val :=rfl

theorem enqueue_edge : (execution).val.edge=
    (writeRetainedScalar state.edge state.edge_owned vertex edgeCode).val :=rfl

theorem enqueue_depth : (execution).val.depth=
    (writeRetainedScalar state.depth state.depth_owned vertex depthWord).val :=rfl

theorem enqueue_queue : (execution).val.queue=
    (appendRetainedScalarPrefix state.queue state.queue_owned vertex.val (state.queue_room vertex unseen)).val :=rfl
end SSSP.Primitives.RetainedTraversalState
