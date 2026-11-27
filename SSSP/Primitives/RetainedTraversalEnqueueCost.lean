import SSSP.Primitives.RetainedTraversalEnqueue

/-! Exact cost of the actual discovery writes and queue append. No declared
instruction lump is injected: all five returned primitive traces are summed. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem enqueue_cost (state : RetainedTraversalState G layout) (vertex : Fin G.n)
    (code parentCode edgeCode depthWord : ℕ)
    (positive : 0 < code) (codeBound : code ≤ G.n) (parentBound : parentCode ≤ G.n)
    (edgeBound : edgeCode ≤ G.m) (depthBound : depthWord ≤ state.queue.written)
    (unseen : state.owner.cells[vertex.val]'(by rw [state.owner.size_eq];exact vertex.isLt) = 0) :
    (state.enqueue vertex code parentCode edgeCode depthWord positive codeBound parentBound edgeBound depthBound unseen).cost=21 :=by
  unfold enqueue
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,writeRetainedScalar_cost,appendRetainedScalarPrefix_cost]

@[simp] theorem enqueue_written (state : RetainedTraversalState G layout) (vertex : Fin G.n)
    (code parentCode edgeCode depthWord : ℕ)
    (positive : 0 < code) (codeBound : code ≤ G.n) (parentBound : parentCode ≤ G.n)
    (edgeBound : edgeCode ≤ G.m) (depthBound : depthWord ≤ state.queue.written)
    (unseen : state.owner.cells[vertex.val]'(by rw [state.owner.size_eq];exact vertex.isLt) = 0) :
    (state.enqueue vertex code parentCode edgeCode depthWord positive codeBound parentBound edgeBound depthBound unseen).val.queue.written=
      state.queue.written+1 :=
  appendRetainedScalarPrefix_written state.queue state.queue_owned vertex.val (state.queue_room vertex unseen)

@[simp] theorem enqueue_head (state : RetainedTraversalState G layout) (vertex : Fin G.n)
    (code parentCode edgeCode depthWord : ℕ)
    (positive : 0 < code) (codeBound : code ≤ G.n) (parentBound : parentCode ≤ G.n)
    (edgeBound : edgeCode ≤ G.m) (depthBound : depthWord ≤ state.queue.written)
    (unseen : state.owner.cells[vertex.val]'(by rw [state.owner.size_eq];exact vertex.isLt) = 0) :
    (state.enqueue vertex code parentCode edgeCode depthWord positive codeBound parentBound edgeBound depthBound unseen).val.headWord=
      state.headWord :=rfl
end SSSP.Primitives.RetainedTraversalState
