import SSSP.Primitives.RetainedTraversalVertexRow
import SSSP.Primitives.RetainedTraversalQueueRead

/-! One complete FIFO step. The actual dequeue determines the source vertex;
all discoveries are recorded in the same current arrays and queue. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

noncomputable def step (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written) :
    Comp {next : RetainedTraversalState G layout //next.headWord=state.headWord+1} :=by
  let popped:=state.dequeue active
  let run:=popped.val.2.scanVertex input buckets count_eq node_eq eligible popped.val.1 (state.dequeue_seen active)
  exact ⟨⟨run.val,(scanVertex_head _ _ _ _ _ _ _ _).trans (dequeue_head state active)⟩,
    popped.trace++run.trace⟩

 theorem step_cost (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost ≤ B) :
    (step input buckets count_eq node_eq eligible state active).cost ≤
      (B+46)*(buckets.chain (Fin.cast node_eq.symm (state.dequeue active).val.1)).length+22 :=by
  have hb:=scanVertex_cost input buckets count_eq node_eq eligible (state.dequeue active).val.2
    (state.dequeue active).val.1 (state.dequeue_seen active) B bound
  unfold step
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,dequeue_cost]
  omega
end SSSP.Primitives.RetainedTraversalState
