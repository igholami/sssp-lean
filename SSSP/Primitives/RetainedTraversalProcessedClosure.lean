import SSSP.Primitives.RetainedTraversalVertexCoverage
import SSSP.Primitives.RetainedTraversalStepQueue

/-! Processed-queue invariant of the actual traversal. Membership and finite
list prefixes below are erased proof views of the retained queue. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 def ProcessedClosed (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool) (state : RetainedTraversalState G layout) : Prop :=
    ∀vertex : Fin G.n,vertex.val∈(traversalQueueView state.queue).take state.headWord→
      ∀handle∈buckets.chain (Fin.cast node_eq.symm vertex),
        (eligible vertex (incidenceTargetSpec count_eq handle) (incidenceEdgeSpec count_eq handle)).val=true→
          state.ownerAt (incidenceTargetSpec count_eq handle)≠0

 theorem step_processedClosed (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written)
    (closed : ProcessedClosed buckets count_eq node_eq eligible state) :
    ProcessedClosed buckets count_eq node_eq eligible
      (state.step input buckets count_eq node_eq eligible active).val.val :=by
  intro vertex member handle belongs accepted
  rw [(state.step input buckets count_eq node_eq eligible active).val.property,
    step_processed_queue] at member
  rcases List.mem_append.mp member with old|single
  · have seen:=closed vertex old handle belongs accepted
    exact (step_sameAt input buckets count_eq node_eq eligible state active
      (incidenceTargetSpec count_eq handle) seen).seen seen
  · have same : vertex=(state.dequeue active).val.1 :=Fin.ext (List.mem_singleton.mp single)
    subst vertex
    exact scanVertex_coverage input buckets count_eq node_eq eligible (state.dequeue active).val.2
      (state.dequeue active).val.1 (state.dequeue_seen active) handle belongs accepted

 theorem drain_processedClosed (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (closed : ProcessedClosed buckets count_eq node_eq eligible state) :
    ProcessedClosed buckets count_eq node_eq eligible (state.drain input buckets count_eq node_eq eligible).val :=by
  rw [drain]
  simp only [Comp.bindCertified_val,Comp.wordLt_val,Comp.branchValue_val]
  by_cases active : state.headWord < state.queue.written
  · simp only [active,decide_true,↓reduceDIte,Comp.bindCertified_val,Comp.bind_val']
    exact drain_processedClosed input buckets count_eq node_eq eligible
      (state.step input buckets count_eq node_eq eligible active).val.val
      (step_processedClosed input buckets count_eq node_eq eligible state active closed)
  · simpa only [active,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_val] using closed
termination_by G.n-state.headWord
decreasing_by
  rw [(state.step input buckets count_eq node_eq eligible active).val.property]
  have within:=state.queue.written_le
  omega
end SSSP.Primitives.RetainedTraversalState
