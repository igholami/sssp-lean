import SSSP.Primitives.RetainedTraversalStartForest
import SSSP.Primitives.RetainedTraversalRowForest
import SSSP.Primitives.RetainedTraversalDrain

/-! Whole-loop forest correctness, proved over the charged execution and the
actual source-coherent incidence columns. No operation-count premise occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem dequeue_forest (state : RetainedTraversalState G layout)
    (active : state.headWord < state.queue.written) (facts : state.ForestFacts) :
    (state.dequeue active).val.2.ForestFacts :=
  ⟨facts.codes_zero,facts.unseen_zero,facts.parent_seen,facts.parent_edge,facts.parent_depth⟩

 theorem scanVertex_forest (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.ownerAt current≠0)
    (coherent : ∀handle∈buckets.chain (Fin.cast node_eq.symm current),incidenceSourceSpec count_eq handle=current)
    (facts : state.ForestFacts) :
    (scanVertex input buckets count_eq node_eq eligible state current seen).val.ForestFacts :=by
  let prepared:=state.prepareRow current seen
  let head:=readRetainedScalar buckets.heads buckets.heads_owned (Fin.cast node_eq.symm current)
  have head_eq : head.val=buckets.head (Fin.cast node_eq.symm current) :=readRetainedScalar_val _ _ _
  have bounded : head.val≤handles :=by rw [head_eq];exact buckets.head_le _
  have coherentHead : ∀handle∈buckets.chainFrom head.val,incidenceSourceSpec count_eq handle=current :=by
    simpa only [head_eq,RetainedHandleBuckets.chain] using coherent
  have preparedFacts : prepared.val.frame.state.ForestFacts :=by
    simpa only [prepared,prepareRow_state] using facts
  exact RetainedTraversalRowFrame.walkRow_forest input buckets count_eq eligible head.val bounded
    coherentHead prepared.val.frame preparedFacts

 theorem step_forest (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (coherent : ∀vertex : Fin G.n,∀handle∈buckets.chain (Fin.cast node_eq.symm vertex),
      incidenceSourceSpec count_eq handle=vertex)
    (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written)
    (facts : state.ForestFacts) :
    (step input buckets count_eq node_eq eligible state active).val.val.ForestFacts :=by
  exact scanVertex_forest input buckets count_eq node_eq eligible (state.dequeue active).val.2
    (state.dequeue active).val.1 (state.dequeue_seen active) (coherent _) (state.dequeue_forest active facts)

 theorem drain_forest (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (coherent : ∀vertex : Fin G.n,∀handle∈buckets.chain (Fin.cast node_eq.symm vertex),
      incidenceSourceSpec count_eq handle=vertex)
    (state : RetainedTraversalState G layout) (facts : state.ForestFacts) :
    (drain input buckets count_eq node_eq eligible state).val.ForestFacts :=by
  rw [drain]
  simp only [Comp.bindCertified_val,Comp.wordLt_val,Comp.branchValue_val]
  by_cases active : state.headWord < state.queue.written
  · simp only [active,decide_true,↓reduceDIte,Comp.bindCertified_val,Comp.bind_val']
    exact drain_forest input buckets count_eq node_eq eligible coherent
      (state.step input buckets count_eq node_eq eligible active).val.val
      (step_forest input buckets count_eq node_eq eligible coherent state active facts)
  · simpa only [active,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_val] using facts
termination_by G.n-state.headWord
decreasing_by
  rw [(state.step input buckets count_eq node_eq eligible active).val.property]
  have within:=state.queue.written_le
  omega
end SSSP.Primitives.RetainedTraversalState
