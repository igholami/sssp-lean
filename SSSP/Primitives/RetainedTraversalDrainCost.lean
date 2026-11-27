import SSSP.Primitives.RetainedTraversalDrain
import SSSP.Primitives.RetainedTraversalStepQueue

/-! Linear total traversal work, charged to the incidence row of each vertex
at its unique dequeue. The finite sum is proof-only, never a runtime budget. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem drain_cost (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost ≤ B) :
    (drain input buckets count_eq node_eq eligible state).cost ≤
      (B+46)*traversalRemainingWork (fun vertex=>(buckets.chain (Fin.cast node_eq.symm vertex)).length)
        (traversalQueueView state.queue) state.headWord+25*(G.n-state.headWord)+2 :=by
  rw [drain]
  simp only [Comp.bindCertified_cost,Comp.wordLt_cost,Comp.wordLt_val,
    Comp.branchValue_cost,Comp.branchValue_val]
  by_cases active : state.headWord < state.queue.written
  · let next:=step input buckets count_eq node_eq eligible state active
    have hb:=step_cost input buckets count_eq node_eq eligible state active B bound
    have rest:=drain_cost input buckets count_eq node_eq eligible next.val.val B bound
    have progress:=step_processed_queue input buckets count_eq node_eq eligible state active
    have fresh:=dequeue_fresh state active
    have drop:=traversalRemainingWork_drop
      (fun vertex : Fin G.n=>(buckets.chain (Fin.cast node_eq.symm vertex)).length)
      (traversalQueueView state.queue) (traversalQueueView next.val.val.queue)
      state.headWord (state.dequeue active).val.1 progress fresh
    have advanced : next.val.val.headWord=state.headWord+1 :=next.val.property
    rw [advanced] at rest
    have within:=state.queue.written_le
    have remaining : G.n-state.headWord=G.n-(state.headWord+1)+1 :=by omega
    simp only [active,decide_true,↓reduceDIte,Comp.bindCertified_cost,Comp.bind_cost',Comp.emit_cost]
    change 1+(1+(next.cost+(1+(drain input buckets count_eq node_eq eligible next.val.val).cost))) ≤ _
    change next.cost ≤ _ at hb
    rw [remaining]
    nlinarith
  · simp only [active,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_cost]
    omega
termination_by G.n-state.headWord
decreasing_by
  change G.n-next.val.val.headWord < G.n-state.headWord
  rw [next.val.property]
  have within:=state.queue.written_le
  omega

 theorem drain_cost_total (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost ≤ B) :
    (drain input buckets count_eq node_eq eligible state).cost ≤
      (B+46)*(∑vertex : Fin G.n,(buckets.chain (Fin.cast node_eq.symm vertex)).length)+25*G.n+2 :=by
  have hb:=drain_cost input buckets count_eq node_eq eligible state B bound
  have total:=traversalRemainingWork_le
    (fun vertex : Fin G.n=>(buckets.chain (Fin.cast node_eq.symm vertex)).length)
    (traversalQueueView state.queue) state.headWord
  nlinarith [Nat.sub_le G.n state.headWord]
end SSSP.Primitives.RetainedTraversalState
