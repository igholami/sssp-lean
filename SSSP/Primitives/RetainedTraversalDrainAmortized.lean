import SSSP.Primitives.RetainedTraversalDrainCost

/-! Potential retained across component traversals. This prevents a fresh
vertex/edge allowance per component when rooting a forest or contracting zero
components. The potential is a mathematical sum over actual unprocessed rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 def pendingWork (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (node_eq : nodes=G.n) (B : ℕ) (state : RetainedTraversalState G layout) : ℕ :=
    (B+46)*traversalRemainingWork (fun vertex=>(buckets.chain (Fin.cast node_eq.symm vertex)).length)
      (traversalQueueView state.queue) state.headWord+25*(G.n-state.headWord)

 theorem drain_cost_amortized (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost ≤ B) :
    (drain input buckets count_eq node_eq eligible state).cost+
      pendingWork buckets node_eq B (drain input buckets count_eq node_eq eligible state).val ≤
        pendingWork buckets node_eq B state+2 :=by
  rw [drain]
  simp only [Comp.bindCertified_cost,Comp.bindCertified_val,Comp.wordLt_cost,Comp.wordLt_val,
    Comp.branchValue_cost,Comp.branchValue_val]
  by_cases active : state.headWord < state.queue.written
  · let next:=step input buckets count_eq node_eq eligible state active
    have hb:=step_cost input buckets count_eq node_eq eligible state active B bound
    have rest:=drain_cost_amortized input buckets count_eq node_eq eligible next.val.val B bound
    have drop:=traversalRemainingWork_drop
      (fun vertex : Fin G.n=>(buckets.chain (Fin.cast node_eq.symm vertex)).length)
      (traversalQueueView state.queue) (traversalQueueView next.val.val.queue)
      state.headWord (state.dequeue active).val.1
      (step_processed_queue input buckets count_eq node_eq eligible state active) (dequeue_fresh state active)
    have advanced : next.val.val.headWord=state.headWord+1 :=next.val.property
    have within:=state.queue.written_le
    have remaining : G.n-state.headWord=G.n-(state.headWord+1)+1 :=by omega
    have budget : pendingWork buckets node_eq B state=
        pendingWork buckets node_eq B next.val.val+
          (B+46)*(buckets.chain (Fin.cast node_eq.symm (state.dequeue active).val.1)).length+25 :=by
      unfold pendingWork
      rw [advanced,drop,remaining]
      ring
    simp only [active,decide_true,↓reduceDIte,Comp.bindCertified_cost,Comp.bindCertified_val,
      Comp.bind_cost',Comp.bind_val',Comp.emit_cost]
    change (1+(1+(next.cost+(1+(drain input buckets count_eq node_eq eligible next.val.val).cost))))+
      pendingWork buckets node_eq B (drain input buckets count_eq node_eq eligible next.val.val).val ≤ _
    change next.cost ≤ _ at hb
    omega
  · simp only [active,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_cost,Comp.pure_val]
    omega
termination_by G.n-state.headWord
decreasing_by
  change G.n-next.val.val.headWord < G.n-state.headWord
  rw [next.val.property]
  have within:=state.queue.written_le
  omega
end SSSP.Primitives.RetainedTraversalState
