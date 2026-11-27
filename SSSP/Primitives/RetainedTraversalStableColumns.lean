import SSSP.Primitives.RetainedTraversalSeenPreservation

/-! Full-driver stability of already discovered cells, including the source's
nil parent and zero depth. Only the actual current columns are executed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem scanVertex_sameAt (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (current : Fin G.n) (currentSeen : state.ownerAt current≠0)
    (vertex : Fin G.n) (seen : state.ownerAt vertex≠0) :
    state.SameAt (scanVertex input buckets count_eq node_eq eligible state current currentSeen).val vertex :=by
  let prepared:=state.prepareRow current currentSeen
  let head:=readRetainedScalar buckets.heads buckets.heads_owned (Fin.cast node_eq.symm current)
  have head_eq : head.val=buckets.head (Fin.cast node_eq.symm current) :=readRetainedScalar_val _ _ _
  have bounded : head.val≤handles :=by rw [head_eq];exact buckets.head_le _
  have preparedSeen : prepared.val.frame.state.ownerAt vertex≠0 :=by
    simpa only [prepared,prepareRow_state] using seen
  exact RetainedTraversalRowFrame.walkRow_sameAt input buckets count_eq eligible head.val bounded
    prepared.val.frame vertex preparedSeen

 theorem step_sameAt (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (active : state.headWord < state.queue.written)
    (vertex : Fin G.n) (seen : state.ownerAt vertex≠0) :
    state.SameAt (step input buckets count_eq node_eq eligible state active).val.val vertex :=by
  exact (state.dequeue_sameAt active vertex).trans
    (scanVertex_sameAt input buckets count_eq node_eq eligible (state.dequeue active).val.2
      (state.dequeue active).val.1 (state.dequeue_seen active) vertex
      ((state.dequeue_sameAt active vertex).seen seen))

 theorem drain_sameAt (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (vertex : Fin G.n) (seen : state.ownerAt vertex≠0) :
    state.SameAt (drain input buckets count_eq node_eq eligible state).val vertex :=by
  rw [drain]
  simp only [Comp.bindCertified_val,Comp.wordLt_val,Comp.branchValue_val]
  by_cases active : state.headWord < state.queue.written
  · simp only [active,decide_true,↓reduceDIte,Comp.bindCertified_val,Comp.bind_val']
    have same:=step_sameAt input buckets count_eq node_eq eligible state active vertex seen
    exact same.trans (drain_sameAt input buckets count_eq node_eq eligible
      (state.step input buckets count_eq node_eq eligible active).val.val vertex (same.seen seen))
  · simpa only [active,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_val] using state.sameAt_refl vertex
termination_by G.n-state.headWord
decreasing_by
  rw [(state.step input buckets count_eq node_eq eligible active).val.property]
  have within:=state.queue.written_le
  omega
end SSSP.Primitives.RetainedTraversalState
