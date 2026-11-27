import SSSP.Primitives.RetainedTraversalRowPreservation
import SSSP.Primitives.RetainedTraversalPreparedRow

/-! Actual vertex-row execution: cache the current owner and depth registers,
read the incidence head, and traverse its stored links. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

noncomputable def scanVertex (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0) :
    Comp (RetainedTraversalState G layout) :=by
  let prepared:=state.prepareRow current seen
  let head:=readRetainedScalar buckets.heads buckets.heads_owned (Fin.cast node_eq.symm current)
  have head_eq : head.val=buckets.head (Fin.cast node_eq.symm current) :=readRetainedScalar_val _ _ _
  have bounded : head.val≤handles :=by rw [head_eq];exact buckets.head_le _
  let run:=Comp.invoke fun _=>prepared.val.frame.walkRow input buckets count_eq eligible head.val bounded
  exact ⟨run.val.state,prepared.trace++head.trace++run.trace⟩

 theorem scanVertex_head (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0) :
    (scanVertex input buckets count_eq node_eq eligible state current seen).val.headWord=state.headWord :=by
  unfold scanVertex
  simp only [Comp.invoke_val]
  exact RetainedTraversalRowFrame.walkRow_head _ _ _ _ _ _ _

 theorem scanVertex_written (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0) :
    state.queue.written ≤ (scanVertex input buckets count_eq node_eq eligible state current seen).val.queue.written :=by
  unfold scanVertex
  simp only [Comp.invoke_val]
  simpa only [prepareRow_state] using
    (RetainedTraversalRowFrame.walkRow_written input buckets count_eq eligible _ _
      (state.prepareRow current seen).val.frame)

 theorem scanVertex_cost (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (current : Fin G.n)
    (seen : state.owner.cells[current.val]'(by rw [state.owner.size_eq];exact current.isLt) ≠ 0)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost ≤ B) :
    (scanVertex input buckets count_eq node_eq eligible state current seen).cost ≤
      (B+46)*(buckets.chain (Fin.cast node_eq.symm current)).length+17 :=by
  let prepared:=state.prepareRow current seen
  let head:=readRetainedScalar buckets.heads buckets.heads_owned (Fin.cast node_eq.symm current)
  have head_eq : head.val=buckets.head (Fin.cast node_eq.symm current) :=readRetainedScalar_val _ _ _
  have bounded : head.val≤handles :=by rw [head_eq];exact buckets.head_le _
  have hb:=RetainedTraversalRowFrame.walkRow_cost input buckets count_eq eligible head.val bounded
    prepared.val.frame B bound
  have chain_eq : buckets.chainFrom head.val=buckets.chain (Fin.cast node_eq.symm current) :=by
    rw [head_eq];rfl
  rw [chain_eq] at hb
  unfold scanVertex
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,prepareRow_cost,readRetainedScalar_cost,Comp.invoke_cost]
  dsimp only [head,prepared] at hb
  omega
end SSSP.Primitives.RetainedTraversalState
