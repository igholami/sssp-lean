import SSSP.Primitives.RetainedMSTRelaxation

/-! Local amortized analysis of the actual retained boundary update. The
consistency premise is a correctness invariant, not an operation-count premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SSSP.Primitives
open SSSP.Model

theorem relaxRetainedMSTBoundary_cost {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (edge : Fin Q.H.m) (vertex : Fin Q.H.n)
    (state : RetainedMSTGrowthState Q.H) :
    (relaxRetainedMSTBoundary input edge vertex state).cost=
      (state.bestEdge.read vertex).cost+8+2+
      match (state.bestEdge.read vertex).val with
      | none=>(state.heap.insert (Q.edgeKey edge) vertex).cost+
          (state.bestEdge.write vertex (some edge)).cost
      | some old=>8+(countedEdgeKeyLe (Q.edgeKey old) (Q.edgeKey edge)).cost+1+
          if (countedEdgeKeyLe (Q.edgeKey old) (Q.edgeKey edge)).val then 0 else
            (state.heap.decreaseKey vertex (Q.edgeKey edge)).cost+
              (state.bestEdge.write vertex (some edge)).cost :=by
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  cases previous : (state.bestEdge.read vertex).val with
  | none=>
    simp only [relaxRetainedMSTBoundary,Comp.bind,Comp.bindCertified,previous,
      Comp.branchValue,Comp.emit,Comp.cost,List.length_append]
    simp [asCost,previous] <;>omega
  | some old=>
    by_cases keep : (countedEdgeKeyLe (Q.edgeKey old) (Q.edgeKey edge)).val=true
    all_goals
      simp only [relaxRetainedMSTBoundary,Comp.bind,Comp.bindCertified,previous,
        Comp.branchValue,Comp.emit,Comp.cost,List.length_append]
      simp [asCost,previous,keep,Nat.add_assoc] <;>omega

 theorem relaxRetainedMSTBoundary_amortized {capacity : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (edge : Fin Q.H.m) (vertex : Fin Q.H.n)
    (state : RetainedMSTGrowthState Q.H) (consistent : RetainedMSTBestConsistent input state) :
    (relaxRetainedMSTBoundary input edge vertex state).cost+
      fibonacciHeapOverhead*(8*(relaxRetainedMSTBoundary input edge vertex state).val.heap.potential)≤
      fibonacciHeapOverhead*(8*state.heap.potential)+
        2*initializableArrayOverhead+40*fibonacciHeapOverhead+24 :=by
  have readBound:=state.bestEdge.read_cost vertex
  have writeBound:=state.bestEdge.write_cost vertex (some edge)
  cases previous : (state.bestEdge.read vertex).val with
  | none=>
    have heapBound:=state.heap.insert_amortized (Q.edgeKey edge) vertex
    have output : (relaxRetainedMSTBoundary input edge vertex state).val=
        ⟨(state.heap.insert (Q.edgeKey edge) vertex).val,
          (state.bestEdge.write vertex (some edge)).val⟩ :=by
      rw [relaxRetainedMSTBoundary_val,previous]
    rw [output]
    simp only [relaxRetainedMSTBoundary_cost,previous]
    simp only [Nat.mul_add] at heapBound
    nlinarith [Nat.zero_le fibonacciHeapOverhead]
  | some old=>
    have compareBound:=countedEdgeKeyLe_cost (Q.edgeKey old) (Q.edgeKey edge)
    by_cases keep : (countedEdgeKeyLe (Q.edgeKey old) (Q.edgeKey edge)).val=true
    · have output : (relaxRetainedMSTBoundary input edge vertex state).val=state :=by
        simp [relaxRetainedMSTBoundary_val,previous,keep]
      rw [output]
      simp [relaxRetainedMSTBoundary_cost,previous,keep]
      nlinarith [Nat.zero_le fibonacciHeapOverhead]
    · have newLe : Q.edgeKey edge≤Q.edgeKey old :=by
        apply le_of_not_ge
        intro oldLe
        exact keep ((countedEdgeKeyLe_correct _ _).mpr oldLe)
      have lowers : ∀key,(key,vertex)∈state.heap.logicalView.entries→Q.edgeKey edge≤key :=by
        intro key member
        rw [consistent vertex old previous key member]
        exact newLe
      have heapBound:=state.heap.decreaseKey_amortized_logical vertex (Q.edgeKey edge) lowers
      have output : (relaxRetainedMSTBoundary input edge vertex state).val=
          ⟨(state.heap.decreaseKey vertex (Q.edgeKey edge)).val,
            (state.bestEdge.write vertex (some edge)).val⟩ :=by
        simp [relaxRetainedMSTBoundary_val,previous,keep]
      rw [output]
      simp [relaxRetainedMSTBoundary_cost,previous,keep]
      simp only [Nat.mul_add] at heapBound
      nlinarith [Nat.zero_le fibonacciHeapOverhead]
end SSSP.Primitives
