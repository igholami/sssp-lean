import SSSP.Primitives.RetainedTraversalComponents
import SSSP.Primitives.RetainedIncidenceWork

/-! Complete component traversal has one linear initialization and one linear
scan, even with isolated vertices. No per-component graph budget is injected. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

 theorem buildRetainedComponentTraversal_cost {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (space : input.arena.cursor+21+6*G.n+2*G.m≤capacity)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost≤B) :
    (buildRetainedComponentTraversal input eligible space).cost≤
      103*G.n+(2*B+158)*G.m+122 :=by
  let incidenceRun:=Comp.invoke fun _=>buildRetainedIncidences input (by omega)
  let incidences:=incidenceRun.val
  have storageSpace : incidences.borrowInput.arena.cursor+15+5*incidences.borrowInput.nWord≤capacity :=by
    change incidences.after.cursor+15+5*incidences.nodeCountWord≤capacity
    rw [incidences.cursor_eq,incidences.nodeCount_eq,incidences.handleCount_eq]
    omega
  let initialized:=Comp.invoke fun _=>initializeRetainedTraversal incidences.borrowInput storageSpace
  let buckets:=initialized.val.layout.borrowBuckets incidences.buckets
  have hd:=RetainedTraversalState.sweepRoots_cost_amortized initialized.val.graph buckets
    incidences.handleCount_eq incidences.nodeCount_eq eligible 0 (Nat.zero_le _) initialized.val.state B bound
  have work:=buildRetainedIncidences_total_work input (by omega)
  have sum_eq : (∑vertex : Fin G.n,(buckets.chain (Fin.cast incidences.nodeCount_eq.symm vertex)).length)=2*G.m :=by
    simp only [buckets,RetainedTraversalLayout.borrowBuckets_chain]
    have reindex :=Fintype.sum_equiv (finCongr incidences.nodeCount_eq.symm)
      (fun vertex : Fin G.n=>(incidences.buckets.chain (Fin.cast incidences.nodeCount_eq.symm vertex)).length)
      (fun vertex=>(incidences.buckets.chain vertex).length) (fun _=>rfl)
    rw [reindex]
    exact work
  have potential:=traversalRemainingWork_le
    (fun vertex : Fin G.n=>(buckets.chain (Fin.cast incidences.nodeCount_eq.symm vertex)).length)
    (traversalQueueView initialized.val.state.queue) initialized.val.state.headWord
  have initBound : RetainedTraversalState.pendingWork buckets incidences.nodeCount_eq B initialized.val.state≤
      (B+46)*(2*G.m)+25*G.n :=by
    unfold RetainedTraversalState.pendingWork
    rw [sum_eq] at potential
    nlinarith [Nat.sub_le G.n initialized.val.state.headWord]
  have hi:=buildRetainedIncidences_cost input (by omega)
  have hz:=initializeRetainedTraversal_cost incidences.borrowInput storageSpace
  have nodes : incidences.borrowInput.nWord=G.n :=incidences.nodeCount_eq
  rw [nodes] at hz
  have drainBound : (RetainedTraversalState.sweepRoots initialized.val.graph buckets incidences.handleCount_eq
      incidences.nodeCount_eq eligible 0 (Nat.zero_le _) initialized.val.state).cost≤
      (B+46)*(2*G.m)+63*G.n+2 :=by omega
  unfold buildRetainedComponentTraversal
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.invoke_cost,Comp.invoke_val,Comp.wordAdd_cost,Comp.wordAdd_val]
  dsimp only [incidenceRun,incidences,initialized,buckets,Comp.invoke_val] at hz drainBound
  nlinarith
end SSSP.Primitives
