import SSSP.Primitives.RetainedSingleSourceTraversal
import SSSP.Primitives.RetainedTraversalDrainCost
import SSSP.Primitives.RetainedIncidenceWork

/-! Complete source traversal is linear in the original incidence count and
vertex count. Every callback bound below is an analysis interface; concrete
edge predicates have their bounds proved from charged scalar operations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

 theorem buildRetainedSingleSourceTraversal_cost {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior)
    (source : Fin G.n) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (space : input.arena.cursor+21+6*G.n+2*G.m≤capacity)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost≤B) :
    (buildRetainedSingleSourceTraversal input source eligible space).cost≤
      65*G.n+(2*B+158)*G.m+145 :=by
  let incidenceRun:=Comp.invoke fun _=>buildRetainedIncidences input (by omega)
  let incidences:=incidenceRun.val
  have storageSpace : incidences.borrowInput.arena.cursor+15+5*incidences.borrowInput.nWord≤capacity :=by
    change incidences.after.cursor+15+5*incidences.nodeCountWord≤capacity
    rw [incidences.cursor_eq,incidences.nodeCount_eq,incidences.handleCount_eq]
    omega
  let initialized:=Comp.invoke fun _=>initializeRetainedTraversal incidences.borrowInput storageSpace
  let start:=Comp.invoke fun _=>initialized.val.state.startSingleSource source (initialized.val.owner_zero source)
  let buckets:=initialized.val.layout.borrowBuckets incidences.buckets
  have hd:=RetainedTraversalState.drain_cost_total initialized.val.graph buckets
    incidences.handleCount_eq incidences.nodeCount_eq eligible start.val B bound
  have work:=buildRetainedIncidences_total_work input (by omega)
  have sum_eq : (∑vertex : Fin G.n,(buckets.chain (Fin.cast incidences.nodeCount_eq.symm vertex)).length)=2*G.m :=by
    simp only [buckets,RetainedTraversalLayout.borrowBuckets_chain]
    have reindex :=Fintype.sum_equiv (finCongr incidences.nodeCount_eq.symm)
      (fun vertex : Fin G.n=>(incidences.buckets.chain (Fin.cast incidences.nodeCount_eq.symm vertex)).length)
      (fun vertex=>(incidences.buckets.chain vertex).length) (fun _=>rfl)
    rw [reindex]
    exact work
  rw [sum_eq] at hd
  have hi:=buildRetainedIncidences_cost input (by omega)
  have hz:=initializeRetainedTraversal_cost incidences.borrowInput storageSpace
  have hs:=RetainedTraversalState.startSingleSource_cost initialized.val.state source (initialized.val.owner_zero source)
  have nodes : incidences.borrowInput.nWord=G.n :=incidences.nodeCount_eq
  rw [nodes] at hz
  unfold buildRetainedSingleSourceTraversal
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.invoke_cost,Comp.invoke_val]
  dsimp only [incidenceRun,incidences,initialized,start,buckets,Comp.invoke_val] at hd hz hs
  nlinarith
end SSSP.Primitives
