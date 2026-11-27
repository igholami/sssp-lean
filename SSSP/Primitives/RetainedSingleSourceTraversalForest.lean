import SSSP.Primitives.RetainedSingleSourceTraversal
import SSSP.Primitives.RetainedTraversalForestPreservation

/-! Forest correctness of the complete physical producer. Its incidence
coherence and initial forest are derived internally from the actual builders. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

 theorem buildRetainedSingleSourceTraversal_forest {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior)
    (source : Fin G.n) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (space : input.arena.cursor+21+6*G.n+2*G.m≤capacity) :
    (buildRetainedSingleSourceTraversal input source eligible space).val.state.ForestFacts :=by
  let incidenceRun:=Comp.invoke fun _=>buildRetainedIncidences input (by omega)
  let incidences:=incidenceRun.val
  have storageSpace : incidences.borrowInput.arena.cursor+15+5*incidences.borrowInput.nWord≤capacity :=by
    change incidences.after.cursor+15+5*incidences.nodeCountWord≤capacity
    rw [incidences.cursor_eq,incidences.nodeCount_eq,incidences.handleCount_eq]
    omega
  let initialized:=Comp.invoke fun _=>initializeRetainedTraversal incidences.borrowInput storageSpace
  let start:=Comp.invoke fun _=>initialized.val.state.startSingleSource source (initialized.val.owner_zero source)
  let buckets:=initialized.val.layout.borrowBuckets incidences.buckets
  have coherent : ∀vertex : Fin G.n,∀handle∈buckets.chain (Fin.cast incidences.nodeCount_eq.symm vertex),
      incidenceSourceSpec incidences.handleCount_eq handle=vertex :=by
    intro vertex handle belongs
    rw [RetainedTraversalLayout.borrowBuckets_chain] at belongs
    have chain:=buildRetainedIncidences_chain input (by omega) vertex
    change handle∈(buildRetainedIncidences input (by omega)).val.buckets.chain
      (Fin.cast (buildRetainedIncidences input (by omega)).val.nodeCount_eq.symm vertex) at belongs
    rw [chain] at belongs
    exact of_decide_eq_true (List.mem_filter.mp belongs).2
  have initialFacts:=initialized.val.forestFacts
  have startFacts : start.val.ForestFacts :=RetainedTraversalState.startSingleSource_forest
    initialized.val.state source (initialized.val.owner_zero source) initialFacts
  exact RetainedTraversalState.drain_forest initialized.val.graph buckets incidences.handleCount_eq
    incidences.nodeCount_eq eligible coherent start.val startFacts
end SSSP.Primitives
