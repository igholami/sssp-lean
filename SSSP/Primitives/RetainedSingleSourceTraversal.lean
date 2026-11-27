import SSSP.Primitives.RetainedTraversalInitialization
import SSSP.Primitives.RetainedTraversalBucketFrame
import SSSP.Primitives.RetainedTraversalStart
import SSSP.Primitives.RetainedTraversalDrain
import SSSP.Primitives.RetainedIncidenceAccess

/-! Complete stored single-source traversal, from the original readonly graph
through incidence construction, zero-filled columns, source insertion and FIFO
exhaustion. The result retains the actual parent/edge/depth/order columns. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedSingleSourceTraversal {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior) where
  incidences : RetainedIncidences input
  layout : RetainedTraversalLayout capacity G.n (incidences.next.span::incidences.heads.span::prior)
  graph : ReadonlyGraphInput capacity G layout.live
  state : RetainedTraversalState G layout
  exhausted : state.headWord=state.queue.written

noncomputable def buildRetainedSingleSourceTraversal {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior)
    (source : Fin G.n) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (space : input.arena.cursor+21+6*G.n+2*G.m≤capacity) :
    Comp (RetainedSingleSourceTraversal input) :=by
  let incidenceRun:=Comp.invoke fun _=>buildRetainedIncidences input (by omega)
  let incidences:=incidenceRun.val
  have storageSpace : incidences.borrowInput.arena.cursor+15+5*incidences.borrowInput.nWord≤capacity :=by
    change incidences.after.cursor+15+5*incidences.nodeCountWord≤capacity
    rw [incidences.cursor_eq,incidences.nodeCount_eq,incidences.handleCount_eq]
    omega
  let initialized:=Comp.invoke fun _=>initializeRetainedTraversal incidences.borrowInput storageSpace
  let start:=Comp.invoke fun _=>initialized.val.state.startSingleSource source (initialized.val.owner_zero source)
  let buckets:=initialized.val.layout.borrowBuckets incidences.buckets
  let run:=Comp.invoke fun _=>start.val.drain initialized.val.graph buckets incidences.handleCount_eq incidences.nodeCount_eq eligible
  exact ⟨⟨incidences,initialized.val.layout,initialized.val.graph,run.val,
    RetainedTraversalState.drain_exhausted _ _ _ _ _ _⟩,
    incidenceRun.trace++initialized.trace++start.trace++run.trace⟩
end SSSP.Primitives
