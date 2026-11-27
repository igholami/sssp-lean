import SSSP.Primitives.RetainedSingleSourceTraversal
import SSSP.Primitives.RetainedTraversalRootSweep

/-! Whole-graph component traversal. The actual incidence columns and four
current result columns are allocated once. Every component appends to the same
queue and uses the same cursor and arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedComponentTraversal {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior) where
  incidences : RetainedIncidences input
  layout : RetainedTraversalLayout capacity G.n (incidences.next.span::incidences.heads.span::prior)
  graph : ReadonlyGraphInput capacity G layout.live
  state : RetainedTraversalState G layout

noncomputable def buildRetainedComponentTraversal {capacity : ℕ} {G : Multigraph}
    {prior : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G prior)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (space : input.arena.cursor+21+6*G.n+2*G.m≤capacity) :
    Comp (RetainedComponentTraversal input) :=by
  let incidenceRun:=Comp.invoke fun _=>buildRetainedIncidences input (by omega)
  let incidences:=incidenceRun.val
  have storageSpace : incidences.borrowInput.arena.cursor+15+5*incidences.borrowInput.nWord≤capacity :=by
    change incidences.after.cursor+15+5*incidences.nodeCountWord≤capacity
    rw [incidences.cursor_eq,incidences.nodeCount_eq,incidences.handleCount_eq]
    omega
  let initialized:=Comp.invoke fun _=>initializeRetainedTraversal incidences.borrowInput storageSpace
  let buckets:=initialized.val.layout.borrowBuckets incidences.buckets
  let zero:=Comp.wordAdd 0 0
  have zeroBound : zero.val ≤ G.n :=Nat.zero_le _
  let run:=Comp.invoke fun _=>initialized.val.state.sweepRoots initialized.val.graph buckets incidences.handleCount_eq
    incidences.nodeCount_eq eligible zero.val zeroBound
  exact ⟨⟨incidences,initialized.val.layout,initialized.val.graph,run.val⟩,
    incidenceRun.trace++initialized.trace++zero.trace++run.trace⟩
end SSSP.Primitives
