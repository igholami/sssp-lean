import SSSP.Routing.RetainedDijkstraDriver
import SSSP.Routing.RetainedDijkstraInitializationCost

/-! One instrumented retained single-source execution, from supplied graph
columns through incidence construction, label initialization and heap-driven
relaxation. The result keeps current columns and immutable allocation receipts;
it does not retain the initial mutable label snapshot. Correctness and the
whole-run amortized theorem are proved separately. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedDijkstraResult {capacity : ℕ} {G : Multigraph} {live : List (ScalarSpan capacity)}
    (input : ReadonlyGraphInput capacity G live) where
  incidences : RetainedIncidences input
  reachedSpan : ScalarSpan capacity
  settledSpan : ScalarSpan capacity
  distanceSpan : ScalarSpan capacity
  predecessorSpan : ScalarSpan capacity
  after : ScalarArena capacity
  countWord : ℕ
  count_eq : countWord=G.n
  current : RetainedDijkstraState capacity G.n
    (predecessorSpan::distanceSpan::settledSpan::reachedSpan::incidences.next.span::incidences.heads.span::live)
  bounded : ∀span∈predecessorSpan::distanceSpan::settledSpan::reachedSpan::incidences.next.span::incidences.heads.span::live,
    span.limit≤after.cursor
  cursor_eq : after.cursor=input.arena.cursor+18+5*G.n+2*G.m

noncomputable def buildRetainedDijkstra {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live) (source : Fin G.n)
    (space : input.arena.cursor+18+5*G.n+2*G.m≤capacity) : Comp (RetainedDijkstraResult input) :=by
  let incidences:=Comp.invoke fun _=>buildRetainedIncidences input (by omega)
  let initial:=Comp.invoke fun _=>buildRetainedDijkstraState incidences.val.nodeCountWord incidences.val.nodeCount_eq source
    incidences.val.after (incidences.val.next.span::incidences.val.heads.span::live)
    incidences.val.bounded incidences.val.next_owned.2 (by
      have cursor:=incidences.val.cursor_eq
      have nodes:=incidences.val.nodeCount_eq
      have handles:=incidences.val.handleCount_eq
      omega)
  let finished:=Comp.invoke fun _=>runRetainedDijkstraSteps incidences.val initial.val.countWord initial.val.current
  exact ⟨{
    incidences:=incidences.val
    reachedSpan:=initial.val.reachedSpan
    settledSpan:=initial.val.settledSpan
    distanceSpan:=initial.val.distanceSpan
    predecessorSpan:=initial.val.predecessorSpan
    after:=initial.val.after
    countWord:=initial.val.countWord
    count_eq:=initial.val.count_eq
    current:=finished.val
    bounded:=initial.val.bounded
    cursor_eq:=by
      have initializedCursor:=initial.val.cursor_eq
      have incidence:=incidences.val.cursor_eq
      have nodes:=incidences.val.nodeCount_eq
      have handles:=incidences.val.handleCount_eq
      omega },incidences.trace++initial.trace++finished.trace⟩

namespace RetainedDijkstraResult
variable {capacity : ℕ} {G : Multigraph} {live : List (ScalarSpan capacity)}
    {input : ReadonlyGraphInput capacity G live}

/-- Readonly graph descriptors are moved to the current frame; later callers
allocate from the actual returned arena, not the old input cursor. -/
@[inline] def borrowInput (result : RetainedDijkstraResult input) :
    ReadonlyGraphInput capacity G
      (result.predecessorSpan::result.distanceSpan::result.settledSpan::result.reachedSpan::
        result.incidences.next.span::result.incidences.heads.span::live) := {
  arena:=result.after
  nWord:=result.countWord
  mWord:=input.mWord
  nWord_eq:=result.count_eq
  mWord_eq:=input.mWord_eq
  node_bound:=by rw [result.count_eq];rw [←input.nWord_eq];exact input.node_bound
  edge_bound:=input.edge_bound
  source:=input.source
  target:=input.target
  weight:=input.weight
  source_owned:=⟨by simp only [List.mem_cons];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr input.source_owned.1))))),
    result.current.reachedOwned.2⟩
  target_owned:=⟨by simp only [List.mem_cons];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr input.target_owned.1))))),
    result.current.reachedOwned.2⟩
  weight_owned:=⟨by simp only [List.mem_cons];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr input.weight_owned.1))))),
    result.current.reachedOwned.2⟩
  bounded:=result.bounded
  disjoint:=result.current.reachedOwned.2
  columns_disjoint:=input.columns_disjoint
  source_spec:=input.source_spec
  target_spec:=input.target_spec
  weight_spec:=input.weight_spec }

end RetainedDijkstraResult
end SSSP.Routing
