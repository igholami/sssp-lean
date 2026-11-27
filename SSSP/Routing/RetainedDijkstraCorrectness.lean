import SSSP.Routing.RetainedDijkstraDriverDistanceInvariant
import SSSP.Routing.RetainedDijkstraExhaustion
import SSSP.Routing.RetainedDijkstraCompletedLabels
import SSSP.Routing.RetainedDijkstraConstruction

/-! Correctness of the single actual instrumented execution on retained
input columns. The distance denotation is used only in erased theorems. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

 theorem runRetainedDijkstraSteps_distances {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (correct : IncidenceCorrect incidences)
    (source : Fin G.n) (remaining : ℕ)
    (state : RetainedDijkstraState capacity G.n currentLive) (invariant : DistanceInvariant G source state)
    (enough : dijkstraRemainingWork (fun _=>1) state≤remaining) :
    ∀vertex,label (runRetainedDijkstraSteps incidences remaining state).val vertex=G.dist source vertex :=
  exhausted_labels_exact source _ (runRetainedDijkstraSteps_distanceInvariant incidences correct source remaining state invariant)
    (runRetainedDijkstraSteps_exhausted incidences remaining state invariant.queue enough)

 theorem initialized_remaining_work {capacity n : ℕ}
    (sizeWord : ℕ) (size_eq : sizeWord=n) (source : Fin n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+12+4*sizeWord≤capacity) :
    dijkstraRemainingWork (fun _=>1)
      (buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).val.current=n :=by
  have labels:=buildRetainedDijkstraState_labels sizeWord size_eq source before live bounded disjoint space
  unfold dijkstraRemainingWork
  trans ∑_vertex : Fin n,(1:ℕ)
  · apply Finset.sum_congr rfl
    intro vertex _
    simp only [readRetainedScalar_val,(labels vertex).2.1,Bool.false_eq_true,↓reduceIte]
  · simp

 theorem buildRetainedDijkstra_distances {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live) (source : Fin G.n)
    (space : input.arena.cursor+18+5*G.n+2*G.m≤capacity) :
    ∀vertex,label (buildRetainedDijkstra input source space).val.current vertex=G.dist source vertex :=by
  let incidences:=buildRetainedIncidences input (by omega)
  let initial:=buildRetainedDijkstraState incidences.val.nodeCountWord incidences.val.nodeCount_eq source
    incidences.val.after (incidences.val.next.span::incidences.val.heads.span::live)
    incidences.val.bounded incidences.val.next_owned.2 (by
      have cursor:=incidences.val.cursor_eq
      have nodes:=incidences.val.nodeCount_eq
      have handles:=incidences.val.handleCount_eq
      omega)
  have correct : IncidenceCorrect incidences.val :=buildRetainedIncidences_correct input _
  have invariant : DistanceInvariant G source initial.val.current :=
    buildRetainedDijkstraState_distanceInvariant _ _ source _ _ _ _ _
  have budget : dijkstraRemainingWork (fun _=>1) initial.val.current≤ initial.val.countWord :=by
    have equal:=initialized_remaining_work incidences.val.nodeCountWord incidences.val.nodeCount_eq source
      incidences.val.after (incidences.val.next.span::incidences.val.heads.span::live)
      incidences.val.bounded incidences.val.next_owned.2 (by
        have cursor:=incidences.val.cursor_eq
        have nodes:=incidences.val.nodeCount_eq
        have handles:=incidences.val.handleCount_eq
        omega)
    change dijkstraRemainingWork (fun _=>1) initial.val.current=G.n at equal
    rw [equal,initial.val.count_eq]
  change ∀vertex,label (runRetainedDijkstraSteps incidences.val initial.val.countWord initial.val.current).val vertex=G.dist source vertex
  exact runRetainedDijkstraSteps_distances incidences.val correct source initial.val.countWord initial.val.current invariant budget

end SSSP.Routing.DijkstraAnalysis
