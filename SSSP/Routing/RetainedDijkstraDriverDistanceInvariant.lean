import SSSP.Routing.RetainedDijkstraVertexDistanceInvariant
import SSSP.Routing.RetainedDijkstraDriverStep

/-! Full shortest-path loop invariant for every executed outer iteration. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

 theorem runRetainedDijkstraSteps_distanceInvariant {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (correct : IncidenceCorrect incidences)
    (source : Fin G.n) (remaining : ℕ)
    (state : RetainedDijkstraState capacity G.n currentLive) (invariant : DistanceInvariant G source state) :
    DistanceInvariant G source (runRetainedDijkstraSteps incidences remaining state).val :=by
  induction remaining generalizing state with
  | zero =>
    rw [runRetainedDijkstraSteps]
    simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val] using invariant
  | succ remaining ih =>
    by_cases empty : state.heap.sizeWord=0
    · rw [runRetainedDijkstraSteps]
      simpa only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
        decide_false,Bool.false_eq_true,↓reduceDIte,empty,decide_true,Comp.pure_val] using invariant
    · rw [runRetainedDijkstraSteps_step_val incidences remaining state empty]
      exact ih _ (scanExtractedVertex_distanceInvariant incidences correct source state invariant empty)

end SSSP.Routing.DijkstraAnalysis
