import SSSP.Routing.RetainedDijkstraVertexAnalysis
import SSSP.Routing.RetainedDijkstraExtractionInvariant

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem runRetainedDijkstraSteps_queueInvariant {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (remaining : ℕ)
    (state : RetainedDijkstraState capacity G.n currentLive) (invariant : state.QueueInvariant) :
    (runRetainedDijkstraSteps incidences remaining state).val.QueueInvariant :=by
  induction remaining generalizing state with
  | zero =>
    rw [runRetainedDijkstraSteps]
    simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val] using invariant
  | succ remaining ih =>
    rw [runRetainedDijkstraSteps]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
      decide_false,Bool.false_eq_true,↓reduceDIte]
    by_cases empty : state.heap.sizeWord=0
    · simpa only [empty,decide_true,↓reduceDIte,Comp.pure_val] using invariant
    · have extracted:=(state.extractReady_queueInvariant invariant empty)
      have scanned:=(scanDijkstraVertex_analysis incidences (state.extractReady empty).val.2.1
        (state.extractReady empty).val.1.weight (state.extractReady empty).val.2.2 extracted).1
      simp only [empty,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val,Comp.wordSub_val,
        Nat.add_sub_cancel]
      exact ih _ scanned

end SSSP.Routing
