import SSSP.Routing.RetainedDijkstraLabels
import SSSP.Routing.RetainedDijkstraExtract

/-! Erased denotational laws for the actual label stores and extraction. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

 theorem label_installFirst {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) (query : Fin n) :
    label (state.installFirst vertex edge candidate).val query=
      if vertex=query then (candidate : WithTop ℝ) else label state query :=by
  unfold label
  rw [state.installFirst_reachedRead,state.installFirst_distanceRead]
  by_cases same : vertex=query <;>simp [same]

 theorem label_installBetter {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) (query : Fin n)
    (reached : (readRetainedScalar state.reached state.reachedOwned vertex).val=true) :
    label (state.installBetter vertex edge candidate).val query=
      if vertex=query then (candidate : WithTop ℝ) else label state query :=by
  unfold label
  have stayed : (readRetainedScalar (state.installBetter vertex edge candidate).val.reached
      (state.installBetter vertex edge candidate).val.reachedOwned query).val=
      (readRetainedScalar state.reached state.reachedOwned query).val :=rfl
  rw [stayed,state.installBetter_distanceRead]
  by_cases same : vertex=query
  · subst query
    simp [reached]
  · simp [same]

 theorem label_extractReady (state : RetainedDijkstraState capacity n live)
    (nonempty : state.heap.sizeWord≠0) (query : Fin n) :
    label (state.extractReady nonempty).val.2.2 query=label state query :=rfl

end SSSP.Routing.DijkstraAnalysis
