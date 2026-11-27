import SSSP.Routing.RetainedDijkstraQueueInvariant

/-! Erased mathematical denotations of the actual reached/real columns.
Runtime clients use counted scalar readers, never these proof observations. -/
set_option autoImplicit false
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

noncomputable def label {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity n live) (vertex : Fin n) : WithTop ℝ :=
  if (readRetainedScalar state.reached state.reachedOwned vertex).val then
    ((readRetainedScalar state.distance state.distanceOwned vertex).val : WithTop ℝ)
  else ⊤

 def settled {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity n live) (vertex : Fin n) : Bool :=
  (readRetainedScalar state.settled state.settledOwned vertex).val

 theorem label_of_reached {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity n live) (vertex : Fin n)
    (reached : (readRetainedScalar state.reached state.reachedOwned vertex).val=true) :
    label state vertex=((readRetainedScalar state.distance state.distanceOwned vertex).val : WithTop ℝ) :=by
  simp only [label,reached,↓reduceIte]

 theorem label_of_unreached {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity n live) (vertex : Fin n)
    (unreached : (readRetainedScalar state.reached state.reachedOwned vertex).val=false) :
    label state vertex=⊤ :=by
  simp only [label,unreached,Bool.false_eq_true,↓reduceIte]

end SSSP.Routing.DijkstraAnalysis
