import SSSP.Routing.RetainedDijkstraLabelUpdates
import SSSP.Routing.RetainedDijkstraRelaxationInvariant

/-! Ordinary label-view analysis of the executed scalar relaxation. No
mathematical minimum or label function in this file is executed by the loop. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

 theorem label_relaxEdge (state : RetainedDijkstraState capacity n live)
    {m : ℕ} (vertex : Fin n) (edge : Fin m) (distance weight : ℝ) (query : Fin n) :
    label (state.relaxEdge vertex edge distance weight).val query=
      if vertex=query ∧ settled state vertex=false then
        min (label state query) ((distance+weight : ℝ) : WithTop ℝ)
      else label state query :=by
  rw [RetainedDijkstraState.relaxEdge_val]
  cases processed : (readRetainedScalar state.settled state.settledOwned vertex).val
  · simp only [Bool.false_eq_true,↓reduceIte]
    cases reached : (readRetainedScalar state.reached state.reachedOwned vertex).val
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [label_installFirst]
      by_cases same : vertex=query
      · subst query
        simp [settled,processed,label_of_unreached state vertex reached]
      · simp [same]
    · simp only [↓reduceIte]
      by_cases improves : distance+weight<(readRetainedScalar state.distance state.distanceOwned vertex).val
      · have compare : (Comp.realLt (distance+weight)
            (readRetainedScalar state.distance state.distanceOwned vertex).val).val=true :=by
          exact decide_eq_true improves
        rw [compare]
        simp only [↓reduceIte]
        rw [label_installBetter state vertex edge _ query reached]
        by_cases same : vertex=query
        · subst query
          have bound : ((distance+weight : ℝ) : WithTop ℝ)≤label state vertex :=by
            rw [label_of_reached state vertex reached]
            exact WithTop.coe_le_coe.mpr (le_of_lt improves)
          simp [settled,processed,min_eq_right bound]
          simpa only [WithTop.coe_add] using bound
        · simp [same]
      · have compare : (Comp.realLt (distance+weight)
            (readRetainedScalar state.distance state.distanceOwned vertex).val).val=false :=by
          exact decide_eq_false improves
        rw [compare]
        simp only [Bool.false_eq_true,↓reduceIte]
        by_cases same : vertex=query
        · subst query
          have bound : label state vertex≤((distance+weight : ℝ) : WithTop ℝ) :=by
            rw [label_of_reached state vertex reached]
            exact WithTop.coe_le_coe.mpr (le_of_not_gt improves)
          simp [settled,processed,min_eq_left bound]
          simpa only [WithTop.coe_add] using bound
        · simp [same]
  · simp [settled,processed]

 theorem label_relaxEdge_le (state : RetainedDijkstraState capacity n live)
    {m : ℕ} (vertex : Fin n) (edge : Fin m) (distance weight : ℝ) (query : Fin n) :
    label (state.relaxEdge vertex edge distance weight).val query≤label state query :=by
  rw [label_relaxEdge]
  split_ifs
  · exact min_le_left _ _
  · exact le_refl _

 theorem label_relaxEdge_at (state : RetainedDijkstraState capacity n live)
    {m : ℕ} (vertex : Fin n) (edge : Fin m) (distance weight : ℝ)
    (unsettled : settled state vertex=false) :
    label (state.relaxEdge vertex edge distance weight).val vertex≤
      ((distance+weight : ℝ) : WithTop ℝ) :=by
  rw [label_relaxEdge]
  simp only [unsettled,and_self,↓reduceIte]
  exact min_le_right _ _

 theorem label_relaxEdge_other (state : RetainedDijkstraState capacity n live)
    {m : ℕ} (vertex : Fin n) (edge : Fin m) (distance weight : ℝ) (query : Fin n)
    (other : vertex≠query) :
    label (state.relaxEdge vertex edge distance weight).val query=label state query :=by
  rw [label_relaxEdge]
  simp only [other,false_and,↓reduceIte]

 theorem label_relaxEdge_processed (state : RetainedDijkstraState capacity n live)
    {m : ℕ} (vertex : Fin n) (edge : Fin m) (distance weight : ℝ) (query : Fin n)
    (processed : settled state query=true) :
    label (state.relaxEdge vertex edge distance weight).val query=label state query :=by
  by_cases same : vertex=query
  · subst query
    rw [label_relaxEdge]
    simp only [processed,Bool.true_eq_false,and_false,↓reduceIte]
  · exact label_relaxEdge_other state vertex edge distance weight query same

 theorem label_relaxEdge_lower (state : RetainedDijkstraState capacity n live)
    {m : ℕ} (vertex : Fin n) (edge : Fin m) (distance weight : ℝ)
    (lower : Fin n→WithTop ℝ) (oldLower : ∀query,lower query≤label state query)
    (candidateLower : lower vertex≤((distance+weight : ℝ) : WithTop ℝ)) :
    ∀query,lower query≤label (state.relaxEdge vertex edge distance weight).val query :=by
  intro query
  rw [label_relaxEdge]
  split_ifs with changed
  · rcases changed with ⟨same,_⟩
    subst query
    exact le_min (oldLower vertex) candidateLower
  · exact oldLower query

end SSSP.Routing.DijkstraAnalysis
