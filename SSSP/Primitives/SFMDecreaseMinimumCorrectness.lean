import SSSP.Primitives.SFMDecreaseObservation
import SSSP.Primitives.SFMNodeMinimumCorrectness

/-! Decrease preserves an active stored node minimum. The membership premise
is the partition's structural routing invariant: an active dyadic interval
contains a position exactly when that position points at this node. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem decrease_preserves_node_minimum {capacity slots k : ℕ}
    {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live)
    (i : Fin slots) (value : RegisterKeyEntry k) (node : Fin state.layout.nodes)
    (correct : NodeMinimumCorrect state node)
    (membership : (state.layout.lower.view node).val≤ i.val ∧
      i.val<(state.layout.upper.view node).val ↔ node=state.nodeOf.view i) :
    NodeMinimumCorrect (state.decrease i value).val node := by
  change (∃ j : Fin slots,(state.layout.lower.view node).val≤ j.val ∧
    j.val<(state.layout.upper.view node).val ∧
    ((state.decrease i value).val.nodeMinimum.entry node).denote=
      ((state.decrease i value).val.keys.entry j).denote) ∧
    ∀ j : Fin slots,(state.layout.lower.view node).val≤ j.val →
      j.val<(state.layout.upper.view node).val →
      ((state.decrease i value).val.nodeMinimum.entry node).denote≤
        ((state.decrease i value).val.keys.entry j).denote
  rw [decrease_node_minimum]
  rcases correct with ⟨⟨w,wl,wu,attained⟩,minimum⟩
  by_cases selected : node=state.nodeOf.view i
  · rw [if_pos selected]
    have inside:=membership.mpr selected
    refine ⟨?_,?_⟩
    · by_cases oldSmaller : (state.nodeMinimum.entry node).denote≤ value.denote
      · refine ⟨w,wl,wu,?_⟩
        rw [min_eq_left oldSmaller,decrease_key]
        by_cases same : w=i
        · subst w
          rw [if_pos rfl,←attained,min_eq_left oldSmaller]
        · rw [if_neg same,attained]
      · have candidateSmaller : value.denote≤(state.nodeMinimum.entry node).denote :=
          le_of_lt (lt_of_not_ge oldSmaller)
        refine ⟨i,inside.1,inside.2,?_⟩
        rw [decrease_key,if_pos rfl,min_eq_right candidateSmaller,
          min_eq_right (candidateSmaller.trans (minimum i inside.1 inside.2))]
    · intro j jl ju
      rw [decrease_key]
      have oldBound:=minimum j jl ju
      by_cases same : j=i
      · rw [if_pos same]
        apply le_min
        · exact (min_le_left _ _).trans (same ▸ oldBound)
        · exact min_le_right _ _
      · rw [if_neg same]
        exact (min_le_left _ _).trans oldBound
  · rw [if_neg selected]
    have outside : ¬((state.layout.lower.view node).val≤ i.val ∧
        i.val<(state.layout.upper.view node).val) := fun member=>selected (membership.mp member)
    refine ⟨⟨w,wl,wu,?_⟩,?_⟩
    · have different : w≠i := by intro same;subst w;exact outside ⟨wl,wu⟩
      rw [decrease_key,if_neg different]
      exact attained
    · intro j jl ju
      have different : j≠i := by intro same;subst j;exact outside ⟨jl,ju⟩
      rw [decrease_key,if_neg different]
      exact minimum j jl ju

end RegisterDyadicState
end SSSP.Primitives
