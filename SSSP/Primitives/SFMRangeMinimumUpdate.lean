import Mathlib.Order.MinMax
import Mathlib.Tactic

/-! The paper's decrease argument for an attained interval minimum. This is
analysis of a point update, and never a runtime minimum or table constructor. -/
set_option autoImplicit false
namespace SSSP.Primitives

theorem sfm_attained_minimum_update {ι α : Type} [DecidableEq ι] [LinearOrder α]
    (member : ι→ Prop) [DecidablePred member] (keys : ι→α) (old candidate : α) (i : ι)
    (attained : ∃ j,member j ∧ old=keys j)
    (minimum : ∀ j,member j→ old≤ keys j) :
    let nextKeys:=Function.update keys i (min (keys i) candidate)
    let nextMinimum:=if member i then min old candidate else old
    (∃ j,member j ∧ nextMinimum=nextKeys j) ∧
    (∀ j,member j→ nextMinimum≤ nextKeys j) := by
  classical
  dsimp only
  obtain ⟨w,insideW,oldAtW⟩:=attained
  by_cases inside : member i
  · rw [if_pos inside]
    refine ⟨?_,?_⟩
    · by_cases oldSmaller : old≤ candidate
      · refine ⟨w,insideW,?_⟩
        rw [min_eq_left oldSmaller]
        by_cases same : w=i
        · subst w
          rw [Function.update_self,←oldAtW,min_eq_left oldSmaller]
        · rw [Function.update_of_ne same]
          exact oldAtW
      · have candidateSmaller : candidate≤ old:=le_of_lt (lt_of_not_ge oldSmaller)
        refine ⟨i,inside,?_⟩
        rw [Function.update_self,min_eq_right candidateSmaller,
          min_eq_right (candidateSmaller.trans (minimum i inside))]
    · intro j insideJ
      by_cases same : j=i
      · subst j
        rw [Function.update_self]
        exact le_min ((min_le_left _ _).trans (minimum i insideJ)) (min_le_right _ _)
      · rw [Function.update_of_ne same]
        exact (min_le_left _ _).trans (minimum j insideJ)
  · rw [if_neg inside]
    refine ⟨⟨w,insideW,?_⟩,?_⟩
    · have different : w≠i:=by intro same;subst w;exact inside insideW
      rw [Function.update_of_ne different]
      exact oldAtW
    · intro j insideJ
      have different : j≠i:=by intro same;subst j;exact inside insideJ
      rw [Function.update_of_ne different]
      exact minimum j insideJ

end SSSP.Primitives
