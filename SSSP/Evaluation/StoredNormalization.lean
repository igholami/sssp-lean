import SSSP.Evaluation.StoredNormalizationInput
import SSSP.Evaluation.Normalization
import SSSP.Model.While

/-! Normalization consumes materialized depths and doubled link thresholds. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

noncomputable def normalizeHierarchyStoredTwo {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (hc0 : H.c0 = 2) :
    Comp (NormalizedHierarchy D) :=
  Comp.bind (buildStoredNormalizationInput H hc0) fun prepared =>
    normalizeHierarchy prepared.val (prepared.property.symm ▸ hex)

theorem normalizeHierarchyStoredTwo_val {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (hc0 : H.c0 = 2) :
    (normalizeHierarchyStoredTwo H hex hc0).val = (normalizeHierarchy H hex).val := by
  unfold normalizeHierarchyStoredTwo
  rw [Comp.bind_val']
  generalize hp : (buildStoredNormalizationInput H hc0).val = prepared
  have heq := prepared.property
  rcases prepared with ⟨prepared, heq⟩
  subst prepared
  rfl

theorem normalizeHierarchyStoredTwo_cost_eq {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (hc0 : H.c0 = 2) :
    (normalizeHierarchyStoredTwo H hex hc0).cost =
      (buildStoredNormalizationInput H hc0).cost + (normalizeHierarchy H hex).cost := by
  unfold normalizeHierarchyStoredTwo
  rw [Comp.bind_cost']
  congr 1
  generalize hp : (buildStoredNormalizationInput H hc0).val = prepared
  rcases prepared with ⟨prepared, heq⟩
  subst prepared
  rfl

theorem normalizeHierarchyStoredTwo_cost_le {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (hc0 : H.c0 = 2) :
    ((normalizeHierarchyStoredTwo H hex hc0).cost : ℝ) ≤
      4000 * (treeQueryOverhead : ℝ) *
        (H.c0 * (D.N : ℝ) + (D.M : ℝ) + (H.links.length : ℝ)) := by
  rw [normalizeHierarchyStoredTwo_cost_eq, Nat.cast_add]
  have hp : ((buildStoredNormalizationInput H hc0).cost : ℝ) ≤ 32 * (H.K : ℝ) := by
    exact_mod_cast buildStoredNormalizationInput_cost H hc0
  have hn := normalizeHierarchy_cost_le_sharp H hex
  have hk : (H.K : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast H.K_le_two_mul_N
  have hq : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
  have hn0 : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (D.M : ℝ) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ (H.links.length : ℝ) := Nat.cast_nonneg _
  rw [hc0] at hn ⊢
  nlinarith only [hp, hn, hk, mul_le_mul_of_nonneg_right hq hn0,
    mul_nonneg (le_trans zero_le_one hq) hm0,
    mul_nonneg (le_trans zero_le_one hq) hl0]

theorem normalizeHierarchyStoredTwo_refines {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (hc0 : H.c0 = 2) :
    Comp.Refines 4 (normalizeHierarchyStoredTwo H hex hc0) (normalizeHierarchy H hex) := by
  refine ⟨normalizeHierarchyStoredTwo_val H hex hc0, ?_⟩
  rw [normalizeHierarchyStoredTwo_cost_eq]
  have hp := buildStoredNormalizationInput_cost H hc0
  have hn := normalizeHierarchy_cost_ge phys D H hex
  omega

end SSSP.Evaluation
