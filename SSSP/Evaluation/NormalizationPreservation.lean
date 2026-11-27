import SSSP.Evaluation.ChildOrder
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- The ordering pass enriches the hierarchy with child orders and leaf layout. -/
theorem orderChildren_hierarchy {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) :
    (orderChildren NH).val.toNormalizedHierarchy = NH := by
  unfold orderChildren
  split
  · rfl
  · simp only [Comp.bind_val',Comp.pure_val]
    rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
/-- The normalization pass retains the connection constant. -/
theorem normalizeHierarchy_c0 {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) :
    (normalizeHierarchy H hex).val.c0 = H.c0 := by
  unfold normalizeHierarchy
  split <;> rfl

/-- Child ordering retains the connection constant. -/
theorem orderChildren_c0 {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) : (orderChildren NH).val.c0 = NH.c0 := by
  have h := orderChildren_hierarchy NH
  exact congrArg NormalizedHierarchy.c0 h

namespace NormalizationEmbedding
variable {phys : Multigraph} {D : StateGraph phys}
  {H : OrderedHierarchy D} {NH : NormalizedHierarchy D}

theorem units_le (E : NormalizationEmbedding H NH) (c : ℝ)
    (hh : ∀ u, H.isInternal u = true → H.height u ≤ c) :
    ∀ u, NH.isInternal u = true → NH.nu u ≤ c := by
  intro u hu
  exact (E.nu_le_height u hu).trans (hh _ (by rwa [← E.internal_eq u]))

/-- A common original root survives contraction and still contains every leaf. -/
theorem single_root (E : NormalizationEmbedding H NH) (hex : H.IsExactAnc) (r : Fin H.K)
    (hr : H.parent r = none) (hall : ∀ u, H.rootOf u = r) :
    ∃ root : Fin NH.K, root ∈ NH.rootOrder ∧
      ∀ x, NH.forest.IsAncestor root (NH.leaf x) := by
  obtain ⟨root,heq,hroot⟩ := E.root_survives r hr
  refine ⟨root,(NH.rootOrder_mem root).mpr hroot,?_⟩
  intro x
  apply (E.ancestor_iff root (NH.leaf x)).mpr
  rw [heq,E.leaf_eq x,← hall (H.leaf x)]
  rw [H.rootOf_eq_forest hex]
  exact H.toForest.isAncestor_rootOf (H.leaf x)
end NormalizationEmbedding

/-- Capping followed by normalization preserves a single root and cutoff. -/
theorem normalizeHierarchy_single_root_and_units {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (r : Fin H.K)
    (hr : H.parent r = none) (hall : ∀ u, H.rootOf u = r)
    (c : ℝ) (hh : ∀ u, H.isInternal u = true → H.height u ≤ c) :
    let NH := (normalizeHierarchy H hex).val
    (∃ root : Fin NH.K, root ∈ NH.rootOrder ∧
      ∀ x, NH.forest.IsAncestor root (NH.leaf x)) ∧
    (∀ u, NH.isInternal u = true → NH.nu u ≤ c) := by
  have hK : H.K ≠ 0 := by have := r.isLt; omega
  obtain ⟨E⟩ := normalizeHierarchy_embedding H hex hK
  exact ⟨E.single_root hex r hr hall,E.units_le c hh⟩

end SSSP.Evaluation
