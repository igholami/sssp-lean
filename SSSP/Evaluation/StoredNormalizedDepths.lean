import SSSP.Evaluation.Normalization
import SSSP.Primitives.ParentDepthConstruction
import SSSP.Model.CertifiedBind

/-! Retain computed depths for both forests returned by normalization. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

noncomputable def cacheStoredForestDepths {n : ℕ} (F : RootedForest n) :
    Comp {prepared : RootedForest n // prepared = F} := by
  classical
  if hn : n = 0 then exact Comp.pure ⟨F, rfl⟩ else
  let hrank : ∀ v p, F.parent v = some p → F.depth p < F.depth v :=
    fun v p hp => by have := F.depth_parent v p hp; omega
  exact (buildParentDepths F.parent F.depth hrank).bindCertified fun depths hdepths =>
    have hd : depths = F.depth := by
      rw [hdepths]
      apply buildParentDepths_correct
      intro v
      cases hp : F.parent v with
      | none => exact F.depth_root v hp
      | some p => exact F.depth_parent v p hp
    let prepared : RootedForest n := {
      parent := F.parent
      depth := depths
      depth_root := by rw [hd]; exact F.depth_root
      depth_parent := by rw [hd]; exact F.depth_parent }
    have heq : prepared = F := by
      dsimp only [prepared]
      cases hd
      rfl
    Comp.pure ⟨prepared, heq⟩

theorem cacheStoredForestDepths_cost {n : ℕ} (F : RootedForest n) :
    (cacheStoredForestDepths F).cost ≤ 28 * n := by
  classical
  unfold cacheStoredForestDepths
  split_ifs with hn
  · simp
  · dsimp only [Comp.bindCertified, Comp.pure]
    simp only [Comp.cost, List.length_append, List.length_nil, Nat.add_zero]
    have hd := buildParentDepths_cost F.parent F.depth
      (fun v p hp => by have := F.depth_parent v p hp; omega)
    change (buildParentDepths F.parent F.depth _).cost ≤ 28 * n
    omega

noncomputable def cacheNormalizedHierarchyDepths {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) : Comp {prepared : NormalizedHierarchy D // prepared = NH} :=
  (cacheStoredForestDepths NH.forest).bindCertified fun tree _ =>
  (cacheStoredForestDepths NH.F).bindCertified fun physical _ =>
    let prepared : NormalizedHierarchy D := {
      NH with
      forest := tree.val
      leaf_is_leaf := by simpa only [tree.property] using NH.leaf_is_leaf
      internal_deg_ge_two := by simpa only [tree.property] using NH.internal_deg_ge_two
      parent_nu_ge_two_mul := by simpa only [tree.property] using NH.parent_nu_ge_two_mul
      dyadic_or_small_mass := by simpa only [tree.property] using NH.dyadic_or_small_mass
      F := physical.val
      fWeight_root := by simpa only [physical.property] using NH.fWeight_root
      fWeight_certified := by simpa only [physical.property] using NH.fWeight_certified
      fSubtree_spec := by simpa only [tree.property, physical.property] using NH.fSubtree_spec
      phys_diam_le := by simpa only [tree.property] using NH.phys_diam_le
      rootOrder_mem := by simpa only [tree.property] using NH.rootOrder_mem
      rootOrder_topo := by simpa only [tree.property] using NH.rootOrder_topo
      light_acyclic := by simpa only [tree.property] using NH.light_acyclic }
    have heq : prepared = NH := by
      rcases tree with ⟨tree, ht⟩
      rcases physical with ⟨physical, hp⟩
      dsimp only [prepared]
      cases ht
      cases hp
      rfl
    Comp.pure ⟨prepared, heq⟩

theorem cacheNormalizedHierarchyDepths_cost {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) :
    (cacheNormalizedHierarchyDepths NH).cost ≤ 84 * D.N := by
  unfold cacheNormalizedHierarchyDepths
  dsimp only [Comp.bindCertified, Comp.pure]
  simp only [Comp.cost, List.length_append, List.length_nil, Nat.add_zero]
  have ht := cacheStoredForestDepths_cost NH.forest
  have hp := cacheStoredForestDepths_cost NH.F
  change (cacheStoredForestDepths NH.forest).cost + (cacheStoredForestDepths NH.F).cost ≤ _
  have hk := NH.K_le
  omega

end SSSP.Evaluation
