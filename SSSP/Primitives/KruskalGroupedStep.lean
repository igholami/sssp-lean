import SSSP.Primitives.KruskalThresholdStep

/-! Pair-local forms of the reconstruction transition. Bounds for unrelated
components are unnecessary when independent streams share one merge pass. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

/-- The exact threshold transition of the actual reconstruction merge. The
old-component height bound is the sorted-edge invariant used by Kruskal. -/
theorem kruskalMergeStep_threshold_pair {n k : ℕ} {leaf : Fin n → Fin k}
    (s : KruskalMergeState n k) (h : KruskalComponentInv leaf s)
    (hp : MergeParentsIncreasing s) (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hb : KruskalAllocatedBelow s fresh.val)
    (F F' : RootedForest k) (hF : F.parent = s.parent)
    (hF' : F'.parent = (kruskalMergeStep s x y fresh weight).val.parent)
    (u v : Fin n)
    (hbound : rootOf s.components u = rootOf s.components v →
      forestBottleneckValue F s.height leaf u v ≤ (weight : WithTop ℝ))
    (threshold : ℝ) :
    forestBottleneckValue F' (kruskalMergeStep s x y fresh weight).val.height leaf u v ≤
        (threshold : WithTop ℝ) ↔
      if weight ≤ threshold then
        rootOf (kruskalMergeStep s x y fresh weight).val.components u =
          rootOf (kruskalMergeStep s x y fresh weight).val.components v
      else forestBottleneckValue F s.height leaf u v ≤ (threshold : WithTop ℝ) := by
  have hz : s.parent fresh = none := by
    cases hz : s.parent fresh with
    | none => rfl
    | some p => have h1 := hp fresh p hz; have h2 := hb.2 fresh p hz; omega
  have hn := kruskalMergeStep_componentInv s h x y fresh weight hb.1 hz
  have hconn : rootOf (kruskalMergeStep s x y fresh weight).val.components u =
      rootOf (kruskalMergeStep s x y fresh weight).val.components v ↔
      rootOf s.components u = rootOf s.components v ∨
      (rootOf s.components u = rootOf s.components x ∧ rootOf s.components v = rootOf s.components y) ∨
      (rootOf s.components u = rootOf s.components y ∧ rootOf s.components v = rootOf s.components x) := by
    rw [kruskalMergeStep_components]
    exact (findMergeRepresentatives_components s.components h.valid x y).2.2 u v
  by_cases hold : rootOf s.components u = rootOf s.components v
  · obtain ⟨w,hw⟩ := h.lca_some_of_eq F hF u v hold
    obtain ⟨hw',hv'⟩ := kruskalMergeStep_preserves_value s h hp x y fresh weight hb F F' hF hF' u v w hw
    have hequal : forestBottleneckValue F' (kruskalMergeStep s x y fresh weight).val.height leaf u v =
        forestBottleneckValue F s.height leaf u v := by
      simp only [forestBottleneckValue,hw,hw',hv']
    rw [hequal]
    by_cases ht : weight ≤ threshold
    · rw [if_pos ht]
      have hb' := (hbound hold).trans (show (weight : WithTop ℝ) ≤ threshold from by exact_mod_cast ht)
      exact iff_of_true hb' (hconn.mpr (Or.inl hold))
    · rw [if_neg ht]
  · have hw := h.lca_none_of_ne F hF u v hold
    by_cases hnew : rootOf (kruskalMergeStep s x y fresh weight).val.components u =
        rootOf (kruskalMergeStep s x y fresh weight).val.components v
    · have hcross := hconn.mp hnew
      have hvalue : F'.lca (leaf u) (leaf v) = some fresh ∧
          (kruskalMergeStep s x y fresh weight).val.height fresh = weight := by
        rcases hcross with hc | hc | hc
        · exact False.elim (hold hc)
        · have hxy : rootOf s.components x ≠ rootOf s.components y := by
            intro he
            exact hold (hc.1.trans (he.trans hc.2.symm))
          exact kruskalMergeStep_cross_value s h hp x y fresh weight hb F F' hF hF' u v hc.1 hc.2 hxy
        · have hxy : rootOf s.components x ≠ rootOf s.components y := by
            intro he
            exact hold (hc.1.trans (he.symm.trans hc.2.symm))
          obtain ⟨hlca,hh⟩ := kruskalMergeStep_cross_value s h hp x y fresh weight hb F F' hF hF' v u hc.2 hc.1 hxy
          exact ⟨(F'.lca_comm _ _).trans hlca,hh⟩
      simp only [forestBottleneckValue,hvalue.1,hvalue.2,hw]
      by_cases ht : weight ≤ threshold
      · rw [if_pos ht]
        exact iff_of_true (by exact_mod_cast ht) hnew
      · rw [if_neg ht]
        exact iff_of_false (by simpa only [WithTop.coe_le_coe] using ht) (by simp)
    · have hw' := hn.lca_none_of_ne F' hF' u v hnew
      simp only [forestBottleneckValue,hw,hw']
      by_cases ht : weight ≤ threshold
      · rw [if_pos ht]
        exact iff_of_false (by simp) hnew
      · rw [if_neg ht]


theorem kruskalMergeStep_pair_unchanged {n k : ℕ} {leaf : Fin n → Fin k}
    (s : KruskalMergeState n k) (h : KruskalComponentInv leaf s)
    (hp : MergeParentsIncreasing s) (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hb : KruskalAllocatedBelow s fresh.val)
    (F F' : RootedForest k) (hF : F.parent = s.parent)
    (hF' : F'.parent = (kruskalMergeStep s x y fresh weight).val.parent)
    (u v : Fin n)
    (hconn : rootOf (kruskalMergeStep s x y fresh weight).val.components u =
      rootOf (kruskalMergeStep s x y fresh weight).val.components v ↔
        rootOf s.components u = rootOf s.components v) :
    forestBottleneckValue F' (kruskalMergeStep s x y fresh weight).val.height leaf u v =
      forestBottleneckValue F s.height leaf u v := by
  by_cases hold : rootOf s.components u = rootOf s.components v
  · obtain ⟨w,hw⟩ := h.lca_some_of_eq F hF u v hold
    obtain ⟨hw',hv'⟩ := kruskalMergeStep_preserves_value s h hp x y fresh weight hb F F' hF hF' u v w hw
    simp only [forestBottleneckValue,hw,hw',hv']
  · have hz : s.parent fresh = none := by
      cases hz : s.parent fresh with
      | none => rfl
      | some p => have h1 := hp fresh p hz;have h2 := hb.2 fresh p hz;omega
    have hn := kruskalMergeStep_componentInv s h x y fresh weight hb.1 hz
    have hnew : rootOf (kruskalMergeStep s x y fresh weight).val.components u ≠
        rootOf (kruskalMergeStep s x y fresh weight).val.components v := fun he => hold (hconn.mp he)
    simp only [forestBottleneckValue,h.lca_none_of_ne F hF u v hold,hn.lca_none_of_ne F' hF' u v hnew]

end SSSP.Primitives
