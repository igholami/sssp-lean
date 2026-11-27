import SSSP.Primitives.KruskalMergeValues

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def forestBottleneckValue {n k : ℕ} (F : RootedForest k)
    (height : Fin k → ℝ) (leaf : Fin n → Fin k) (u v : Fin n) : WithTop ℝ :=
  match F.lca (leaf u) (leaf v) with
  | none => ⊤
  | some w => (height w : WithTop ℝ)

theorem KruskalComponentInv.lca_none_of_ne {n k : ℕ} {leaf : Fin n → Fin k}
    {s : KruskalMergeState n k} (h : KruskalComponentInv leaf s)
    (F : RootedForest k) (hF : F.parent = s.parent) (u v : Fin n)
    (hne : rootOf s.components u ≠ rootOf s.components v) :
    F.lca (leaf u) (leaf v) = none := by
  apply (F.lca_eq_none_iff _ _).mpr
  intro hc
  exact hne ((h.rooted_components F hF u v).mp hc)

theorem KruskalComponentInv.lca_some_of_eq {n k : ℕ} {leaf : Fin n → Fin k}
    {s : KruskalMergeState n k} (h : KruskalComponentInv leaf s)
    (F : RootedForest k) (hF : F.parent = s.parent) (u v : Fin n)
    (heq : rootOf s.components u = rootOf s.components v) :
    ∃ w, F.lca (leaf u) (leaf v) = some w := by
  apply Option.ne_none_iff_exists'.mp
  intro hn
  exact (F.lca_eq_none_iff _ _).mp hn ((h.rooted_components F hF u v).mpr heq)

/-- The exact threshold transition of the actual reconstruction merge. The
old-component height bound is the sorted-edge invariant used by Kruskal. -/
theorem kruskalMergeStep_threshold {n k : ℕ} {leaf : Fin n → Fin k}
    (s : KruskalMergeState n k) (h : KruskalComponentInv leaf s)
    (hp : MergeParentsIncreasing s) (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hb : KruskalAllocatedBelow s fresh.val)
    (F F' : RootedForest k) (hF : F.parent = s.parent)
    (hF' : F'.parent = (kruskalMergeStep s x y fresh weight).val.parent)
    (hbound : ∀ u v, rootOf s.components u = rootOf s.components v →
      forestBottleneckValue F s.height leaf u v ≤ (weight : WithTop ℝ))
    (u v : Fin n) (threshold : ℝ) :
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
      have hb' := (hbound u v hold).trans (show (weight : WithTop ℝ) ≤ threshold from by exact_mod_cast ht)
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

end SSSP.Primitives
