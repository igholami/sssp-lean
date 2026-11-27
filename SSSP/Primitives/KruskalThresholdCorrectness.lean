import SSSP.Primitives.KruskalMergePrefixes

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

/-- Exact weighted threshold connectivity of the actual reconstruction arrays.
Only structural freshness, sorted edges, and nonnegative physical weights are
required; no bottleneck-value specification is assumed. -/
theorem buildKruskalMerges_threshold {n k : ℕ} (leaf : Fin n → Fin k)
    (hinj : Function.Injective leaf) (events : List (KruskalMergeEvent n k)) :
    ∀ (horder : events.Pairwise fun a b => a.node.val < b.node.val)
      (hweight : events.Pairwise fun a b => a.weight ≤ b.weight)
      (hnonneg : ∀ e ∈ events, 0 ≤ e.weight)
      (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val)
      (F : RootedForest k) (hF : F.parent = (buildKruskalMerges leaf events).val.parent)
      (u v : Fin n) (threshold : ℝ), 0 ≤ threshold →
    (forestBottleneckValue F (buildKruskalMerges leaf events).val.height leaf u v ≤
        (threshold : WithTop ℝ) ↔
      ufEquiv (kruskalUnionOps (events.filter fun e => decide (e.weight ≤ threshold))) u v) := by
  induction events using List.reverseRecOn with
  | nil =>
    intro horder hweight hnonneg hf F hF u v threshold ht
    have hc := buildKruskalMerges_connected leaf [] u v
    have hu : rootOf (buildKruskalMerges leaf []).val.components u = u := ufInit_rootOf n u
    have hv : rootOf (buildKruskalMerges leaf []).val.components v = v := ufInit_rootOf n v
    rw [hu,hv] at hc
    rw [List.filter_nil]
    by_cases heq : u = v
    · subst v
      simp only [forestBottleneckValue,F.lca_self]
      change (0 : WithTop ℝ) ≤ (threshold : WithTop ℝ) ↔ _
      exact iff_of_true (by exact_mod_cast ht) (hc.mp rfl)
    · have hi := kruskalMergeInit_componentInv leaf hinj
      have hw : F.lca (leaf u) (leaf v) = none := by
        apply hi.lca_none_of_ne F hF u v
        change rootOf (ufInit n).val u ≠ rootOf (ufInit n).val v
        simpa only [ufInit_rootOf] using heq
      simp only [forestBottleneckValue,hw]
      exact iff_of_false (by simp) (fun hh => heq (hc.mpr hh))
  | append_singleton front e ih =>
    intro horder hweight hnonneg hf F hF u v threshold ht
    obtain ⟨hord,_,hord_cross⟩ := List.pairwise_append.mp horder
    obtain ⟨hwt,_,hwt_cross⟩ := List.pairwise_append.mp hweight
    have hnn : ∀ f ∈ front, 0 ≤ f.weight :=
      fun f hfm => hnonneg f (List.mem_append_left [e] hfm)
    have hne : 0 ≤ e.weight := hnonneg e (List.mem_append_right front (List.mem_singleton_self e))
    have hfl : ∀ f ∈ front, ∀ r, (leaf r).val < f.node.val :=
      fun f hfm => hf f (List.mem_append_left [e] hfm)
    have hleaf : ∀ r, (leaf r).val < e.node.val :=
      hf e (List.mem_append_right front (List.mem_singleton_self e))
    let s := (buildKruskalMerges leaf front).val
    have hp : MergeParentsIncreasing s := buildKruskalMerges_parents leaf front hord hfl
    have hi : KruskalComponentInv leaf s := buildKruskalMerges_componentInv leaf hinj front hord hfl
    have hb : KruskalAllocatedBelow s e.node.val :=
      buildKruskalMerges_allocated leaf front e.node.val hleaf
        (fun f hfm => hord_cross f hfm e (List.mem_singleton_self e))
    let rank : Fin k → ℕ := fun z => k - z.val
    have hrank : ∀ z p, s.parent z = some p → rank p < rank z := by
      intro z p hh
      have hlt := hp z p hh
      dsimp only [rank]
      omega
    let oldForest := (buildRankedForest s.parent rank hrank).val
    have hOldParent : oldForest.parent = s.parent := rfl
    have hstate := buildKruskalMerges_append_one leaf front e
    have hNewParent : F.parent = (kruskalMergeStep s e.src e.dst e.node e.weight).val.parent :=
      hF.trans (congrArg KruskalMergeState.parent hstate)
    have hfilter : front.filter (fun f => decide (f.weight ≤ e.weight)) = front := by
      apply List.filter_eq_self.mpr
      intro f hfm
      exact decide_eq_true (hwt_cross f hfm e (List.mem_singleton_self e))
    have hbound : ∀ a b, rootOf s.components a = rootOf s.components b →
        forestBottleneckValue oldForest s.height leaf a b ≤ (e.weight : WithTop ℝ) := by
      intro a b hab
      have hOld := ih hord hwt hnn hfl oldForest hOldParent a b e.weight hne
      rw [hfilter] at hOld
      exact hOld.mpr ((buildKruskalMerges_connected leaf front a b).mp hab)
    rw [hstate]
    apply (kruskalMergeStep_threshold s hi hp e.src e.dst e.node e.weight hb oldForest F
      hOldParent hNewParent hbound u v threshold).trans
    by_cases hte : e.weight ≤ threshold
    · rw [if_pos hte]
      have hfilterAll : (front ++ [e]).filter (fun f => decide (f.weight ≤ threshold)) = front ++ [e] := by
        apply List.filter_eq_self.mpr
        intro f hfm
        rcases List.mem_append.mp hfm with hfm | hfm
        · exact decide_eq_true ((hwt_cross f hfm e (List.mem_singleton_self e)).trans hte)
        · have he := List.mem_singleton.mp hfm
          subst f
          exact decide_eq_true hte
      rw [hfilterAll]
      have hc := buildKruskalMerges_connected leaf (front ++ [e]) u v
      rwa [hstate] at hc
    · rw [if_neg hte]
      have hfilterLast : (front ++ [e]).filter (fun f => decide (f.weight ≤ threshold)) =
          front.filter (fun f => decide (f.weight ≤ threshold)) := by
        rw [List.filter_append,List.filter_singleton]
        simp [hte]
      rw [hfilterLast]
      exact ih hord hwt hnn hfl oldForest hOldParent u v threshold ht

/-- The same theorem for the actual retained external-LCA query trace. -/
theorem buildKruskalMergeIndex_threshold {n k : ℕ} (leaf : Fin n → Fin k)
    (hinj : Function.Injective leaf) (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hweight : events.Pairwise fun a b => a.weight ≤ b.weight)
    (hnonneg : ∀ e ∈ events, 0 ≤ e.weight)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val)
    (u v : Fin n) (threshold : ℝ) (ht : 0 ≤ threshold) :
    (((buildKruskalMergeIndex leaf events horder hf).val.query u v).val ≤
        (threshold : WithTop ℝ) ↔
      ufEquiv (kruskalUnionOps (events.filter fun e => decide (e.weight ≤ threshold))) u v) := by
  rw [KruskalMergeIndex.query_val,buildKruskalMergeIndex_height,buildKruskalMergeIndex_leaf]
  exact buildKruskalMerges_threshold leaf hinj events horder hweight hnonneg hf
    (buildKruskalMergeIndex leaf events horder hf).val.forest
    (buildKruskalMergeIndex_parent leaf events horder hf) u v threshold ht

theorem kruskalMergeStep_height_nonneg {n k : ℕ} (s : KruskalMergeState n k)
    (hs : ∀ z, 0 ≤ s.height z) (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hw : 0 ≤ weight) : ∀ z, 0 ≤ (kruskalMergeStep s x y fresh weight).val.height z := by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs
  · exact hs
  · intro z
    by_cases hz : z = fresh
    · subst z
      change 0 ≤ (Function.update s.height fresh weight) fresh
      rw [Function.update_self]
      exact hw
    · change 0 ≤ (Function.update s.height fresh weight) z
      rw [Function.update_of_ne hz]
      exact hs z

theorem kruskalMergeLoop_height_nonneg {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (s : KruskalMergeState n k) (hs : ∀ z, 0 ≤ s.height z)
    (hw : ∀ e ∈ events, 0 ≤ e.weight) :
    ∀ z, 0 ≤ (kruskalMergeLoop events s).val.height z := by
  induction events generalizing s with
  | nil => exact hs
  | cons e events ih =>
    exact ih (kruskalMergeStep s e.src e.dst e.node e.weight).val
      (kruskalMergeStep_height_nonneg s hs e.src e.dst e.node e.weight (hw e List.mem_cons_self))
      (fun f hfm => hw f (List.mem_cons_of_mem e hfm))

theorem buildKruskalMerges_height_nonneg {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (hw : ∀ e ∈ events, 0 ≤ e.weight) :
    ∀ z, 0 ≤ (buildKruskalMerges leaf events).val.height z :=
  kruskalMergeLoop_height_nonneg events (kruskalMergeInit leaf).val (fun _ => le_refl 0) hw

theorem buildKruskalMergeIndex_query_nonneg {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val)
    (hw : ∀ e ∈ events, 0 ≤ e.weight) (u v : Fin n) :
    (0 : WithTop ℝ) ≤ ((buildKruskalMergeIndex leaf events horder hf).val.query u v).val := by
  rw [KruskalMergeIndex.query_val,buildKruskalMergeIndex_height,buildKruskalMergeIndex_leaf]
  cases (buildKruskalMergeIndex leaf events horder hf).val.forest.lca (leaf u) (leaf v) with
  | none => exact le_top
  | some w =>
    change ((0 : ℝ) : WithTop ℝ) ≤ ((buildKruskalMerges leaf events).val.height w : WithTop ℝ)
    exact WithTop.coe_le_coe.mpr (buildKruskalMerges_height_nonneg leaf events hw w)

theorem withTop_eq_coe_of_nonneg_threshold (answer : WithTop ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hn : 0 ≤ answer)
    (hspec : ∀ threshold : ℝ, 0 ≤ threshold → (answer ≤ threshold ↔ r ≤ threshold)) :
    answer = (r : WithTop ℝ) := by
  have hu := (hspec r hr).mpr (le_rfl : r ≤ r)
  have hne : answer ≠ ⊤ := by
    intro he
    rw [he] at hu
    simp at hu
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hne
  have ha0 : 0 ≤ a := by
    rw [← ha] at hn
    exact_mod_cast hn
  have har : a ≤ r := by
    rw [← ha] at hu
    exact_mod_cast hu
  have hra : r ≤ a := (hspec a ha0).mp (by rw [← ha])
  rw [← ha,le_antisymm har hra]

end SSSP.Primitives
