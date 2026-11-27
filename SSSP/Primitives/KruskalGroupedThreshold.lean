import SSSP.Primitives.KruskalGroupedConnectivity
import SSSP.Primitives.KruskalGroupedStep
import SSSP.Primitives.KruskalThresholdCorrectness
import SSSP.Primitives.KruskalStrictConnectivity

/-! A single Kruskal reconstruction may interleave independent groups in any
way. Real weights need be ordered only inside each group. The theorem concerns
the actual stored parents and real heights, with no runtime reweighting. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

theorem buildKruskalMerges_grouped_threshold {n k : ℕ} {β : Type} (group : Fin n → β)
    (leaf : Fin n → Fin k)
    (hinj : Function.Injective leaf) (events : List (KruskalMergeEvent n k)) :
    ∀ (horder : events.Pairwise fun a b => a.node.val < b.node.val)
      (hweight : events.Pairwise fun a b => group a.src=group b.src → a.weight ≤ b.weight)
      (hstable : ∀e∈events,group e.src=group e.dst)
      (hnonneg : ∀ e ∈ events, 0 ≤ e.weight)
      (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val)
      (F : RootedForest k) (hF : F.parent = (buildKruskalMerges leaf events).val.parent)
      (u v : Fin n) (threshold : ℝ), 0 ≤ threshold →
    (forestBottleneckValue F (buildKruskalMerges leaf events).val.height leaf u v ≤
        (threshold : WithTop ℝ) ↔
      ufEquiv (kruskalUnionOps (events.filter fun e => decide (e.weight ≤ threshold))) u v) := by
  induction events using List.reverseRecOn with
  | nil =>
    intro horder hweight hstable hnonneg hf F hF u v threshold ht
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
    intro horder hweight hstable hnonneg hf F hF u v threshold ht
    obtain ⟨hord,_,hord_cross⟩ := List.pairwise_append.mp horder
    obtain ⟨hwt,_,hwt_cross⟩ := List.pairwise_append.mp hweight
    have hst : ∀f∈front,group f.src=group f.dst :=
      fun f hfm => hstable f (List.mem_append_left [e] hfm)
    have hse : group e.src=group e.dst := hstable e (List.mem_append_right front (List.mem_singleton_self e))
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
    by_cases hg : group u=group e.src
    · have hfilter := kruskalUnionOps_filter_group (u:=u) (v:=v) group front hst
        (fun f => decide (f.weight ≤ e.weight)) (group e.src)
        (fun f hfm hfg => decide_eq_true (hwt_cross f hfm e (List.mem_singleton_self e) hfg)) hg
      have hbound : rootOf s.components u = rootOf s.components v →
          forestBottleneckValue oldForest s.height leaf u v ≤ (e.weight : WithTop ℝ) := by
        intro hab
        have hOld := ih hord hwt hst hnn hfl oldForest hOldParent u v e.weight hne
        exact hOld.mpr (hfilter.mp ((buildKruskalMerges_connected leaf front u v).mp hab))
      rw [hstate]
      apply (kruskalMergeStep_threshold_pair s hi hp e.src e.dst e.node e.weight hb oldForest F
        hOldParent hNewParent u v hbound threshold).trans
      by_cases hte : e.weight ≤ threshold
      · rw [if_pos hte]
        have hfilterAll := kruskalUnionOps_filter_group (u:=u) (v:=v) group (front++[e]) hstable
          (fun f => decide (f.weight ≤ threshold)) (group e.src) (by
            intro f hfm hfg
            rcases List.mem_append.mp hfm with hfm|hfm
            · exact decide_eq_true ((hwt_cross f hfm e (List.mem_singleton_self e) hfg).trans hte)
            · obtain rfl := List.mem_singleton.mp hfm
              exact decide_eq_true hte) hg
        have hc := buildKruskalMerges_connected leaf (front++[e]) u v
        rw [hstate] at hc
        exact hc.trans hfilterAll
      · rw [if_neg hte]
        have hfilterLast : (front++[e]).filter (fun f => decide (f.weight ≤ threshold)) =
            front.filter (fun f => decide (f.weight ≤ threshold)) := by
          rw [List.filter_append,List.filter_singleton]
          simp [hte]
        rw [hfilterLast]
        exact ih hord hwt hst hnn hfl oldForest hOldParent u v threshold ht
    · have hconn : rootOf (kruskalMergeStep s e.src e.dst e.node e.weight).val.components u =
          rootOf (kruskalMergeStep s e.src e.dst e.node e.weight).val.components v ↔
            rootOf s.components u=rootOf s.components v := by
        have hn := buildKruskalMerges_connected leaf (front++[e]) u v
        rw [hstate] at hn
        exact hn.trans ((kruskalUnionOps_append_other_group group front e hst hse hg).trans
          (buildKruskalMerges_connected leaf front u v).symm)
      have hv := kruskalMergeStep_pair_unchanged s hi hp e.src e.dst e.node e.weight hb
        oldForest F hOldParent hNewParent u v hconn
      rw [hstate,hv]
      have hfilterLast : ufEquiv (kruskalUnionOps ((front++[e]).filter (fun f => decide (f.weight ≤ threshold)))) u v ↔
          ufEquiv (kruskalUnionOps (front.filter (fun f => decide (f.weight ≤ threshold)))) u v := by
        rw [List.filter_append,List.filter_singleton]
        by_cases hte : e.weight ≤ threshold
        · simp only [hte,decide_true,ite_true]
          exact kruskalUnionOps_append_other_group group _ e
            (fun f hf => hst f (List.mem_filter.mp hf).1) hse hg
        · simp [hte]
      exact (ih hord hwt hst hnn hfl oldForest hOldParent u v threshold ht).trans hfilterLast.symm

/-- The retained query index reads the same actual grouped reconstruction. -/
theorem buildKruskalMergeIndex_grouped_threshold {n k : ℕ} {β : Type} (group : Fin n → β)
    (leaf : Fin n → Fin k) (hinj : Function.Injective leaf)
    (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hweight : events.Pairwise fun a b => group a.src=group b.src → a.weight≤b.weight)
    (hstable : ∀e∈events,group e.src=group e.dst)
    (hnonneg : ∀e∈events,0≤e.weight)
    (hf : ∀e∈events,∀r,(leaf r).val<e.node.val)
    (u v : Fin n) (threshold : ℝ) (ht : 0≤threshold) :
    ((buildKruskalMergeIndex leaf events horder hf).val.query u v).val ≤ (threshold : WithTop ℝ) ↔
      ufEquiv (kruskalUnionOps (events.filter fun e => decide (e.weight≤threshold))) u v := by
  rw [KruskalMergeIndex.query_val,buildKruskalMergeIndex_height,buildKruskalMergeIndex_leaf]
  exact buildKruskalMerges_grouped_threshold group leaf hinj events horder hweight hstable hnonneg hf
    (buildKruskalMergeIndex leaf events horder hf).val.forest
    (buildKruskalMergeIndex_parent leaf events horder hf) u v threshold ht

/-- Positive strict thresholds of the actual grouped forest. -/
theorem buildKruskalMerges_grouped_strict_threshold {n k : ℕ} {β : Type} (group : Fin n → β)
    (leaf : Fin n → Fin k) (hinj : Function.Injective leaf)
    (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hweight : events.Pairwise fun a b => group a.src=group b.src → a.weight≤b.weight)
    (hstable : ∀e∈events,group e.src=group e.dst)
    (hnonneg : ∀e∈events,0≤e.weight)
    (hf : ∀e∈events,∀r,(leaf r).val<e.node.val)
    (F : RootedForest k) (hF : F.parent=(buildKruskalMerges leaf events).val.parent)
    (u v : Fin n) (threshold : ℝ) (ht : 0<threshold) :
    forestBottleneckValue F (buildKruskalMerges leaf events).val.height leaf u v < (threshold : WithTop ℝ) ↔
      ufEquiv (kruskalUnionOps (events.filter fun e => decide (e.weight<threshold))) u v := by
  apply withTop_strict_kruskal_threshold events u v
    (forestBottleneckValue F (buildKruskalMerges leaf events).val.height leaf u v) ?_ ?_ threshold ht
  · cases hl : F.lca (leaf u) (leaf v) with
    | none => simp only [forestBottleneckValue,hl];exact le_top
    | some w =>
      simp only [forestBottleneckValue,hl]
      change (0 : WithTop ℝ)≤((buildKruskalMerges leaf events).val.height w : WithTop ℝ)
      exact WithTop.coe_le_coe.mpr (buildKruskalMerges_height_nonneg leaf events hnonneg w)
  · intro bound hb
    exact buildKruskalMerges_grouped_threshold group leaf hinj events horder hweight hstable hnonneg hf
      F hF u v bound hb

end SSSP.Primitives
