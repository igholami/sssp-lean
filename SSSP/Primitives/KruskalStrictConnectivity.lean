import SSSP.Primitives.KruskalGroupedConnectivity

/-! Strict finite thresholds are unions of nonnegative closed thresholds.
Only proof witnesses are chosen; the implemented reconstruction is unchanged. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 theorem kruskalUnionOps_filter_mono {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (keep other : KruskalMergeEvent n k → Bool)
    (hkeep : ∀e∈events,keep e=true → other e=true)
    {u v : Fin n} :
    ufEquiv (kruskalUnionOps (events.filter keep)) u v →
      ufEquiv (kruskalUnionOps (events.filter other)) u v := by
  apply Relation.EqvGen.mono
  intro a b h
  obtain ⟨e,he,hs,ht⟩ := (kruskalUnionOps_mem (events.filter keep) a b).mp h
  obtain ⟨hm,hk⟩ := List.mem_filter.mp he
  exact (kruskalUnionOps_mem (events.filter other) a b).mpr
    ⟨e,List.mem_filter.mpr ⟨hm,hkeep e hm hk⟩,hs,ht⟩

 theorem strictKruskalUnionOps_exists_bound {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (threshold : ℝ) (ht : 0<threshold) (u v : Fin n) :
    ufEquiv (kruskalUnionOps (events.filter fun e => decide (e.weight<threshold))) u v ↔
      ∃bound : ℝ,0≤bound ∧ bound<threshold ∧
        ufEquiv (kruskalUnionOps (events.filter fun e => decide (e.weight≤bound))) u v := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨e,he,hs,hd⟩ := (kruskalUnionOps_mem _ a b).mp hab
      obtain ⟨hm,hweight⟩ := List.mem_filter.mp he
      have hw : e.weight<threshold := of_decide_eq_true hweight
      refine ⟨max 0 e.weight,le_max_left _ _,max_lt ht hw,Relation.EqvGen.rel a b ?_⟩
      exact (kruskalUnionOps_mem _ a b).mpr
        ⟨e,List.mem_filter.mpr ⟨hm,decide_eq_true (le_max_right 0 e.weight)⟩,hs,hd⟩
    | refl a => exact ⟨0,le_rfl,ht,Relation.EqvGen.refl a⟩
    | symm a b hab ih =>
      obtain ⟨w,hw,hwt,hconn⟩ := ih
      exact ⟨w,hw,hwt,Relation.EqvGen.symm a b hconn⟩
    | trans a b c hab hbc ih₁ ih₂ =>
      obtain ⟨x,hx,hxt,hconn₁⟩ := ih₁
      obtain ⟨y,hy,hyt,hconn₂⟩ := ih₂
      refine ⟨max x y,hx.trans (le_max_left _ _),max_lt hxt hyt,Relation.EqvGen.trans a b c ?_ ?_⟩
      · apply kruskalUnionOps_filter_mono events _ _ (fun e _ he => ?_) hconn₁
        exact decide_eq_true ((of_decide_eq_true he).trans (le_max_left _ _))
      · apply kruskalUnionOps_filter_mono events _ _ (fun e _ he => ?_) hconn₂
        exact decide_eq_true ((of_decide_eq_true he).trans (le_max_right _ _))
  · rintro ⟨bound,hb,hbt,hconn⟩
    apply kruskalUnionOps_filter_mono events _ _ (fun e _ he => ?_) hconn
    exact decide_eq_true ((of_decide_eq_true he).trans_lt hbt)

 theorem withTop_strict_kruskal_threshold {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (u v : Fin n) (answer : WithTop ℝ) (hn : (0 : WithTop ℝ)≤answer)
    (spec : ∀bound : ℝ,0≤bound → (answer≤(bound : WithTop ℝ) ↔
      ufEquiv (kruskalUnionOps (events.filter fun e => decide (e.weight≤bound))) u v))
    (threshold : ℝ) (ht : 0<threshold) :
    answer<(threshold : WithTop ℝ) ↔
      ufEquiv (kruskalUnionOps (events.filter fun e => decide (e.weight<threshold))) u v := by
  rw [strictKruskalUnionOps_exists_bound events threshold ht u v]
  constructor
  · intro h
    have htop : answer≠⊤ := by intro he;rw [he] at h;simp at h
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp htop
    have ha0 : 0≤a := by rw [←ha] at hn;exact_mod_cast hn
    have hat : a<threshold := by rw [←ha] at h;exact_mod_cast h
    exact ⟨a,ha0,hat,(spec a ha0).mp (by rw [←ha])⟩
  · rintro ⟨bound,hb,hbt,hconn⟩
    exact ((spec bound hb).mpr hconn).trans_lt (by exact_mod_cast hbt)

end SSSP.Primitives
