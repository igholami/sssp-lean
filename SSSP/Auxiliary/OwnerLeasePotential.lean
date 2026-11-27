import SSSP.Auxiliary.OwnerFamilyGapCost
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation

noncomputable def ownerCalendarLease (q frontier upper : ℝ) : ℝ :=
  1 + max 0 ((upper-frontier)/q)

theorem ownerCalendarLease_one_le (q frontier upper : ℝ) :
    1 ≤ ownerCalendarLease q frontier upper := by
  unfold ownerCalendarLease
  linarith [le_max_left (0 : ℝ) ((upper-frontier)/q)]

theorem ownerCalendarLease_mono_frontier (q lo hi upper : ℝ) (hq : 0 < q) (hlh : lo ≤ hi) :
    ownerCalendarLease q hi upper ≤ ownerCalendarLease q lo upper := by
  unfold ownerCalendarLease
  have hd : (upper-hi)/q ≤ (upper-lo)/q := div_le_div_of_nonneg_right (by linarith) hq.le
  have hm := max_le_max_left 0 hd
  linarith

theorem ownerCalendarLease_mono_upper (q frontier upper upper' : ℝ)
    (hq : 0 < q) (hu : upper ≤ upper') :
    ownerCalendarLease q frontier upper ≤ ownerCalendarLease q frontier upper' := by
  unfold ownerCalendarLease
  have hd : (upper-frontier)/q ≤ (upper'-frontier)/q := div_le_div_of_nonneg_right (by linarith) hq.le
  have hm := max_le_max_left 0 hd
  linarith

/-- One genuine failed query, or one retained registered cell, is paid by the
actual width-calendar advance of its persistent finite lease. -/
theorem ownerCalendarLease_advance (q lo hi upper : ℝ) (hq : 0 < q)
    (hw : hi = lo + q) (hu : hi ≤ upper) :
    1 + ownerCalendarLease q hi upper ≤ ownerCalendarLease q lo upper := by
  have hh : 0 ≤ (upper-hi)/q := div_nonneg (by linarith) hq.le
  have hl : 0 ≤ (upper-lo)/q := div_nonneg (by linarith) hq.le
  have he : (upper-lo)/q = (upper-hi)/q + 1 := by
    apply (div_eq_iff (ne_of_gt hq)).mpr
    have hd := div_mul_cancel₀ (upper-hi) (ne_of_gt hq)
    nlinarith
  simp only [ownerCalendarLease,max_eq_right hh,max_eq_right hl]
  linarith

/-- A real split padding creates a bounded amount of calendar resource. -/
theorem ownerCalendarLease_boundary (q lo right z L gap upper : ℝ)
    (hq : 0 < q) (hw : right = lo + q) (hz : z ≤ right)
    (hL : 0 ≤ L) (hg : 0 ≤ gap) (hu : upper ≤ max right (z+L+gap)) :
    ownerCalendarLease q lo upper ≤ 2 + L/q + gap/q := by
  have hU : upper ≤ right+L+gap := hu.trans (max_le (by linarith) (by linarith))
  have hdiv : (upper-lo)/q ≤ 1 + L/q + gap/q := by
    apply (div_le_iff₀ hq).mpr
    have hdL := div_mul_cancel₀ L (ne_of_gt hq)
    have hdg := div_mul_cancel₀ gap (ne_of_gt hq)
    nlinarith
  have hnon : 0 ≤ 1 + L/q + gap/q := by positivity
  unfold ownerCalendarLease
  have hh := max_le hnon hdiv
  linarith

theorem ownerCalendarLease_registered (q lo right z L : ℝ)
    (hq : 0 < q) (hw : right = lo+q) (hz : z ≤ right) (hL : 0 ≤ L) :
    ownerCalendarLease q lo (z+L) ≤ 2 + L/q := by
  have hh := ownerCalendarLease_boundary q lo right z L 0 (z+L) hq hw hz hL (le_refl 0)
    (by simpa only [add_zero] using le_max_right right (z+L))
  simpa using hh

/-- A split creates only two possible run leases and one registered lease.
Their resource is charged to the actual registering atom and adjacent gaps. -/
theorem ownerCalendarLease_split_birth (q lo right z L gapLeft gapRight : ℝ)
    (hasLeft hasRight : Bool) (hq : 0 < q) (hw : right = lo+q) (hz : z ≤ right)
    (hL : 0 ≤ L) (hgL : 0 ≤ gapLeft) (hgR : 0 ≤ gapRight) :
    (if hasLeft then ownerCalendarLease q lo (max right (z+L+gapLeft)) else 0) +
      ownerCalendarLease q lo (z+L) +
      (if hasRight then ownerCalendarLease q lo (max right (z+L+gapRight)) else 0) ≤
      6 + 3 * (L/q) + (if hasLeft then gapLeft/q else 0) +
        (if hasRight then gapRight/q else 0) := by
  have hleft := ownerCalendarLease_boundary q lo right z L gapLeft _ hq hw hz hL hgL (le_refl _)
  have hright := ownerCalendarLease_boundary q lo right z L gapRight _ hq hw hz hL hgR (le_refl _)
  have hreg := ownerCalendarLease_registered q lo right z L hq hw hz hL
  have hdiv := div_nonneg hL hq.le
  cases hasLeft <;> cases hasRight <;> simp only [Bool.false_eq_true,Bool.true_eq,↓reduceIte] <;> linarith

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Initial run leases consume the inclusive family horizons, whose total
normalized width is already controlled by the geometric scan-count theorem. -/
theorem ownerInitial_calendar_lease_sum (I : OwnerSchedulerIndex D cert hmst)
    (upper : Fin I.F → ℝ)
    (hu : ∀ f, upper f ≤ familyHorizon D cert (I.familyID f).1 (I.familyID f).2) :
    (∑ f : Fin I.F, ownerCalendarLease (I.width f) 0 (upper f)) ≤ 268 * (G.n : ℝ) := by
  have hp : ∀ f : Fin I.F, ownerCalendarLease (I.width f) 0 (upper f) ≤
      (familyScanCount D cert (I.familyID f).1 (I.familyID f).2 : ℝ) + 1 := by
    intro f
    have hq := I.width_pos f
    have hd := div_le_div_of_nonneg_right (hu f) hq.le
    have hh := Nat.lt_floor_add_one (familyHorizon D cert (I.familyID f).1 (I.familyID f).2 / I.width f)
    have he : (familyScanCount D cert (I.familyID f).1 (I.familyID f).2 : ℝ) =
        (Nat.floor (familyHorizon D cert (I.familyID f).1 (I.familyID f).2 / I.width f) : ℝ) + 1 := by
      rw [I.width_eq]
      simp only [familyScanCount,Nat.cast_add,Nat.cast_one]
    have hn : (0 : ℝ) ≤ (Nat.floor (familyHorizon D cert (I.familyID f).1 (I.familyID f).2 / I.width f) : ℝ) := Nat.cast_nonneg _
    unfold ownerCalendarLease
    rw [sub_zero]
    have hmax : max 0 (upper f / I.width f) ≤
        (familyScanCount D cert (I.familyID f).1 (I.familyID f).2 : ℝ) :=
      max_le (by linarith) (by linarith)
    linarith
  have hh := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (Fin I.F))) => hp f)
  have hs := ownerIndex_sum_families_real_le D cert hmst I
    (fun f => (familyScanCount D cert f.1 f.2 : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  have ht : (∑ f ∈ occupiedFamilies D cert, (familyScanCount D cert f.1 f.2 : ℝ)) ≤
      267 * (G.n : ℝ) := by exact_mod_cast sum_familyScanCount_le D cert hmst
  have hf : (I.F : ℝ) ≤ (G.n : ℝ) := by
    exact_mod_cast (ownerIndex_F_le D cert hmst I).trans (ownerIndex_A_le D cert hmst I)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  linarith

/-- The total calendar resource born at genuine registrations is linear.
This sums the actual registration history, without assuming an event count. -/
theorem ownerDistances_registration_lease_budget (I : OwnerSchedulerIndex D cert hmst) :
    ownerHistoryRegistrationWeight D cert hmst I
      (fun a => 8 + 3 * (I.diameter a / I.width (I.familyOf a)) + ownerAtomBoundaryBudget D cert hmst I a)
      (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val) ≤
      526 * (G.n : ℝ) := by
  have hh := ownerDistances_registration_weight_le D cert hmst I
    (fun a => 8 + 3 * (I.diameter a / I.width (I.familyOf a)) + ownerAtomBoundaryBudget D cert hmst I a)
    (by intro a; have := ownerAtomBoundaryBudget_nonneg D cert hmst I a
        have := div_nonneg (I.diameter_nonneg a) (I.width_pos (I.familyOf a)).le
        linarith)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at hh
  have ha : (I.A : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast ownerIndex_A_le D cert hmst I
  have hd := ownerIndex_diameter_ratio_sum D cert hmst I
  have hg := ownerAtomBoundaryBudget_sum D cert hmst I
  linarith

end SSSP.Auxiliary
