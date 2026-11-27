import SSSP.Auxiliary.OwnerIndexGeometricBounds
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The indexed family order contains exactly the geometric family list. -/
theorem ownerIndex_family_length (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F) :
    (familyOrderedAtoms D cert (I.familyID f).1 (I.familyID f).2).length = I.familySize f := by
  have hh := congrArg List.length (I.familyOrder_reps f)
  simpa using hh.symm

/-- The terminal array entry contributes zero, so summing all stored outgoing
family gaps is exactly the geometric family tour. -/
theorem ownerIndex_family_gap_sum (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F) :
    (∑ p : Fin (I.familySize f), I.gap f p.val) =
      familyTourLen D cert (I.familyID f).1 (I.familyID f).2 := by
  simp_rw [I.gap_eq]
  rw [Fin.sum_univ_eq_sum_range]
  have hn : I.familySize f - 1 + 1 = I.familySize f := by have := I.familySize_pos f; omega
  have hz : familyGap D cert (I.familyID f).1 (I.familyID f).2 (I.familySize f - 1) = 0 := by
    unfold familyGap
    dsimp only
    have hh : ¬ I.familySize f - 1 + 1 < (familyOrderedAtoms D cert (I.familyID f).1 (I.familyID f).2).length := by
      rw [ownerIndex_family_length D cert hmst I f,hn]
      exact Nat.lt_irrefl _
    rw [dif_neg hh]
  conv_lhs => rw [← hn]
  rw [Finset.sum_range_succ,hz,add_zero]
  unfold familyTourLen
  rw [ownerIndex_family_length D cert hmst I f]

/-- Adjacent left-gap charges are a subcollection of the same family tour. -/
theorem ownerIndex_family_left_gap_sum_le (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F) :
    (∑ p : Fin (I.familySize f), if 0 < p.val then I.gap f (p.val-1) else 0) ≤
      familyTourLen D cert (I.familyID f).1 (I.familyID f).2 := by
  change (∑ p : Fin (I.familySize f), (fun i : ℕ => if 0 < i then I.gap f (i-1) else 0) p.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if 0 < i then I.gap f (i-1) else 0) (I.familySize f)]
  have hn : I.familySize f - 1 + 1 = I.familySize f := by have := I.familySize_pos f; omega
  conv_lhs => rw [← hn]
  rw [Finset.sum_range_succ']
  simp only [Nat.add_pos_right,↓reduceIte,Nat.add_sub_cancel,Nat.lt_irrefl,zero_add]
  simp_rw [I.gap_eq]
  unfold familyTourLen
  rw [ownerIndex_family_length D cert hmst I f]
  simp

/-- Boundary-gap resources are indexed by the atom that creates the split.
The finite sums retain the genuine family-position identity. -/
noncomputable def ownerAtomBoundaryBudget (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) : ℝ :=
  ∑ f : Fin I.F, ∑ p : Fin (I.familySize f),
    if I.familyOrder f p = a then
      ((if 0 < p.val then I.gap f (p.val-1) else 0) + I.gap f p.val) / I.width f
    else 0

theorem ownerAtomBoundaryBudget_nonneg (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    0 ≤ ownerAtomBoundaryBudget D cert hmst I a := by
  apply Finset.sum_nonneg
  intro f hf
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact div_nonneg (add_nonneg (I.gap_nonneg _ _) (I.gap_nonneg _ _)) (I.width_pos _).le
  · exact div_nonneg (add_nonneg (le_refl 0) (I.gap_nonneg _ _)) (I.width_pos _).le
  · exact le_refl 0

/-- A split's real neighboring gaps are covered by its own atom resource. -/
theorem ownerAtomBoundaryBudget_offer (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (p : Fin (I.familySize f)) :
    ((if 0 < p.val then I.gap f (p.val-1) else 0) + I.gap f p.val) / I.width f ≤
      ownerAtomBoundaryBudget D cert hmst I (I.familyOrder f p) := by
  let term : (g : Fin I.F) → Fin (I.familySize g) → ℝ := fun g q =>
    if I.familyOrder g q = I.familyOrder f p then
      ((if 0 < q.val then I.gap g (q.val-1) else 0) + I.gap g q.val) / I.width g else 0
  have hn : ∀ g q, 0 ≤ term g q := by
    intro g q
    dsimp only [term]
    split_ifs
    · exact div_nonneg (add_nonneg (I.gap_nonneg _ _) (I.gap_nonneg _ _)) (I.width_pos _).le
    · exact div_nonneg (add_nonneg (le_refl 0) (I.gap_nonneg _ _)) (I.width_pos _).le
    · exact le_refl 0
  have hp := Finset.single_le_sum (fun q (_ : q ∈ (Finset.univ : Finset (Fin (I.familySize f)))) => hn f q)
    (Finset.mem_univ p)
  have hf : (∑ q : Fin (I.familySize f), term f q) ≤ ∑ g : Fin I.F, ∑ q : Fin (I.familySize g), term g q := Finset.single_le_sum (f := fun g : Fin I.F => ∑ q : Fin (I.familySize g), term g q) (fun g (_ : g ∈ (Finset.univ : Finset (Fin I.F))) =>
    Finset.sum_nonneg (fun q _ => hn g q)) (Finset.mem_univ f)
  have hh := hp.trans hf
  simpa [term,ownerAtomBoundaryBudget] using hh

theorem ownerAtomBoundaryBudget_sum (I : OwnerSchedulerIndex D cert hmst) :
    (∑ a : Fin I.A, ownerAtomBoundaryBudget D cert hmst I a) ≤ 512 * (G.n : ℝ) := by
  unfold ownerAtomBoundaryBudget
  rw [Finset.sum_comm]
  have hh : (∑ f : Fin I.F, ∑ a : Fin I.A, ∑ p : Fin (I.familySize f),
      if I.familyOrder f p = a then
        ((if 0 < p.val then I.gap f (p.val-1) else 0) + I.gap f p.val) / I.width f else 0) =
      ∑ f : Fin I.F, ∑ p : Fin (I.familySize f),
        ((if 0 < p.val then I.gap f (p.val-1) else 0) + I.gap f p.val) / I.width f := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [Finset.sum_comm]
    simp
  rw [hh]
  have hpoint : ∀ f : Fin I.F,
      (∑ p : Fin (I.familySize f),
        ((if 0 < p.val then I.gap f (p.val-1) else 0) + I.gap f p.val) / I.width f) ≤
      2 * (familyTourLen D cert (I.familyID f).1 (I.familyID f).2 / I.width f) := by
    intro f
    rw [← Finset.sum_div,Finset.sum_add_distrib,ownerIndex_family_gap_sum D cert hmst I f]
    have hh := ownerIndex_family_left_gap_sum_le D cert hmst I f
    have hq := I.width_pos f
    apply (div_le_iff₀ hq).mpr
    have hd : familyTourLen D cert (I.familyID f).1 (I.familyID f).2 / I.width f * I.width f =
      familyTourLen D cert (I.familyID f).1 (I.familyID f).2 := div_mul_cancel₀ _ (ne_of_gt hq)
    nlinarith
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (Fin I.F))) => hpoint f)
  rw [← Finset.mul_sum] at hsum
  exact hsum.trans (by nlinarith [ownerIndex_tour_ratio_sum D cert hmst I])

/-- Actual registrations consume at most twice the normalized tour resource. -/
theorem ownerDistances_registration_boundary_budget (I : OwnerSchedulerIndex D cert hmst) :
    ownerHistoryRegistrationWeight D cert hmst I (ownerAtomBoundaryBudget D cert hmst I)
      (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val) ≤
      512 * (G.n : ℝ) := by
  exact (ownerDistances_registration_weight_le D cert hmst I _
    (ownerAtomBoundaryBudget_nonneg D cert hmst I)).trans (ownerAtomBoundaryBudget_sum D cert hmst I)

end SSSP.Auxiliary
