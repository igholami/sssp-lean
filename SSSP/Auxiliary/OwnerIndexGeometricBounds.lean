import SSSP.Auxiliary.OwnerCopyBounds
import SSSP.Auxiliary.OwnerRegistrationAccounting
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

 theorem ownerIndex_rep_family (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    I.rep a ∈ familyAtoms D cert (I.familyID (I.familyOf a)).1 (I.familyID (I.familyOf a)).2 := by
  have hm : I.rep a ∈ (List.finRange (I.familySize (I.familyOf a))).map
      (fun p => I.rep (I.familyOrder (I.familyOf a) p)) :=
    List.mem_map.mpr ⟨I.familyPos a,List.mem_finRange _,by rw [I.familyPos_spec]⟩
  rw [I.familyOrder_reps] at hm
  exact (mem_familyOrderedAtoms_iff D cert _ _ _).mp hm

 theorem ownerIndex_width_eq_q (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    I.width (I.familyOf a) = qVal D cert (I.rep a) :=
  (I.width_eq _).trans (family_atom_qVal_eq D cert (ownerIndex_rep_family D cert hmst I a)).symm

 theorem ownerIndex_sum_atoms_real_le (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin (auxGraph D cert).n → ℝ) (hw : ∀ r ∈ atomReps D cert, 0 ≤ weight r) :
    (∑ a : Fin I.A, weight (I.rep a)) ≤ ∑ r ∈ atomReps D cert, weight r := by
  have hsub : Finset.univ.image I.rep ⊆ atomReps D cert := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    have hm := atomRep_mem_atomReps D cert (I.rep_nonroot a)
    simpa only [I.rep_canonical] using hm
  have hi : Set.InjOn I.rep (Finset.univ : Finset (Fin I.A)) :=
    fun a _ b _ h => ownerIndex_rep_injective D cert hmst I h
  calc (∑ a : Fin I.A, weight (I.rep a))
      = ∑ r ∈ Finset.univ.image I.rep, weight r := (Finset.sum_image hi).symm
    _ ≤ ∑ r ∈ atomReps D cert, weight r := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => hw r hr)

 theorem ownerIndex_diameter_ratio_sum (I : OwnerSchedulerIndex D cert hmst) :
    (∑ a : Fin I.A, I.diameter a / I.width (I.familyOf a)) ≤ 2 * (G.n : ℝ) := by
  have hs := ownerIndex_sum_atoms_real_le D cert hmst I
    (fun r => atomTreeWeight D cert r / qVal D cert r) (by
      intro r hr
      exact div_nonneg (atomTreeWeight_nonneg D cert r) (le_of_lt (qVal_pos D cert (atomRep_ne_root D cert hmst hr))))
  have he : (∑ a : Fin I.A, I.diameter a / I.width (I.familyOf a)) =
      ∑ a : Fin I.A, atomTreeWeight D cert (I.rep a) / qVal D cert (I.rep a) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [I.diameter_eq,ownerIndex_width_eq_q D cert hmst I]
  rw [he]
  exact hs.trans (sum_atom_tree_weight_div_q_le D cert hmst)

 theorem ownerIndex_sum_families_real_le (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin (auxGraph D cert).n × ℕ → ℝ)
    (hw : ∀ f ∈ occupiedFamilies D cert, 0 ≤ weight f) :
    (∑ f : Fin I.F, weight (I.familyID f)) ≤ ∑ f ∈ occupiedFamilies D cert, weight f := by
  have hsub : Finset.univ.image I.familyID ⊆ occupiedFamilies D cert := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
    exact I.familyID_mem a
  have hi : Set.InjOn I.familyID (Finset.univ : Finset (Fin I.F)) := fun a _ b _ he => I.familyID_inj he
  calc (∑ f : Fin I.F, weight (I.familyID f))
      = ∑ f ∈ Finset.univ.image I.familyID, weight f := (Finset.sum_image hi).symm
    _ ≤ ∑ f ∈ occupiedFamilies D cert, weight f := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f hf _ => hw f hf)

 theorem ownerIndex_tour_ratio_sum (I : OwnerSchedulerIndex D cert hmst) :
    (∑ f : Fin I.F, familyTourLen D cert (I.familyID f).1 (I.familyID f).2 / I.width f) ≤ 256 * (G.n : ℝ) := by
  have hs := ownerIndex_sum_families_real_le D cert hmst I
    (fun f => familyTourLen D cert f.1 f.2 / familyQ D cert f.1 f.2) (by
      intro f hf
      have htn : 0 ≤ familyTourLen D cert f.1 f.2 := by
        unfold familyTourLen
        apply Finset.sum_nonneg
        intro i hi
        unfold familyGap
        dsimp only
        split_ifs
        · exact D_T_nonneg _ _ _
        · exact le_refl _
      exact div_nonneg htn (le_of_lt (familyQ_pos D cert hmst hf)))
  have he : (∑ f : Fin I.F, familyTourLen D cert (I.familyID f).1 (I.familyID f).2 / I.width f) =
      ∑ f : Fin I.F, familyTourLen D cert (I.familyID f).1 (I.familyID f).2 / familyQ D cert (I.familyID f).1 (I.familyID f).2 := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [I.width_eq]
  rw [he]
  exact hs.trans (sum_familyTourLen_div_q_le D cert hmst)

/-- Actual lifetime registration charges have a linear total, before counting
individual chronological cell calls. -/
 theorem ownerDistances_registration_lifetime_budget (I : OwnerSchedulerIndex D cert hmst) :
    ownerHistoryRegistrationWeight D cert hmst I (fun a => 2 + I.diameter a / I.width (I.familyOf a))
      (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val) ≤ 4 * (G.n : ℝ) := by
  have h := ownerDistances_registration_weight_le D cert hmst I
    (fun a => 2 + I.diameter a / I.width (I.familyOf a)) (by
      intro a
      exact add_nonneg (by norm_num) (div_nonneg (I.diameter_nonneg a) (le_of_lt (I.width_pos _))))
  have hd := ownerIndex_diameter_ratio_sum D cert hmst I
  have ha : (I.A : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast ownerIndex_A_le D cert hmst I
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith
end SSSP.Auxiliary
