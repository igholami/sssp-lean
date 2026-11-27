import SSSP.Auxiliary.OwnerLocalInitializationCost
import SSSP.Auxiliary.OwnerCopyBounds
import SSSP.Primitives.SplitFindminResourceBound
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- All heterogeneous local sequence sizes share the physical graph's
iterated-logarithm factor. -/
theorem ownerIndex_local_tau_sum (I : OwnerSchedulerIndex D cert hmst) :
    (∑ a : Fin I.A, ((I.bundle a).cap.D.N : ℝ) * tau (I.bundle a).cap.D.N) ≤
      8 * (G.n : ℝ) * tau G.n := by
  have hn := (ownerIndex_localSizes D cert hmst I).1
  have hpoint : ∀ a : Fin I.A, (I.bundle a).cap.D.N ≤ 4 * G.n := by
    intro a
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hn
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin I.A))) =>
    mul_le_mul_of_nonneg_left ((tau_mono (hpoint a)).trans (SSSP.Model.tau_four_mul_le G.n))
      (Nat.cast_nonneg (I.bundle a).cap.D.N))
  rw [← Finset.sum_mul] at hsum
  have hnR : (∑ a : Fin I.A, ((I.bundle a).cap.D.N : ℝ)) ≤ 4 * (G.n : ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ tau G.n := (tau_pos G.n).le
  nlinarith

/-- Family split-findmin initialization budgets sum over disjoint atom lists. -/
theorem ownerIndex_family_tau_sum (I : OwnerSchedulerIndex D cert hmst) :
    (∑ f : Fin I.F, (I.familySize f : ℝ) * tau (I.familySize f)) ≤
      (G.n : ℝ) * tau G.n := by
  have hs := ownerIndex_familySizes_sum D cert hmst I
  have ha := ownerIndex_A_le D cert hmst I
  have hp : ∀ f : Fin I.F, I.familySize f ≤ G.n := by
    intro f
    have hh : I.familySize f ≤ ∑ g : Fin I.F, I.familySize g :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
    omega
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (Fin I.F))) =>
    mul_le_mul_of_nonneg_left (tau_mono (hp f)) (Nat.cast_nonneg (I.familySize f)))
  rw [← Finset.sum_mul] at hsum
  have hsR : (∑ f : Fin I.F, (I.familySize f : ℝ)) ≤ (G.n : ℝ) := by exact_mod_cast (hs.le.trans ha)
  exact hsum.trans (mul_le_mul_of_nonneg_right hsR (tau_pos G.n).le)

/-- Actual fresh local evaluators and their residual potentials have the
paper's global linear-times-iterated-log bound. The normalization constant is
a constructor property, rather than a runtime-cost hypothesis. -/
theorem ownerIndex_local_initial_resources (I : OwnerSchedulerIndex D cert hmst)
    (hc0 : ∀ a, (I.bundle a).onh.c0 ≤ 2) :
    (∑ a : Fin I.A,
      let call := initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)
      let ghost : GhostState (I.bundle a).onh :=
        {clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0}
      (call.cost : ℝ) + 2 * evalPot (I.bundle a).onh call.val ghost (fun _ => False)) ≤
      135000000 * (treeQueryOverhead : ℝ) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  have hpoint : ∀ a : Fin I.A,
      let call := initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)
      let ghost : GhostState (I.bundle a).onh :=
        {clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0}
      (call.cost : ℝ) + 2 * evalPot (I.bundle a).onh call.val ghost (fun _ => False) ≤
        10020 * ((I.bundle a).cap.D.N : ℝ) * tau (I.bundle a).cap.D.N +
        40000 * (treeQueryOverhead : ℝ) * ((I.bundle a).cap.D.M : ℝ) + 33600000 * (treeQueryOverhead : ℝ) * ((I.bundle a).cap.D.N : ℝ) := by
    intro a
    have hh := ownerLocal_initialization_amortized (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)
    have hcc := hc0 a
    have hnn : 0 ≤ ((I.bundle a).cap.D.N : ℝ) := Nat.cast_nonneg _
    dsimp only [evalC0] at hh
    dsimp only at hh ⊢
    have hk : (0 : ℝ) ≤ (treeQueryOverhead : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc hnn) hk]
  have hh := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin I.A))) => hpoint a)
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hh
  have ht := ownerIndex_local_tau_sum D cert hmst I
  have hn := (ownerIndex_localSizes D cert hmst I).1
  have hm := (ownerIndex_localSizes D cert hmst I).2
  have hnR : (∑ a : Fin I.A, ((I.bundle a).cap.D.N : ℝ)) ≤ 4 * (G.n : ℝ) := by exact_mod_cast hn
  have hmR : (∑ a : Fin I.A, ((I.bundle a).cap.D.M : ℝ)) ≤ 8 * (G.m : ℝ) + 2 * (G.n : ℝ) := by exact_mod_cast hm
  have hnn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hnt : (G.n : ℝ) ≤ (G.n : ℝ) * tau G.n := by
    nlinarith [tau_ge_two G.n]
  have hmnn : 0 ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have hk : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
  have hksN := mul_le_mul_of_nonneg_left hnR (by linarith : (0 : ℝ) ≤ (treeQueryOverhead : ℝ))
  have hksM := mul_le_mul_of_nonneg_left hmR (by linarith : (0 : ℝ) ≤ (treeQueryOverhead : ℝ))
  have hkn := mul_le_mul_of_nonneg_left hnt (by linarith : (0 : ℝ) ≤ (treeQueryOverhead : ℝ))
  have hknt := mul_le_mul_of_nonneg_right hk (mul_nonneg hnn (tau_pos G.n).le)
  dsimp only
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith

/-- Actual family SFM construction costs and unspent split resources are
jointly bounded before the first chronological activation. -/
theorem ownerIndex_family_initial_resources (I : OwnerSchedulerIndex D cert hmst) :
    (∑ f : Fin I.F, (
      ((splitFindminSFM.init (k := I.familySize f) (hk := I.familySize_pos f) (fun _ => ⊤)).cost : ℝ) +
      (splitFindminSFM.remCost (splitFindminSFM.init (k := I.familySize f)
        (hk := I.familySize_pos f) (fun _ => ⊤)).val : ℝ))) ≤
      5000 * (G.n : ℝ) * tau G.n := by
  have hh := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (Fin I.F))) =>
    splitFindmin_init_resource_le (I.familySize_pos f) (fun _ => ⊤))
  simp only [mul_assoc, ← Finset.mul_sum] at hh
  exact hh.trans (by nlinarith [ownerIndex_family_tau_sum D cert hmst I])

end SSSP.Auxiliary
