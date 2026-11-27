import SSSP.Primitives.SplitFindmin
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- The implemented residual init/split resource has the paper's iterated-log
bound, independently of the particular online sequence subsequently issued. -/
theorem splitFindmin_budgetPerElem_le (k : ℕ) (hk : 1 ≤ k) :
    (splitFindminSFM.budgetPerElem k : ℝ) ≤ 5000 * tau k := by
  let C := ((400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
    (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80)
  have hC : C ≤ 4000 := by decide
  have hblocked (L : SFMFamily) (j : ℕ) :
      (blockedSFM L).budgetPerElem j = (400 + L.findCost + blockedSplitOverhead L) +
        L.budgetPerElem (sfmBlockSize j) := rfl
  have hdyadic (j : ℕ) : dyadicSFM.budgetPerElem j = 80 * (1 + Nat.clog 2 j) := rfl
  have heq : splitFindminSFM.budgetPerElem k = C + 80 * Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) := by
    dsimp only [C]
    simp only [splitFindminSFM,blocked1SFM,hblocked,hdyadic]
    ring
  have hb : sfmBlockSize k ≤ L k := by
    unfold sfmBlockSize
    apply max_le (L_ge_two k hk)
    unfold L
    exact Nat.clog_mono_right 2 (by omega)
  have hc : Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) ≤ Nat.clog 2 (Nat.clog 2 (L k + 2) + 2) := by
    apply Nat.clog_mono_right 2
    have h1 : Nat.clog 2 (sfmBlockSize k + 1) ≤ Nat.clog 2 (L k + 2) :=
      Nat.clog_mono_right 2 (by omega)
    change max 2 (Nat.clog 2 (sfmBlockSize k + 1)) ≤ _
    exact max_le (by omega) (by omega)
  have hcR : (Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) : ℝ) ≤
      (Nat.clog 2 (Nat.clog 2 (L k + 2) + 2) : ℝ) := by exact_mod_cast hc
  have hlog := hcR.trans (clog_clog_L_le_tau k)
  have hCR : (C : ℝ) ≤ 4000 := by exact_mod_cast hC
  have ht := tau_ge_two k
  rw [heq]
  push_cast
  linarith

 theorem splitFindmin_init_resource_le {k : ℕ} (hk : 1 ≤ k) (keys : Fin k → WithTop ℝ) :
    ((splitFindminSFM.init (k := k) (hk := hk) keys).cost : ℝ) +
      (splitFindminSFM.remCost (splitFindminSFM.init (k := k) (hk := hk) keys).val : ℝ) ≤
      5000 * (k : ℝ) * tau k := by
  have hi := splitFindminSFM.init_cost (k := k) (hk := hk) keys
  have hR : ((splitFindminSFM.init (k := k) (hk := hk) keys).cost : ℝ) +
      (splitFindminSFM.remCost (splitFindminSFM.init (k := k) (hk := hk) keys).val : ℝ) ≤
      (k : ℝ) * (splitFindminSFM.budgetPerElem k : ℝ) := by exact_mod_cast hi
  have hb := splitFindmin_budgetPerElem_le k hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  nlinarith
end SSSP.Primitives
