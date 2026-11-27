import SSSP.Local.StateGraph
import SSSP.Model.Asymptotics

/-! Logarithmic inequalities shared by the executed local construction and its public bound. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
theorem one_add_loglog_ge_two (N : ℕ) :
    (2 : ℝ) ≤ 1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
  have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) + 4 := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  have hlog1 : (2 : ℝ) ≤ Real.logb 2 ((N : ℝ) + 4) := by
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 ((N : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlog1
  linarith

theorem tau_le_four_loglog (N : ℕ) :
    tau N ≤ 4 * (1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4))) := by
  have hsq : (N : ℝ) + 16 ≤ ((N : ℝ) + 4) ^ (2 : ℕ) := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; nlinarith
  have hlog1 : Real.logb 2 ((N : ℝ) + 16) ≤ 2 * Real.logb 2 ((N : ℝ) + 4) := by
    calc Real.logb 2 ((N : ℝ) + 16)
        ≤ Real.logb 2 (((N : ℝ) + 4) ^ (2 : ℕ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
      _ = 2 * Real.logb 2 ((N : ℝ) + 4) := by rw [Real.logb_pow]; norm_num
  have hpos1 : 0 < Real.logb 2 ((N : ℝ) + 16) := by linarith [logb_two_ge_four N]
  have hposN4 : 0 < Real.logb 2 ((N : ℝ) + 4) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) + 4 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    calc (0 : ℝ) < 2 := by norm_num
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 ((N : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hlog2 : Real.logb 2 (Real.logb 2 ((N : ℝ) + 16)) ≤ 1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
    calc Real.logb 2 (Real.logb 2 ((N : ℝ) + 16))
        ≤ Real.logb 2 (2 * Real.logb 2 ((N : ℝ) + 4)) := Real.logb_le_logb_of_le (by norm_num) hpos1 hlog1
      _ = 1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
          rw [Real.logb_mul (by norm_num) (ne_of_gt hposN4), Real.logb_self_eq_one (by norm_num)]
  -- Elementary bound `1 / 2 ≤ Real.log 2` via `1 - 1/2 ≤ exp(-1/2)`!
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (- (1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (- (1 / 2 : ℝ))]
    have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at hexp
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos] at hexp
      linarith
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp2
  set y := Real.logb 2 (Real.logb 2 ((N : ℝ) + 16))
  have hy2 : (2 : ℝ) ≤ y := logb_logb_two_ge_two N
  have hlog_y_le : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < y)]
  have hlogb_y_le : Real.logb 2 y ≤ 2 * y := by
    rw [Real.logb, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
    nlinarith
  have hge2 := one_add_loglog_ge_two N
  unfold tau
  change 1 + Real.logb 2 y ≤ _
  linarith

theorem clog_L_le_four_loglog (N : ℕ) :
    (Nat.clog 2 (L N + 2) : ℝ) ≤ 4 * (1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4))) := by
  have h1 := clog_le_logb_two_add_one (L N + 2) (by omega)
  have hL := L_le_logb_add_one N
  have hsq : (N : ℝ) + 16 ≤ ((N : ℝ) + 4) ^ (2 : ℕ) := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; nlinarith
  have hlog1 : Real.logb 2 ((N : ℝ) + 16) ≤ 2 * Real.logb 2 ((N : ℝ) + 4) := by
    calc Real.logb 2 ((N : ℝ) + 16)
        ≤ Real.logb 2 (((N : ℝ) + 4) ^ (2 : ℕ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
      _ = 2 * Real.logb 2 ((N : ℝ) + 4) := by rw [Real.logb_pow]; norm_num
  have hlogN4_ge2 : (2 : ℝ) ≤ Real.logb 2 ((N : ℝ) + 4) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) + 4 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 ((N : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hL2_le : ((L N + 2 : ℕ) : ℝ) ≤ 4 * Real.logb 2 ((N : ℝ) + 4) := by push_cast; linarith
  have hlogN4_ne : Real.logb 2 ((N : ℝ) + 4) ≠ 0 := by linarith
  have hlog_L2 : Real.logb 2 ((L N + 2 : ℕ) : ℝ) ≤ 2 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
    calc Real.logb 2 ((L N + 2 : ℕ) : ℝ)
        ≤ Real.logb 2 (4 * Real.logb 2 ((N : ℝ) + 4)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hL2_le
      _ = Real.logb 2 4 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := Real.logb_mul (by norm_num) hlogN4_ne
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
      _ = 2 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have hge2 := one_add_loglog_ge_two N
  linarith


theorem clog_localB_le (G : PosGraph) : Nat.clog 2 (localB G.n + 2) ≤ 4 * Nat.clog 2 (L G.n + 2) + 1 := by
  unfold localB
  have h1 : (L G.n) ^ 4 + 2 ≤ 2 * (L G.n + 2) ^ 4 := by
    have : (L G.n) ^ 4 ≤ (L G.n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have : 2 ≤ (L G.n + 2) ^ 4 := by
      have : 2 ≤ L G.n + 2 := by omega
      calc 2 ≤ L G.n + 2 := this
        _ ≤ (L G.n + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have h2 : (L G.n + 2) ^ 4 ≤ (2 ^ Nat.clog 2 (L G.n + 2)) ^ 4 :=
    Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) 4
  have h3 : (L G.n) ^ 4 + 2 ≤ 2 ^ (4 * Nat.clog 2 (L G.n + 2) + 1) := by
    calc (L G.n) ^ 4 + 2 ≤ 2 * (L G.n + 2) ^ 4 := h1
      _ ≤ 2 * (2 ^ Nat.clog 2 (L G.n + 2)) ^ 4 := Nat.mul_le_mul_left 2 h2
      _ = 2 ^ (4 * Nat.clog 2 (L G.n + 2) + 1) := by rw [← pow_mul, mul_comm 4, pow_succ]; ring
  exact Nat.clog_le_of_le_pow h3

end SSSP.Local
