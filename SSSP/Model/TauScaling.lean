import SSSP.Model.Asymptotics

/-! Fixed-factor representation expansion preserves the triple-log work rate. -/
set_option autoImplicit false
namespace SSSP.Model

theorem tau_mul_le_add_one (c n : ℕ) (hc : c≤32) : tau (c*n)≤tau n+1 := by
  let A := Real.logb 2 ((n : ℝ)+16)
  let B := Real.logb 2 A
  let X := Real.logb 2 (((c*n : ℕ) : ℝ)+16)
  let Y := Real.logb 2 X
  have hn : (0 : ℝ)≤(n : ℝ) := Nat.cast_nonneg _
  have hcR : (c : ℝ)≤32 := by exact_mod_cast hc
  have hpoly : (((c*n : ℕ) : ℝ)+16)≤((n : ℝ)+16)^2 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcR hn,sq_nonneg (n : ℝ)]
  have hA : 0<A := lt_of_lt_of_le (by norm_num : (0 : ℝ)<4) (logb_two_ge_four n)
  have hB : (2 : ℝ)≤B := logb_logb_two_ge_two n
  have hBpos : 0<B := lt_of_lt_of_le (by norm_num : (0 : ℝ)<2) hB
  have hX : 0<X := lt_of_lt_of_le (by norm_num : (0 : ℝ)<4) (logb_two_ge_four (c*n))
  have hY : 0<Y := lt_of_lt_of_le (by norm_num : (0 : ℝ)<2) (logb_logb_two_ge_two (c*n))
  have h1 : X≤2*A := by
    calc
      _ ≤ Real.logb 2 (((n : ℝ)+16)^2) := Real.logb_le_logb_of_le (by norm_num)
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (c*n)) (by norm_num)) hpoly
      _ = _ := by simp only [Real.logb_pow,Nat.cast_ofNat,A]
  have h2 : Y≤1+B := by
    calc
      _ ≤ Real.logb 2 (2*A) := Real.logb_le_logb_of_le (by norm_num) hX h1
      _ = _ := by rw [Real.logb_mul (by norm_num) (ne_of_gt hA),Real.logb_self_eq_one (by norm_num)]
  have h2' : Y≤2*B := h2.trans (by linarith)
  have h3 : Real.logb 2 Y≤1+Real.logb 2 B := by
    calc
      _ ≤ Real.logb 2 (2*B) := Real.logb_le_logb_of_le (by norm_num) hY h2'
      _ = _ := by rw [Real.logb_mul (by norm_num) (ne_of_gt hBpos),Real.logb_self_eq_one (by norm_num)]
  change 1+Real.logb 2 Y≤(1+Real.logb 2 B)+1
  linarith

theorem tau_mul_le_twice (c n : ℕ) (hc : c≤32) : tau (c*n)≤2*tau n := by
  have h := tau_mul_le_add_one c n hc
  have ht := tau_ge_two n
  linarith

theorem tau_four_mul_le (n : ℕ) : tau (4*n)≤2*tau n := tau_mul_le_twice 4 n (by decide)

theorem tau_six_mul_le (n : ℕ) : tau (6*n)≤2*tau n := tau_mul_le_twice 6 n (by decide)

end SSSP.Model
