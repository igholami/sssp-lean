import SSSP.Model.Asymptotics
import SSSP.Primitives.UnionFind

/-! Uniform numerical bounds for the bounded local branch. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

theorem smallBranch_L_le (n : ℕ) (hsmall : n≤2*(L n)^4) : L n≤1025 := by
  have hn := bounded_L4_le n hsmall
  have hp : 2^1025=2^1024+2^1024 := by
    rw [show (1025 : ℕ)=1024+1 by norm_num,pow_succ]
    omega
  have ht : 2≤2^1024 := by
    calc 2=2^1 := by norm_num
         _ ≤ 2^1024 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  unfold L
  apply Nat.clog_le_of_le_pow
  omega

theorem smallBranch_clog_le (n : ℕ) (hsmall : n≤2*(L n)^4) : Nat.clog 2 (n+2)≤1026 :=
  (smallBranch_L_le n hsmall).trans (by norm_num)

theorem smallBranch_tau_le (n : ℕ) (hsmall : n≤2*(L n)^4) : tau n≤6 := by
  have hn := bounded_L4_le n hsmall
  have hp : 2^1025=2^1024+2^1024 := by
    rw [show (1025 : ℕ)=1024+1 by norm_num,pow_succ]
    omega
  have h16 : 16≤2^1024 := by
    calc 16=2^4 := by norm_num
         _ ≤ 2^1024 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hN16 : (n : ℝ)+16≤(2 : ℝ)^(1025 : ℕ) := by
    have hnat : n+16≤2^1025 := by omega
    exact_mod_cast hnat
  have h1 : Real.logb 2 ((n : ℝ)+16)≤1025 := by
    calc Real.logb 2 ((n : ℝ)+16)≤Real.logb 2 ((2 : ℝ)^(1025 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num)
            (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num)) hN16
         _ = 1025 := by rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)];ring
  have hpos1 : 0<Real.logb 2 ((n : ℝ)+16) := by linarith [logb_two_ge_four n]
  have h2 : Real.logb 2 (Real.logb 2 ((n : ℝ)+16))≤11 := by
    calc Real.logb 2 (Real.logb 2 ((n : ℝ)+16))≤Real.logb 2 ((2 : ℝ)^(11 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos1
            (by linarith [show (2 : ℝ)^(11 : ℕ)=2048 by norm_num])
         _ = 11 := by rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)];ring
  have hpos2 : 0<Real.logb 2 (Real.logb 2 ((n : ℝ)+16)) := by linarith [logb_logb_two_ge_two n]
  have h3 : Real.logb 2 (Real.logb 2 (Real.logb 2 ((n : ℝ)+16)))≤4 := by
    calc Real.logb 2 (Real.logb 2 (Real.logb 2 ((n : ℝ)+16)))≤Real.logb 2 ((2 : ℝ)^(4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos2
            (by linarith [show (2 : ℝ)^(4 : ℕ)=16 by norm_num])
         _ = 4 := by rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)];ring
  unfold tau
  linarith

theorem smallBranch_ufB1_le_four (n : ℕ) (hsmall : n≤2*(L n)^4) : ufB1 n≤4 := by
  have hl := smallBranch_L_le n hsmall
  have hb : ufB2 n≤11 := by
    unfold ufB2 ufB3
    apply Nat.clog_le_of_le_pow
    norm_num
    omega
  unfold ufB1
  apply Nat.clog_le_of_le_pow
  norm_num
  omega

theorem smallBranch_ufB1_le (n : ℕ) (hsmall : n≤2*(L n)^4) : ufB1 n≤60 :=
  (smallBranch_ufB1_le_four n hsmall).trans (by norm_num)

end SSSP.Local
