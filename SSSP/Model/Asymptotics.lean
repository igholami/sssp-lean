import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Asymptotic Functions and Parameter Bounds (Section 2)

Defines `L k = ⌈log₂(k + 2)⌉` and `tau k = 1 + log₂ log₂ log₂ (k + 16)`
matching Section 2 of the paper, and proves the elementary monotonicity,
bounded-cutoff, and polylogarithmic-dominance inequalities used throughout.
-/

set_option autoImplicit false

namespace SSSP.Model

/-- `L k = ⌈log₂(k + 2)⌉`. -/
def L (k : ℕ) : ℕ := Nat.clog 2 (k + 2)

/-- `τ(k) = 1 + log₂ log₂ log₂ (k + 16)`. -/
noncomputable def tau (k : ℕ) : ℝ :=
  1 + Real.logb 2 (Real.logb 2 (Real.logb 2 ((k : ℝ) + 16)))

theorem L_ge_one (k : ℕ) : 1 ≤ L k := by
  unfold L
  have h : 1 < k + 2 := by omega
  exact Nat.clog_pos (by norm_num) h

theorem L_ge_two (k : ℕ) (hk : 1 ≤ k) : 2 ≤ L k := by
  unfold L
  have h1 : 2 < k + 2 := by omega
  have h2 : 1 < Nat.clog 2 (k + 2) := by
    rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
    simpa using h1
  omega

theorem L_mono : Monotone L := by
  intro a b hab
  unfold L
  exact Nat.clog_mono_right 2 (by omega)

theorem logb_two_ge_four (k : ℕ) : (4 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 16) := by
  have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) + 16 := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
  calc
    (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    _ ≤ Real.logb 2 ((k : ℝ) + 16) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h16

theorem logb_logb_two_ge_two (k : ℕ) :
    (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((k : ℝ) + 16)) := by
  have h4 := logb_two_ge_four k
  calc
    (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    _ ≤ Real.logb 2 (Real.logb 2 ((k : ℝ) + 16)) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)

theorem tau_ge_two (k : ℕ) : (2 : ℝ) ≤ tau k := by
  unfold tau
  have h2 := logb_logb_two_ge_two k
  have h1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 ((k : ℝ) + 16))) := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 ((k : ℝ) + 16))) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  linarith

theorem tau_pos (k : ℕ) : (0 : ℝ) < tau k := by
  linarith [tau_ge_two k]

theorem tau_mono : Monotone tau := by
  intro a b hab
  unfold tau
  have ha1 : (0 : ℝ) < (a : ℝ) + 16 := by positivity
  have hab' : (a : ℝ) + 16 ≤ (b : ℝ) + 16 := by exact_mod_cast Nat.add_le_add_right hab 16
  have h1 : Real.logb 2 ((a : ℝ) + 16) ≤ Real.logb 2 ((b : ℝ) + 16) :=
    Real.logb_le_logb_of_le (by norm_num) ha1 hab'
  have ha2 : (0 : ℝ) < Real.logb 2 ((a : ℝ) + 16) := by linarith [logb_two_ge_four a]
  have h2 : Real.logb 2 (Real.logb 2 ((a : ℝ) + 16)) ≤
      Real.logb 2 (Real.logb 2 ((b : ℝ) + 16)) :=
    Real.logb_le_logb_of_le (by norm_num) ha2 h1
  have ha3 : (0 : ℝ) < Real.logb 2 (Real.logb 2 ((a : ℝ) + 16)) := by
    linarith [logb_logb_two_ge_two a]
  have h3 : Real.logb 2 (Real.logb 2 (Real.logb 2 ((a : ℝ) + 16))) ≤
      Real.logb 2 (Real.logb 2 (Real.logb 2 ((b : ℝ) + 16))) :=
    Real.logb_le_logb_of_le (by norm_num) ha3 h2
  linarith

theorem logb_two_le_clog (n : ℕ) (hn : 1 ≤ n) : Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) n
  calc
    Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    _ = (Nat.clog 2 n : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem clog_le_logb_two_add_one (n : ℕ) (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  by_cases h1 : n = 1
  · subst h1
    simp [Nat.clog]
  · have hn2 : 1 < n := by omega
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn2
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hltR : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ (n : ℝ) := by
      exact_mod_cast hlt.le
    have hlog : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      calc
        ((Nat.clog 2 n - 1 : ℕ) : ℝ)
            = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n - 1)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (n : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hltR
    have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith

theorem L_le_logb_add_one (k : ℕ) :
    (L k : ℝ) ≤ Real.logb 2 ((k : ℝ) + 16) + 1 := by
  unfold L
  have h1 := clog_le_logb_two_add_one (k + 2) (by omega)
  have h2 : Real.logb 2 ((k + 2 : ℕ) : ℝ) ≤ Real.logb 2 ((k : ℝ) + 16) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    push_cast; linarith
  linarith

/-- For any constant exponent `e ≥ 1`, `1 + log₂ log₂ (L(k)^e + 4) = O(τ(k))`. -/
theorem log_log_L_pow_le_tau (k : ℕ) (e : ℕ) (he : 1 ≤ e) :
    1 + Real.logb 2 (Real.logb 2 ((L k : ℝ) ^ e + 4)) ≤
      (4 + Real.logb 2 (e : ℝ)) * tau k := by
  set x : ℝ := Real.logb 2 ((k : ℝ) + 16)
  have hx4 : 4 ≤ x := logb_two_ge_four k
  have hL : (L k : ℝ) ≤ 2 * x := by
    have := L_le_logb_add_one k
    linarith
  have hL_nonneg : 0 ≤ (L k : ℝ) := Nat.cast_nonneg _
  have hpow : (L k : ℝ) ^ e + 4 ≤ (2 * x) ^ e + (2 * x) ^ e := by
    have h1 : (L k : ℝ) ^ e ≤ (2 * x) ^ e := pow_le_pow_left₀ hL_nonneg hL e
    have h2 : (4 : ℝ) ≤ (2 * x) ^ e := by
      have h8 : (4 : ℝ) ≤ (2 * x) ^ 1 := by linarith
      calc (4 : ℝ) ≤ (2 * x) ^ 1 := h8
        _ ≤ (2 * x) ^ e := pow_le_pow_right₀ (by linarith) he
    linarith
  have h2xe : (2 * x) ^ e + (2 * x) ^ e = 2 * (2 * x) ^ e := by ring
  have hpos1 : 0 < (L k : ℝ) ^ e + 4 := by positivity
  have hlog1 : Real.logb 2 ((L k : ℝ) ^ e + 4) ≤ 1 + (e : ℝ) * (1 + Real.logb 2 x) := by
    calc
      Real.logb 2 ((L k : ℝ) ^ e + 4)
          ≤ Real.logb 2 (2 * (2 * x) ^ e) := by
            apply Real.logb_le_logb_of_le (by norm_num) hpos1
            linarith
      _ = Real.logb 2 2 + Real.logb 2 ((2 * x) ^ e) := by
            rw [Real.logb_mul (by norm_num) (by positivity)]
      _ = 1 + (e : ℝ) * Real.logb 2 (2 * x) := by
            rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow]
      _ = 1 + (e : ℝ) * (1 + Real.logb 2 x) := by
            rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  have hlogx2 : 2 ≤ Real.logb 2 x := logb_logb_two_ge_two k
  have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hbound : 1 + (e : ℝ) * (1 + Real.logb 2 x) ≤ 4 * (e : ℝ) * Real.logb 2 x := by
    nlinarith
  have hpos_inner : 0 < Real.logb 2 ((L k : ℝ) ^ e + 4) := by
    have : (1 : ℝ) < (L k : ℝ) ^ e + 4 := by
      have hnn : (0 : ℝ) ≤ (L k : ℝ) ^ e := pow_nonneg hL_nonneg e
      linarith
    exact Real.logb_pos (by norm_num) this
  have hlog2 : Real.logb 2 (Real.logb 2 ((L k : ℝ) ^ e + 4)) ≤
      2 + Real.logb 2 (e : ℝ) + Real.logb 2 (Real.logb 2 x) := by
    calc
      Real.logb 2 (Real.logb 2 ((L k : ℝ) ^ e + 4))
          ≤ Real.logb 2 (4 * (e : ℝ) * Real.logb 2 x) :=
            Real.logb_le_logb_of_le (by norm_num) hpos_inner (hlog1.trans hbound)
      _ = Real.logb 2 (4 * (e : ℝ)) + Real.logb 2 (Real.logb 2 x) := by
            rw [Real.logb_mul (by positivity) (by linarith)]
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) + Real.logb 2 (e : ℝ) + Real.logb 2 (Real.logb 2 x) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
                Real.logb_mul (by norm_num) (by positivity)]
      _ = 2 + Real.logb 2 (e : ℝ) + Real.logb 2 (Real.logb 2 x) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have htau2 : 2 ≤ tau k := tau_ge_two k
  have htau_def : Real.logb 2 (Real.logb 2 x) = tau k - 1 := by
    unfold tau; ring
  have hloge_nonneg : 0 ≤ Real.logb 2 (e : ℝ) := Real.logb_nonneg (by norm_num) he1
  nlinarith

theorem log_log_L64_le_tau (k : ℕ) :
    1 + Real.logb 2 (Real.logb 2 ((L k : ℝ) ^ 64 + 4)) ≤ 10 * tau k := by
  have h := log_log_L_pow_le_tau k 64 (by norm_num)
  have h64 : Real.logb 2 (64 : ℝ) = 6 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; ring
  have : ((64 : ℕ) : ℝ) = 64 := by norm_num
  rw [this, h64] at h
  linarith

theorem clog_clog_L_le_tau (k : ℕ) :
    (Nat.clog 2 (Nat.clog 2 (L k + 2) + 2) : ℝ) ≤ 10 * tau k := by
  have h1 := clog_le_logb_two_add_one (Nat.clog 2 (L k + 2) + 2) (by omega)
  have h2 := clog_le_logb_two_add_one (L k + 2) (by omega)
  have h3 := log_log_L_pow_le_tau k 1 (by norm_num)
  have h1_zero : Real.logb 2 ((1 : ℕ) : ℝ) = 0 := by simp
  rw [h1_zero, add_zero, pow_one] at h3
  have hle1 : (Nat.clog 2 (L k + 2) : ℝ) + 2 ≤ 4 * Real.logb 2 ((L k : ℝ) + 4) := by
    have hpos : (1 : ℝ) ≤ Real.logb 2 ((L k : ℝ) + 4) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((L k : ℝ) + 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [L_ge_one k])
    have hmon : Real.logb 2 ((L k + 2 : ℕ) : ℝ) ≤ Real.logb 2 ((L k : ℝ) + 4) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      push_cast; linarith
    linarith
  have hpos_c : (0 : ℝ) < (Nat.clog 2 (L k + 2) + 2 : ℕ) := by positivity
  have hpos_L4 : 0 < Real.logb 2 ((L k : ℝ) + 4) := by
    apply Real.logb_pos (by norm_num)
    have hnn : (0 : ℝ) ≤ (L k : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog : Real.logb 2 ((Nat.clog 2 (L k + 2) + 2 : ℕ) : ℝ) ≤
      2 + Real.logb 2 (Real.logb 2 ((L k : ℝ) + 4)) := by
    calc
      Real.logb 2 ((Nat.clog 2 (L k + 2) + 2 : ℕ) : ℝ)
          ≤ Real.logb 2 (4 * Real.logb 2 ((L k : ℝ) + 4)) := by
            apply Real.logb_le_logb_of_le (by norm_num) hpos_c
            push_cast; exact hle1
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) + Real.logb 2 (Real.logb 2 ((L k : ℝ) + 4)) := by
            rw [Real.logb_mul (by norm_num) (ne_of_gt hpos_L4),
                show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
      _ = 2 + Real.logb 2 (Real.logb 2 ((L k : ℝ) + 4)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have htau2 := tau_ge_two k
  linarith

/-- Helper: `2^k` grows faster than `k^64` past `k = 1024`. -/
private theorem pow_two_gt_pow_64 (m : ℕ) (hm : 1024 ≤ m) : (m + 2) ^ 64 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    -- (1026)^64 < (2^11)^64 = 2^704 < 2^1024
    have h1 : 1024 + 2 < 2 ^ 11 := by norm_num
    have h2 : (1024 + 2) ^ 64 < (2 ^ 11) ^ 64 := Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : (2 ^ 11) ^ 64 = 2 ^ 704 := by rw [← pow_mul]
    have h4 : 2 ^ 704 < 2 ^ 1024 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  | succ k hk ih =>
    -- (k + 3)^64 ≤ 2 * (k + 2)^64 for k ≥ 1024 because ((k+3)/(k+2))^64 < 2
    have hstep : (k + 3) ^ 64 ≤ 2 * (k + 2) ^ 64 := by
      -- Since k ≥ 1024, 128 * (k + 2) ≥ ... actually use binomial or simple bound:
      -- (k + 3) * 100 ≤ (k + 2) * 101, and 101^64 < 2 * 100^64!
      have hratio : (k + 3) * 100 ≤ (k + 2) * 101 := by omega
      have hpow : ((k + 3) * 100) ^ 64 ≤ ((k + 2) * 101) ^ 64 :=
        Nat.pow_le_pow_left hratio 64
      rw [mul_pow, mul_pow] at hpow
      have hconst : 101 ^ 64 ≤ 2 * 100 ^ 64 := by norm_num
      have h2 : (k + 3) ^ 64 * 100 ^ 64 ≤ (2 * (k + 2) ^ 64) * 100 ^ 64 := by
        calc (k + 3) ^ 64 * 100 ^ 64
            ≤ (k + 2) ^ 64 * 101 ^ 64 := hpow
          _ ≤ (k + 2) ^ 64 * (2 * 100 ^ 64) := Nat.mul_le_mul_left _ hconst
          _ = (2 * (k + 2) ^ 64) * 100 ^ 64 := by ring
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    calc (k + 1 + 2) ^ 64 = (k + 3) ^ 64 := by ring_nf
      _ ≤ 2 * (k + 2) ^ 64 := hstep
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 2 ^ (k + 1) := by ring

/-- Bounded cutoff for the outer algorithm: `{N | N ≤ L(N)^64}` is bounded by `2^1024`. -/
theorem bounded_L64_le (N : ℕ) (hN : N ≤ (L N) ^ 64) : N ≤ 2 ^ 1024 := by
  by_contra hgt
  push Not at hgt
  -- Write k = Nat.log 2 N ≥ 1024, so 2^k ≤ N < 2^(k+1), hence N + 2 ≤ 2^(k+2), L N ≤ k + 2.
  set k := Nat.log 2 N
  have hk : 1024 ≤ k := by
    exact Nat.le_log_of_pow_le (by norm_num) hgt.le
  have hNk : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hNlt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hN2 : N + 2 ≤ 2 ^ (k + 2) := by
    have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
    have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega
  have hLN : L N ≤ k + 2 := by
    unfold L
    exact Nat.clog_le_of_le_pow hN2
  have hpow : (L N) ^ 64 ≤ (k + 2) ^ 64 := Nat.pow_le_pow_left hLN 64
  have hstrict : (k + 2) ^ 64 < 2 ^ k := pow_two_gt_pow_64 k hk
  omega

/-- Bounded cutoff for the local hierarchy: `{N | N ≤ 2 * L(N)^4}` is bounded by `2^1024`. -/
theorem bounded_L4_le (N : ℕ) (hN : N ≤ 2 * (L N) ^ 4) : N ≤ 2 ^ 1024 := by
  apply bounded_L64_le
  have hL1 : 1 ≤ L N := L_ge_one N
  by_cases hL2 : 2 ≤ L N
  · calc N ≤ 2 * (L N) ^ 4 := hN
      _ ≤ (L N) * (L N) ^ 4 := Nat.mul_le_mul_right _ hL2
      _ = (L N) ^ 5 := by ring
      _ ≤ (L N) ^ 64 := Nat.pow_le_pow_right hL1 (by norm_num)
  · have hL_eq : L N = 1 := by omega
    rw [hL_eq] at hN
    -- Wait: L N = 1 means N + 2 ≤ 2, so N = 0
    have : N + 2 ≤ 2 ^ 1 := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (N + 2)
      unfold L at hL_eq
      rw [hL_eq] at this
      exact this
    omega

/-- In the nontrivial local range `N > 2 * L(N)^4`, we have `N ≥ 32`. -/
theorem nontrivial_L4_ge_32 (N : ℕ) (hN : 2 * (L N) ^ 4 < N) : 32 ≤ N := by
  by_contra hlt
  push Not at hlt
  have hpos : 1 ≤ N := by omega
  have hL : 2 ≤ L N := L_ge_two N hpos
  have h16 : 16 ≤ (L N) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (L N) ^ 4 := Nat.pow_le_pow_left hL 4
  omega

/-- For `t ≤ 2 * (1 + N / L(N)^64)`, we have `t * (L N)^4 ≤ O(N + 1)` (actually `≤ 4 * N + 2^1026`). -/
theorem pivot_polylog_le_linear (N : ℕ) (hN : (L N) ^ 64 < N) :
    (1 + N / (L N) ^ 64) * (L N) ^ 10 ≤ 2 * N := by
  have hLpos : 1 ≤ L N := L_ge_one N
  have h10_64 : (L N) ^ 10 ≤ (L N) ^ 64 := Nat.pow_le_pow_right hLpos (by norm_num)
  have h1 : (N / (L N) ^ 64) * (L N) ^ 10 ≤ N := by
    calc (N / (L N) ^ 64) * (L N) ^ 10
        ≤ (N / (L N) ^ 64) * (L N) ^ 64 := Nat.mul_le_mul_left _ h10_64
      _ ≤ N := Nat.div_mul_le_self N ((L N) ^ 64)
  have h2 : (L N) ^ 10 ≤ N := le_trans h10_64 hN.le
  rw [Nat.add_mul, one_mul]
  omega

end SSSP.Model
