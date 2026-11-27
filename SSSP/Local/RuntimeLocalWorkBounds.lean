import SSSP.Local.LocalLogBounds
import SSSP.Model.TauScaling
import SSSP.Primitives.UnionFind

/-! Size arithmetic for the recorded local reconstruction traces. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

theorem localGlobalWork_le (n N B A C K q : ℕ) (hn : 1≤n)
    (hN : N≤4*n) (hB : B≤N) (hA : A≤n) (hC : C≤n) (hK : K≤216*n) :
    ((6*n+7*B+(123+64*q)*N+(672+32*q)*C+7*A+2*K+119*(2*N+C)+
      3*(N+A)*ufB1 (N+A)+40*(N+A)+1+33000*(3*N+A+C+1)+
      1061*N+192*A+192*C+6 : ℕ) : ℝ)≤
      (510000+288*(q : ℝ))*(n : ℝ)+300*(n : ℝ)*tau n := by
  have hsum : N+A≤5*n := by omega
  have hu := ufB1_le_ten_tau (N+A)
  have ht := (tau_mono hsum).trans (tau_mul_le_twice 5 n (by decide))
  have hu' : (ufB1 (N+A) : ℝ)≤20*tau n := by linarith
  have hsumR : ((N+A : ℕ) : ℝ)≤5*(n : ℝ) := by exact_mod_cast hsum
  have htpos := tau_pos n
  have huf : (3*(N+A)*ufB1 (N+A) : ℝ)≤300*(n : ℝ)*tau n := by
    have h1 := mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ)≤3*(N+A))
    have h2 := mul_le_mul_of_nonneg_right hsumR (by positivity : (0 : ℝ)≤60*tau n)
    push_cast at h1 h2 ⊢
    nlinarith
  have hNR : (N : ℝ)≤4*(n : ℝ) := by exact_mod_cast hN
  have hBR : (B : ℝ)≤(N : ℝ) := by exact_mod_cast hB
  have hAR : (A : ℝ)≤(n : ℝ) := by exact_mod_cast hA
  have hCR : (C : ℝ)≤(n : ℝ) := by exact_mod_cast hC
  have hKR : (K : ℝ)≤216*(n : ℝ) := by exact_mod_cast hK
  have hnR : (1 : ℝ)≤n := by exact_mod_cast hn
  have hqN := mul_le_mul_of_nonneg_left hNR (Nat.cast_nonneg q : (0 : ℝ)≤ _)
  have hqC := mul_le_mul_of_nonneg_left hCR (Nat.cast_nonneg q : (0 : ℝ)≤ _)
  push_cast at huf hqN hqC ⊢
  nlinarith

theorem clog_narrow_local_le (n : ℕ) :
    Nat.clog 2 (26*L n+2)+1≤6+Nat.clog 2 (L n+2) := by
  have h := Nat.le_pow_clog (by decide : 1<2) (L n+2)
  have hh : 26*L n+2≤2^(Nat.clog 2 (L n+2)+5) := by
    rw [pow_add]
    norm_num
    omega
  have hc := Nat.clog_le_of_le_pow hh
  omega

theorem clog_two_le_self (k : ℕ) : Nat.clog 2 k≤k := by
  have hp : ∀j : ℕ,j+1≤2^j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      nlinarith
  exact Nat.clog_le_of_le_pow (by have h := hp k;omega)
end SSSP.Local
