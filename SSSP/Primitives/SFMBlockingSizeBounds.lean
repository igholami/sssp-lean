import SSSP.Primitives.SFMBlockingParameterProperties
import SSSP.Primitives.RetainedBlockRouting

/-! Structural bounds for the actual cached widths/counts. All divisions,
powers and products in this file occur in erased mathematical statements. -/
set_option autoImplicit false
namespace SSSP.Primitives

private theorem roundedPow_le_twice {n : ℕ} (positive : 0 < n) :
    2 ^ Nat.clog 2 n ≤ 2*n := by
  by_cases small : n ≤ 1
  · have eq : n=1 := by omega
    subst n
    norm_num
  · have predecessor := Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega : 1<n)
    simp only [Nat.pred_eq_sub_one] at predecessor
    have exponent := Nat.clog_pos (by decide : 1<2) (by omega : 1<n)
    have split : Nat.clog 2 n=(Nat.clog 2 n-1)+1 := by omega
    rw [split,pow_succ]
    omega

namespace SFMBlockingParameters

theorem outer_le_twice {n : ℕ} (parameters : SFMBlockingParameters n) (positive : 0<n) :
    parameters.outerSize ≤ 2*n := by
  by_cases small : n=1
  · have log : parameters.outerLog=1 := by rw [parameters.outerLog_eq,small];norm_num
    have input : parameters.outerInput=2 := by rw [parameters.outerInput_eq,log];norm_num
    rw [parameters.outerSize_eq,parameters.outerExponent_eq,input,small]
    norm_num
  · have logBound : parameters.outerLog≤n := by
      rw [parameters.outerLog_eq]
      apply Nat.clog_le_of_le_pow
      have hp : n<2^n := Nat.lt_pow_self (by decide)
      omega
    have inputBound : parameters.outerInput≤n := by rw [parameters.outerInput_eq];omega
    have rounded := roundedPow_le_twice (show 0<parameters.outerInput from by
      have h:=parameters.positive
      rw [parameters.outerInput_eq]
      omega)
    rw [←parameters.outerExponent_eq,←parameters.outerSize_eq] at rounded
    omega

theorem inner_le_twice {n : ℕ} (parameters : SFMBlockingParameters n) (positive : 0<n) :
    parameters.innerSize ≤ 2*n := (parameters.width_bound.2.1).trans (parameters.outer_le_twice positive)

end SFMBlockingParameters

namespace RetainedBlockRouting

theorem count_cover {capacity n B : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (routing : RetainedBlockRouting n B before live)
    (positive : 1≤B) : n ≤ routing.count*B := by
  rw [routing.count_eq]
  have decomposition := Nat.mod_add_div n B
  have remainder := Nat.mod_lt n (by omega : 0<B)
  have ceil := blockRoutingCeil_eq B (n/B) (n%B) n positive
    (by nlinarith) remainder
  rw [← ceil]
  split_ifs <;> nlinarith

theorem count_le {capacity n B : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (routing : RetainedBlockRouting n B before live)
    (positive : 1≤B) : routing.count≤n := by
  rw [routing.count_eq]
  have decomposition := Nat.mod_add_div n B
  have remainder := Nat.mod_lt n (by omega : 0<B)
  have ceil := blockRoutingCeil_eq B (n/B) (n%B) n positive
    (by nlinarith) remainder
  rw [← ceil]
  have productLower : n/B ≤ B*(n/B) := by nlinarith [Nat.zero_le (n/B)]
  split_ifs with zero
  · nlinarith
  · have remPositive : 1≤n%B := by omega
    nlinarith

end RetainedBlockRouting
end SSSP.Primitives
