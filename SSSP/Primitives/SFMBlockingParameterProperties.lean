import SSSP.Primitives.SFMBlockingParameters

/-! Mathematical nesting and word-size bounds for the returned blocking cache.
Powers and quotients in these propositions are never evaluated by execution. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace SFMBlockingParameters

theorem positive {k : ℕ} (parameters : SFMBlockingParameters k) :
    1≤parameters.outerSize ∧ 1≤parameters.innerSize ∧ 1≤parameters.ratio := by
  have a := Nat.two_pow_pos parameters.outerExponent
  have b := Nat.two_pow_pos parameters.innerExponent
  have c := Nat.two_pow_pos parameters.ratioExponent
  rw [parameters.outerSize_eq,parameters.innerSize_eq,parameters.ratio_eq]
  omega

theorem nested {k : ℕ} (parameters : SFMBlockingParameters k) :
    parameters.innerExponent≤parameters.outerExponent ∧
    parameters.outerSize=parameters.innerSize*parameters.ratio := by
  have inputLarge : 2≤parameters.outerInput := by
    rw [parameters.outerInput_eq]
    exact Nat.le_max_left _ _
  have outerPositive : 0<parameters.outerExponent := by
    rw [parameters.outerExponent_eq]
    exact Nat.clog_pos (by decide) (by omega)
  have innerLogBound : parameters.innerLog≤parameters.outerExponent+1 := by
    rw [parameters.innerLog_eq,parameters.outerSize_eq]
    apply Nat.clog_le_of_le_pow
    have positive := Nat.two_pow_pos parameters.outerExponent
    rw [pow_succ]
    omega
  have innerInputBound : parameters.innerInput≤parameters.outerExponent+1 := by
    rw [parameters.innerInput_eq]
    exact max_le (by omega) innerLogBound
  have selfPow : parameters.outerExponent<2^parameters.outerExponent := Nat.lt_pow_self (by decide)
  have exponents : parameters.innerExponent≤parameters.outerExponent := by
    rw [parameters.innerExponent_eq]
    exact Nat.clog_le_of_le_pow (by omega : parameters.innerInput≤2^parameters.outerExponent)
  refine ⟨exponents,?_⟩
  rw [parameters.outerSize_eq,parameters.innerSize_eq,parameters.ratio_eq,parameters.ratioExponent_eq,←pow_add]
  congr 1
  omega

theorem width_bound {k : ℕ} (parameters : SFMBlockingParameters k) :
    parameters.outerSize≤2*(parameters.outerInput+1) ∧
    parameters.innerSize≤parameters.outerSize ∧ parameters.ratio≤parameters.outerSize := by
  have outer := wordClog_power_bound parameters.outerInput
  rw [←parameters.outerExponent_eq,←parameters.outerSize_eq] at outer
  have relation := parameters.nested.2
  have hp := parameters.positive
  constructor
  · exact outer
  · constructor <;> nlinarith

end SFMBlockingParameters
end SSSP.Primitives
