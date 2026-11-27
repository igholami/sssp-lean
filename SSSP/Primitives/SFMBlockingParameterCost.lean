import SSSP.Primitives.SFMBlockingParameterProperties

/-! Actual cost of the once-computed nested blocking cache. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] wordClog maxTwoWord

theorem buildSFMBlockingParameters_cost_stages (k : ℕ) :
    let parameters := (buildSFMBlockingParameters k).val
    (buildSFMBlockingParameters k).cost=(wordClog (k+1)).cost+
      (wordClog parameters.outerInput).cost+(wordClog (parameters.outerSize+1)).cost+
      (wordClog parameters.innerInput).cost+18 := by
  let next := Comp.wordAdd k 1
  let outerLog := Comp.invoke fun _=>wordClog next.val
  let outerInput := Comp.invoke fun _=>maxTwoWord outerLog.val
  let outerExponent := Comp.invoke fun _=>wordClog outerInput.val
  let outerSize := Comp.emit .wordShift (1 <<< outerExponent.val)
  let nextOuter := Comp.wordAdd outerSize.val 1
  let innerLog := Comp.invoke fun _=>wordClog nextOuter.val
  let innerInput := Comp.invoke fun _=>maxTwoWord innerLog.val
  let innerExponent := Comp.invoke fun _=>wordClog innerInput.val
  let innerSize := Comp.emit .wordShift (1 <<< innerExponent.val)
  let ratioExponent := Comp.wordSub outerExponent.val innerExponent.val
  let ratio := Comp.emit .wordShift (1 <<< ratioExponent.val)
  change (next.trace++outerLog.trace++outerInput.trace++outerExponent.trace++outerSize.trace++
    nextOuter.trace++innerLog.trace++innerInput.trace++innerExponent.trace++innerSize.trace++
    ratioExponent.trace++ratio.trace).length=(wordClog (k+1)).cost+
      (wordClog outerInput.val).cost+(wordClog nextOuter.val).cost+(wordClog innerInput.val).cost+18
  simp only [List.length_append]
  change next.cost+outerLog.cost+outerInput.cost+outerExponent.cost+outerSize.cost+
    nextOuter.cost+innerLog.cost+innerInput.cost+innerExponent.cost+innerSize.cost+
    ratioExponent.cost+ratio.cost=_
  simp only [next,outerLog,outerInput,outerExponent,outerSize,nextOuter,innerLog,innerInput,
    innerExponent,innerSize,ratioExponent,ratio,Comp.invoke_cost,Comp.wordAdd_cost,
    Comp.wordSub_cost,Comp.emit_cost,maxTwoWord_cost]
  change 1+(1+(wordClog (k+1)).cost)+(1+3)+(1+(wordClog _).cost)+1+1+
    (1+(wordClog _).cost)+(1+3)+(1+(wordClog _).cost)+1+1+1=_
  omega

private theorem clog_le_value (n : ℕ) : Nat.clog 2 n≤n :=
  Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_pow_self (by decide)))

theorem buildSFMBlockingParameters_cost (k : ℕ) :
    (buildSFMBlockingParameters k).cost≤300*(k+1) := by
  let parameters := (buildSFMBlockingParameters k).val
  have a := wordClog_cost (k+1)
  have b := wordClog_cost parameters.outerInput
  have c := wordClog_cost (parameters.outerSize+1)
  have d := wordClog_cost parameters.innerInput
  rw [←parameters.outerLog_eq] at a
  rw [←parameters.outerExponent_eq] at b
  rw [←parameters.innerLog_eq] at c
  rw [←parameters.innerExponent_eq] at d
  have al : parameters.outerLog≤k+1 := by rw [parameters.outerLog_eq];exact clog_le_value _
  have ai : parameters.outerInput≤parameters.outerLog+2 := by rw [parameters.outerInput_eq];omega
  have ae : parameters.outerExponent≤parameters.outerInput := by rw [parameters.outerExponent_eq];exact clog_le_value _
  have aw := parameters.width_bound.1
  have bl : parameters.innerLog≤parameters.outerSize+1 := by rw [parameters.innerLog_eq];exact clog_le_value _
  have bi : parameters.innerInput≤parameters.innerLog+2 := by rw [parameters.innerInput_eq];omega
  have be : parameters.innerExponent≤parameters.innerInput := by rw [parameters.innerExponent_eq];exact clog_le_value _
  have stages := buildSFMBlockingParameters_cost_stages k
  change (buildSFMBlockingParameters k).cost=(wordClog (k+1)).cost+
    (wordClog parameters.outerInput).cost+(wordClog (parameters.outerSize+1)).cost+
    (wordClog parameters.innerInput).cost+18 at stages
  omega

end SSSP.Primitives
