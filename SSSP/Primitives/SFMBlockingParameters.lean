import SSSP.Primitives.WordClog
import SSSP.Model.ControlPrimitives

/-! Cached nested blocking widths. Rounding the logarithmic widths up to powers
of two makes the tiny blocks nest exactly inside the outer blocks. All logs,
comparisons, shifts and subtractions below consume actual returned registers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
-- Skip optional editor premise indexing of this nested cached computation;
-- all elaboration and kernel checks remain enabled.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildSFMBlockingParameters"
namespace SSSP.Primitives
open SSSP.Model

@[inline] def maxTwoWord (value : ℕ) : Comp ℕ :=
  Comp.bind (Comp.wordLt value 2) fun small=>
  Comp.bind (Comp.branchValue small) fun chosen=>
    if chosen then Comp.wordAdd 2 0 else Comp.wordAdd value 0

theorem maxTwoWord_val (value : ℕ) : (maxTwoWord value).val=max 2 value := by
  by_cases small : value<2
  · simp only [maxTwoWord,Comp.bind_val',Comp.wordLt_val,Comp.branchValue_val,
      decide_eq_true small,ite_true,Comp.wordAdd_val,Nat.add_zero,Nat.max_eq_left (by omega : value≤2)]
  · simp only [maxTwoWord,Comp.bind_val',Comp.wordLt_val,Comp.branchValue_val,
      decide_eq_false small,Bool.false_eq_true,ite_false,Comp.wordAdd_val,Nat.add_zero,
      Nat.max_eq_right (by omega : 2≤value)]

theorem maxTwoWord_cost (value : ℕ) : (maxTwoWord value).cost=3 := by
  simp only [maxTwoWord,Comp.bind_cost',Comp.wordLt_cost,Comp.branchValue_cost]
  split <;> simp only [Comp.wordAdd_cost]

attribute [local irreducible] wordClog maxTwoWord

structure SFMBlockingParameters (k : ℕ) where
  outerLog : ℕ
  outerInput : ℕ
  outerExponent : ℕ
  outerSize : ℕ
  innerLog : ℕ
  innerInput : ℕ
  innerExponent : ℕ
  innerSize : ℕ
  ratioExponent : ℕ
  ratio : ℕ
  outerLog_eq : outerLog=Nat.clog 2 (k+1)
  outerInput_eq : outerInput=max 2 outerLog
  outerExponent_eq : outerExponent=Nat.clog 2 outerInput
  outerSize_eq : outerSize=2^outerExponent
  innerLog_eq : innerLog=Nat.clog 2 (outerSize+1)
  innerInput_eq : innerInput=max 2 innerLog
  innerExponent_eq : innerExponent=Nat.clog 2 innerInput
  innerSize_eq : innerSize=2^innerExponent
  ratioExponent_eq : ratioExponent=outerExponent-innerExponent
  ratio_eq : ratio=2^ratioExponent

set_option cleanup.letToHave false in
noncomputable def buildSFMBlockingParameters (k : ℕ) : Comp (SFMBlockingParameters k) := by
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
  exact {
    val := {
      outerLog := outerLog.val
      outerInput := outerInput.val
      outerExponent := outerExponent.val
      outerSize := outerSize.val
      innerLog := innerLog.val
      innerInput := innerInput.val
      innerExponent := innerExponent.val
      innerSize := innerSize.val
      ratioExponent := ratioExponent.val
      ratio := ratio.val
      outerLog_eq := by simp only [outerLog,Comp.invoke_val,wordClog_correct,next,Comp.wordAdd_val]
      outerInput_eq := maxTwoWord_val _
      outerExponent_eq := wordClog_correct _
      outerSize_eq := Nat.one_shiftLeft _
      innerLog_eq := by simp only [innerLog,Comp.invoke_val,wordClog_correct,nextOuter,Comp.wordAdd_val]
      innerInput_eq := maxTwoWord_val _
      innerExponent_eq := wordClog_correct _
      innerSize_eq := Nat.one_shiftLeft _
      ratioExponent_eq := rfl
      ratio_eq := Nat.one_shiftLeft _ }
    trace := next.trace++outerLog.trace++outerInput.trace++outerExponent.trace++outerSize.trace++
      nextOuter.trace++innerLog.trace++innerInput.trace++innerExponent.trace++innerSize.trace++
      ratioExponent.trace++ratio.trace }

end SSSP.Primitives
