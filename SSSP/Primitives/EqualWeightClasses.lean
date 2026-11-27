import SSSP.Model.CostModel

/-! Consecutive equal weights receive the same integer class. Sorting a small
stream is separate; advancing this class counter performs one real comparison. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def nextEqualWeightClass (current : ℕ) (previous : Option ℝ) (weight : ℝ) : Comp ℕ :=
  Comp.bind (Comp.emit .branch previous) fun previous =>
    match previous with
    | none => Comp.pure current
    | some old =>
        Comp.bind (Comp.realLt old weight) fun strict =>
        Comp.bind (Comp.emit .branch strict) fun increase =>
          if increase then Comp.emit .wordAdd (current+1) else Comp.pure current

@[simp] theorem nextEqualWeightClass_val (current : ℕ) (previous : Option ℝ) (weight : ℝ) :
    (nextEqualWeightClass current previous weight).val =
      match previous with
      | none => current
      | some old => if old < weight then current+1 else current := by
  cases previous with
  | none => rfl
  | some old =>
      by_cases h : old < weight <;>
        simp [nextEqualWeightClass,Comp.bind_val',Comp.emit_val,Comp.realLt,h]

 theorem nextEqualWeightClass_bound (current : ℕ) (previous : Option ℝ) (weight : ℝ) :
    current ≤ (nextEqualWeightClass current previous weight).val ∧
      (nextEqualWeightClass current previous weight).val ≤ current+1 := by
  rw [nextEqualWeightClass_val]
  cases previous with
  | none => change current ≤ current ∧ current ≤ current+1;omega
  | some old =>
      change current ≤ (if old < weight then current+1 else current) ∧
        (if old < weight then current+1 else current) ≤ current+1
      split_ifs <;> omega

@[simp] theorem nextEqualWeightClass_tie (current : ℕ) (weight : ℝ) :
    (nextEqualWeightClass current (some weight) weight).val = current := by
  simp [nextEqualWeightClass_val]

 theorem nextEqualWeightClass_cost (current : ℕ) (previous : Option ℝ) (weight : ℝ) :
    (nextEqualWeightClass current previous weight).cost ≤ 4 := by
  cases previous with
  | none => simp [nextEqualWeightClass,Comp.bind_cost',Comp.emit_cost,Comp.pure_cost]
  | some old =>
      by_cases h : old < weight <;>
        simp [nextEqualWeightClass,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realLt,Comp.pure_cost,h]

end SSSP.Primitives
