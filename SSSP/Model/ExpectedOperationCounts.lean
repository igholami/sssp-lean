import SSSP.Model.AlgorithmOperationCounts

/-! Expected additions and comparisons count the actual terminating traces. -/
set_option autoImplicit false
namespace SSSP.Model.LVComp
variable {α : Type}

noncomputable def expectedOperationCount (op : Op) (run : LVComp α) : ENNReal :=
  ∑' c : Comp α,run c*(Comp.operationCount op c : ENNReal)

noncomputable abbrev expectedAdditionCount (run : LVComp α) : ENNReal :=
  expectedOperationCount .realAdd run

noncomputable abbrev expectedComparisonCount (run : LVComp α) : ENNReal :=
  expectedOperationCount .realCompare run

theorem expectedOperationCount_le_cost (op : Op) (run : LVComp α) :
    expectedOperationCount op run≤expectedCost run := by
  apply ENNReal.tsum_le_tsum
  intro c
  apply mul_le_mul_of_nonneg_left ?_ zero_le
  exact_mod_cast Comp.operationCount_le_cost op c

theorem expectedAdditionCount_add_expectedComparisonCount_le_cost (run : LVComp α) :
    expectedAdditionCount run+expectedComparisonCount run≤expectedCost run := by
  change (∑' c : Comp α,run c*(Comp.additionCount c : ENNReal))+
    (∑' c : Comp α,run c*(Comp.comparisonCount c : ENNReal))≤_
  rw [←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro c
  rw [←mul_add,←Nat.cast_add]
  apply mul_le_mul_of_nonneg_left ?_ zero_le
  exact_mod_cast Comp.additionCount_add_comparisonCount_le_cost c
end SSSP.Model.LVComp
