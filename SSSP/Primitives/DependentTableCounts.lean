import SSSP.Primitives.DependentTableValues
import SSSP.Model.OperationCounts

/-! Per-operation accounting for the actual dependent-cache population loop. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

theorem populateDependentTable_operationCount {b : ℕ} {β : Fin b → Type}
    (build : (B : Fin b) → Comp (β B)) (todo : List (Fin b))
    (cache : DependentTableStore β) (op : Op) (hwrite : op ≠ .arrayWrite) :
    Comp.operationCount op (populateDependentTable build todo cache) =
      (todo.map fun B => Comp.operationCount op (build B)).sum := by
  induction todo generalizing cache with
  | nil => rfl
  | cons B rest ih =>
    simp only [populateDependentTable, Comp.operationCount_bind, Comp.operationCount_emit,
      hwrite, ite_false, Nat.zero_add, ih, List.map_cons, List.sum_cons]

theorem buildDependentTable_operationCount {b : ℕ} {β : Fin b → Type}
    (build : (B : Fin b) → Comp (β B)) (op : Op) (hwrite : op ≠ .arrayWrite) :
    Comp.operationCount op (buildDependentTable build) =
      ((List.finRange b).map fun B => Comp.operationCount op (build B)).sum := by
  unfold buildDependentTable
  change (List.count op (List.replicate b .arrayWrite ++ _)) = _
  rw [List.count_append, List.count_replicate]
  simp only [beq_iff_eq, Ne.symm hwrite, ite_false, Nat.zero_add]
  exact populateDependentTable_operationCount build _ _ op hwrite

theorem buildDependentTable_arithmeticBound {b : ℕ} {β : Fin b → Type}
    (build : (B : Fin b) → Comp (β B)) (a c : ℕ)
    (hbuild : ∀ B, Comp.ArithmeticBound (build B) a c) :
    Comp.ArithmeticBound (buildDependentTable build) (a*b) (c*b) := by
  have hadd : ∀ todo : List (Fin b),
      (todo.map fun B => (build B).additionCount).sum ≤ a*todo.length := by
    intro todo
    induction todo with
    | nil => rfl
    | cons B rest ih =>
      have hh := (hbuild B).additions_le
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  have hcmp : ∀ todo : List (Fin b),
      (todo.map fun B => (build B).comparisonCount).sum ≤ c*todo.length := by
    intro todo
    induction todo with
    | nil => rfl
    | cons B rest ih =>
      have hh := (hbuild B).comparisons_le
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  constructor
  · rw [Comp.additionCount, buildDependentTable_operationCount build .realAdd (by decide)]
    simpa only [List.length_finRange, Comp.additionCount] using hadd (List.finRange b)
  · rw [Comp.comparisonCount, buildDependentTable_operationCount build .realCompare (by decide)]
    simpa only [List.length_finRange, Comp.comparisonCount] using hcmp (List.finRange b)

end SSSP.Primitives
