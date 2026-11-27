import SSSP.Model.OperationCounts

/-! Arithmetic counts compose through the existing implementations' recursive
folds and binary searches. These bounds count the primitive operations recorded
by the implementations; source audits check that all arithmetic is charged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Model.Comp
variable {α β : Type}

/-- Additions and comparisons are disjoint tags in the actual trace. -/
theorem additionCount_add_comparisonCount_le_cost (run : Comp α) :
    additionCount run+comparisonCount run ≤ run.cost := by
  have h : ∀ops : List Op,ops.count .realAdd+ops.count .realCompare ≤ ops.length := by
    intro ops
    induction ops with
    | nil => simp
    | cons op rest ih => cases op <;> simp_all [List.count_cons] <;> omega
  exact h run.trace

 theorem arithmeticBound_of_cost {run : Comp α} {bound : ℕ} (h : run.cost ≤ bound) :
    ArithmeticBound run bound bound :=
  ⟨(operationCount_le_cost .realAdd run).trans h,(operationCount_le_cost .realCompare run).trans h⟩

@[simp] theorem operationCount_signedAdd (op : Op) (a b : SignedReal) :
    operationCount op (signedAdd a b) = if op = .realAdd then 2 else 0 := by
  by_cases h : op = .realAdd <;>
    simp [signedAdd, operationCount_bind, operationCount_realAdd, h]

@[simp] theorem operationCount_signedLe (op : Op) (a b : SignedReal) :
    operationCount op (signedLe a b) =
      (if op = .realAdd then 2 else 0) + (if op = .realCompare then 1 else 0) := by
  by_cases ha : op = .realAdd <;> by_cases hc : op = .realCompare <;>
    simp [signedLe, operationCount_bind, operationCount_realAdd, operationCount_realLe, ha, hc]

theorem signedAdd_arithmeticBound (a b : SignedReal) : ArithmeticBound (signedAdd a b) 2 0 := by
  constructor <;> simp [additionCount, comparisonCount]

theorem signedLe_arithmeticBound (a b : SignedReal) : ArithmeticBound (signedLe a b) 2 1 := by
  constructor <;> simp [additionCount, comparisonCount]

theorem ArithmeticBound.map {run : Comp α} {a c : ℕ}
    (bound : ArithmeticBound run a c) (f : α → β) :
    ArithmeticBound (Comp.map f run) a c := by
  constructor
  · simpa only [additionCount, operationCount_map] using bound.additions_le
  · simpa only [comparisonCount, operationCount_map] using bound.comparisons_le

theorem ArithmeticBound.foldlM (step : β → α → Comp β) (a c : ℕ)
    (bound : ∀ acc value, ArithmeticBound (step acc value) a c)
    (initial : β) (values : List α) :
    ArithmeticBound (Comp.foldlM step initial values) (a*values.length) (c*values.length) := by
  induction values generalizing initial with
  | nil =>constructor <;> simp [additionCount,comparisonCount,Comp.foldlM]
  | cons value rest ih =>
    have ha := (bound initial value).additions_le
    have hc := (bound initial value).comparisons_le
    have ta := (ih (step initial value).val).additions_le
    have tc := (ih (step initial value).val).comparisons_le
    simp only [additionCount,comparisonCount] at ha hc ta tc
    rw [Comp.foldlM]
    constructor
    · simp only [additionCount,operationCount_bind,operationCount_bindProduced,operationCount_emit,
        Comp.emit_val,reduceCtorEq,↓reduceIte,Nat.zero_add,List.length_cons]
      nlinarith
    · simp only [comparisonCount,operationCount_bind,operationCount_bindProduced,operationCount_emit,
        Comp.emit_val,reduceCtorEq,↓reduceIte,Nat.zero_add,List.length_cons]
      nlinarith

/-- Binary-search control instructions perform no real arithmetic. Each search
iteration invokes the supplied comparison predicate at most once. -/
theorem ArithmeticBound.binarySearchAux (step : ℕ → Comp Bool) (a c : ℕ)
    (bound : ∀ i, ArithmeticBound (step i) a c) :
    ∀ fuel lo hi, ArithmeticBound (Comp.binarySearchAux step fuel lo hi) (fuel*a) (fuel*c) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi
    constructor <;> simp [additionCount, comparisonCount, Comp.binarySearchAux]
  | succ fuel ih =>
    intro lo hi
    have hadd := (bound ((lo+hi)/2)).additions_le
    have hcmp := (bound ((lo+hi)/2)).comparisons_le
    constructor
    · simp only [additionCount, Comp.binarySearchAux, operationCount_bind,operationCount_bindProduced,
        operationCount_emit, reduceCtorEq, ↓reduceIte, Nat.zero_add, Comp.emit_val]
      by_cases hd : hi ≤ lo
      · simp only [hd, decide_true, ↓reduceIte, operationCount_pure]; omega
      · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte,
          operationCount_bind,operationCount_bindProduced, operationCount_emit, reduceCtorEq, Nat.zero_add, Comp.emit_val]
        split_ifs with htest
        · exact (Nat.add_le_add hadd (ih lo ((lo+hi)/2)).additions_le).trans (by simp only [Nat.add_mul, Nat.one_mul]; omega)
        · exact (Nat.add_le_add hadd (ih (((lo+hi)/2)+1) hi).additions_le).trans (by simp only [Nat.add_mul, Nat.one_mul]; omega)
    · simp only [comparisonCount, Comp.binarySearchAux, operationCount_bind,operationCount_bindProduced,
        operationCount_emit, reduceCtorEq, ↓reduceIte, Nat.zero_add, Comp.emit_val]
      by_cases hd : hi ≤ lo
      · simp only [hd, decide_true, ↓reduceIte, operationCount_pure]; omega
      · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte,
          operationCount_bind,operationCount_bindProduced, operationCount_emit, reduceCtorEq, Nat.zero_add, Comp.emit_val]
        split_ifs with htest
        · exact (Nat.add_le_add hcmp (ih lo ((lo+hi)/2)).comparisons_le).trans (by simp only [Nat.add_mul, Nat.one_mul]; omega)
        · exact (Nat.add_le_add hcmp (ih (((lo+hi)/2)+1) hi).comparisons_le).trans (by simp only [Nat.add_mul, Nat.one_mul]; omega)

end SSSP.Model.Comp
