import SSSP.Primitives.RegisterKeyColumns
import SSSP.Primitives.RetainedScalarArray
import SSSP.Model.ControlPrimitives

/-! Four-column key accesses. Field loads/stores and their computed addresses
are accounted for separately. Only finite keys load the two real payload cells.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RegisterKeyColumns
open SSSP.Model

noncomputable def read {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (columns : RegisterKeyColumns capacity slots k live)
    (i : Fin slots) : Comp (RegisterKeyEntry k) :=
  (Comp.invoke fun _ => readRetainedScalar columns.finite columns.finite_owned i).bindCertified fun finite _ =>
  (Comp.invoke fun _ => readRetainedScalar columns.index columns.index_owned i).bindCertified fun number hnumber =>
    have hn : number = columns.index.cells[i.val]'(by rw [columns.index.size_eq]; exact i.isLt) :=
      hnumber.trans (readRetainedScalar_val columns.index columns.index_owned i)
    have hbound : number < k := by rw [hn]; exact columns.index_bound i.val i.isLt
    Comp.bind (Comp.branchValue finite) fun finite =>
      if finite then
        Comp.bind (Comp.invoke fun _ => readRetainedScalar columns.positive columns.positive_owned i) fun positive =>
        Comp.bind (Comp.invoke fun _ => readRetainedScalar columns.negative columns.negative_owned i) fun negative =>
          Comp.pure ⟨some (positive, negative), ⟨number, hbound⟩⟩
      else Comp.pure ⟨none, ⟨number, hbound⟩⟩

theorem read_val {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (columns : RegisterKeyColumns capacity slots k live) (i : Fin slots) :
    (read columns i).val = columns.entry i := by
  cases hflag : columns.finite.cells[i.val]'(by rw [columns.finite.size_eq]; exact i.isLt) <;>
    simp [read, entry, Comp.bindCertified_val, Comp.invoke_val,
      readRetainedScalar_val, hflag]

theorem read_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (columns : RegisterKeyColumns capacity slots k live) (i : Fin slots) :
    (read columns i).cost ≤ 21 := by
  simp only [read, Comp.bindCertified_cost, Comp.invoke_cost, readRetainedScalar_cost,
    Comp.bind_cost', Comp.branchValue_cost, Comp.branchValue_val, Comp.invoke_val,
    readRetainedScalar_val]
  split_ifs <;>
    simp only [Comp.bind_cost', Comp.invoke_cost, readRetainedScalar_cost, Comp.pure_cost] <;>
    omega

/-- Store all four scalar columns. Infinity explicitly clears its unused real
cells using one shared generated zero, instead of leaving unread cells behind.
The input payload is a register tuple, not an allocated one-cell record. -/
noncomputable def write {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (columns : RegisterKeyColumns capacity slots k live)
    (i : Fin slots) (key : RegisterKeyEntry k) : Comp (RegisterKeyColumns capacity slots k live) := by
  let branch := Comp.branchValue key.value
  let payload : Comp (Bool × ℝ × ℝ) :=
    match branch.val with
    | none => Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero => Comp.pure (false, zero, zero)
    | some pair => Comp.pure (true, pair.1, pair.2)
  let tags := Comp.invoke fun _ => writeRetainedScalar columns.finite columns.finite_owned i payload.val.1
  let positive := Comp.invoke fun _ => writeRetainedScalar columns.positive columns.positive_owned i payload.val.2.1
  let negative := Comp.invoke fun _ => writeRetainedScalar columns.negative columns.negative_owned i payload.val.2.2
  let indices := Comp.invoke fun _ => writeRetainedScalar columns.index columns.index_owned i key.idx.val
  have hindices : indices.val.cells = columns.index.cells.set i.val key.idx.val
      (by rw [columns.index.size_eq]; exact i.isLt) :=
    writeRetainedScalar_cells columns.index columns.index_owned i key.idx.val
  have hall : ∀ j (hj : j < indices.val.cells.size), indices.val.cells[j]'hj < k := by
    rw [hindices]
    intro j hj
    by_cases he : i.val = j
    · simpa only [Array.getElem_set, he, ite_true] using key.idx.isLt
    · simp only [Array.getElem_set, he, ite_false]
      exact columns.index_bound j (by simpa only [Array.size_set, columns.index.size_eq] using hj)
  exact {
    val := {
      finite := tags.val
      positive := positive.val
      negative := negative.val
      index := indices.val
      finite_owned := writeRetainedScalar_owned columns.finite columns.finite_owned i payload.val.1
      positive_owned := writeRetainedScalar_owned columns.positive columns.positive_owned i payload.val.2.1
      negative_owned := writeRetainedScalar_owned columns.negative columns.negative_owned i payload.val.2.2
      index_owned := writeRetainedScalar_owned columns.index columns.index_owned i key.idx.val
      disjoint := by
        simpa only [tags, positive, negative, indices, Comp.invoke_val, writeRetainedScalar_span]
          using columns.disjoint
      index_bound := fun j hj => hall j (by rw [indices.val.size_eq]; exact hj) }
    trace := branch.trace ++ payload.trace ++ tags.trace ++ positive.trace ++
      negative.trace ++ indices.trace }

theorem write_same {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (columns : RegisterKeyColumns capacity slots k live)
    (i : Fin slots) (key : RegisterKeyEntry k) :
    (write columns i key).val.entry i = key := by
  cases key with
  | mk value idx =>
    cases value <;>
      simp only [write, Comp.branchValue_val, Comp.bind_val', Comp.emit_val,
        Comp.pure_val, Comp.invoke_val, writeRetainedScalar_cells, entry,
        Array.getElem_set_self, Bool.false_eq_true, ite_false, ite_true]
    all_goals rfl

theorem write_other {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (columns : RegisterKeyColumns capacity slots k live)
    (i j : Fin slots) (key : RegisterKeyEntry k) (hne : i ≠ j) :
    (write columns i key).val.entry j = columns.entry j := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  cases key with
  | mk value idx =>
    cases value <;>
      simp only [write, Comp.branchValue_val, Comp.bind_val', Comp.emit_val,
        Comp.pure_val, Comp.invoke_val, writeRetainedScalar_cells, entry,
        Array.getElem_set, hv, ite_false]
    all_goals rfl

theorem write_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (columns : RegisterKeyColumns capacity slots k live)
    (i : Fin slots) (key : RegisterKeyEntry k) : (write columns i key).cost ≤ 22 := by
  cases hv : key.value <;>
    simp only [write, Comp.branchValue_val, hv, Comp.cost, List.length_append]
  all_goals
    change 1 + _ + (Comp.invoke _).cost + (Comp.invoke _).cost +
      (Comp.invoke _).cost + (Comp.invoke _).cost ≤ _
    simp only [Comp.invoke_cost, writeRetainedScalar_cost]
    simp only [Comp.bind, Comp.pure, Comp.emit, List.length_append,
      List.length_cons, List.length_nil]
    omega

@[simp] theorem write_finite_span {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (i : Fin slots) (key : RegisterKeyEntry k) :
    (write columns i key).val.finite.span = columns.finite.span := rfl

@[simp] theorem write_positive_span {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (i : Fin slots) (key : RegisterKeyEntry k) :
    (write columns i key).val.positive.span = columns.positive.span := rfl

@[simp] theorem write_negative_span {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (i : Fin slots) (key : RegisterKeyEntry k) :
    (write columns i key).val.negative.span = columns.negative.span := rfl

@[simp] theorem write_index_span {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (i : Fin slots) (key : RegisterKeyEntry k) :
    (write columns i key).val.index.span = columns.index.span := rfl

end SSSP.Primitives.RegisterKeyColumns
