import SSSP.Primitives.RegisterSFMState
import SSSP.Primitives.RegisterKeyAccess
import SSSP.Primitives.RegisterKeyOperations

/-! Constant-time operations of the physical registered dyadic backend.
All pointers are bounded retained words; all minima are retained scalar key
columns. No node choice, key decoding, interval scan, or layout construction
occurs in these operations.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

namespace SFMHandleColumn

/-- Specification view of one stored handle, not an executed lookup. -/
def view {capacity length limit : ℕ} {live : List (ScalarSpan capacity)} (column : SFMHandleColumn capacity length limit live) (i : Fin length) :
    Fin limit := ⟨column.table.cells[i.val]'(by rw [column.table.size_eq]; exact i.isLt), column.valid i.val i.isLt⟩

@[inline] def read {capacity length limit : ℕ} {live : List (ScalarSpan capacity)} (column : SFMHandleColumn capacity length limit live)
    (i : Fin length) : Comp (Fin limit) :=
  (readRetainedScalar column.table column.owned i).bindCertified fun number hnumber =>
    have he : number = column.table.cells[i.val]'(by rw [column.table.size_eq]; exact i.isLt) :=
      hnumber.trans (readRetainedScalar_val column.table column.owned i)
    Comp.pure ⟨number, by rw [he]; exact column.valid i.val i.isLt⟩

@[simp] theorem read_val {capacity length limit : ℕ} {live : List (ScalarSpan capacity)} (column : SFMHandleColumn capacity length limit live)
    (i : Fin length) : (read column i).val = column.view i := by
  apply Fin.ext
  simp [read, view, Comp.bindCertified_val, readRetainedScalar_val]

@[simp] theorem read_cost {capacity length limit : ℕ} {live : List (ScalarSpan capacity)} (column : SFMHandleColumn capacity length limit live)
    (i : Fin length) : (read column i).cost = 4 := by
  simp only [read, Comp.bindCertified_cost, readRetainedScalar_cost, Comp.pure_cost,
    Nat.add_zero]

@[inline] def write {capacity length limit : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity length limit live) (i : Fin length) (value : Fin limit) :
    Comp (SFMHandleColumn capacity length limit live) :=
  (writeRetainedScalar column.table column.owned i value.val).bindCertified fun table htable =>
    have hc : table.cells = column.table.cells.set i.val value.val
        (by rw [column.table.size_eq]; exact i.isLt) :=
      (congrArg (fun table : RetainedScalarArray capacity ℕ length => table.cells) htable).trans
        (writeRetainedScalar_cells column.table column.owned i value.val)
    have hv : ∀ j (hj : j < table.cells.size), table.cells[j]'hj < limit := by
      rw [hc]
      intro j hj
      by_cases he : i.val = j
      · simpa only [Array.getElem_set, he, ite_true] using value.isLt
      · simp only [Array.getElem_set, he, ite_false]
        exact column.valid j (by simpa only [Array.size_set, column.table.size_eq] using hj)
    Comp.pure {
      table := table
      owned := by rw [htable]; exact writeRetainedScalar_owned column.table column.owned i value.val
      valid := fun j hj => hv j (by rw [table.size_eq]; exact hj) }

@[simp] theorem write_span {capacity length limit : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity length limit live) (i : Fin length) (value : Fin limit) :
    (write column i value).val.table.span = column.table.span := rfl

@[simp] theorem write_cost {capacity length limit : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity length limit live) (i : Fin length) (value : Fin limit) :
    (write column i value).cost = 4 := by
  simp only [write, Comp.bindCertified_cost, writeRetainedScalar_cost,
    Comp.pure_cost, Nat.add_zero]

theorem write_same {capacity length limit : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity length limit live) (i : Fin length) (value : Fin limit) :
    (write column i value).val.view i = value := by
  apply Fin.ext
  simp only [write, Comp.bindCertified_val, Comp.pure_val, view,
    writeRetainedScalar_cells, Array.getElem_set_self]

theorem write_other {capacity length limit : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity length limit live) (i j : Fin length) (value : Fin limit)
    (hne : i ≠ j) : (write column i value).val.view j = column.view j := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  apply Fin.ext
  simp only [write, Comp.bindCertified_val, Comp.pure_val, view,
    writeRetainedScalar_cells, Array.getElem_set, hv, ite_false]

end SFMHandleColumn

private theorem bindBound {α β : Type} (first : Comp α) (next : α → Comp β)
    (a b : ℕ) (ha : first.cost ≤ a) (hb : ∀ value, (next value).cost ≤ b) :
    (Comp.bind first next).cost ≤ a + b := by
  rw [Comp.bind_cost']
  exact Nat.add_le_add ha (hb first.val)

private theorem bindCertifiedBound {α β : Type} (first : Comp α)
    (next : (value : α) → value = first.val → Comp β) (a b : ℕ)
    (ha : first.cost ≤ a) (hb : ∀ value equality, (next value equality).cost ≤ b) :
    (Comp.bindCertified first next).cost ≤ a + b := by
  rw [Comp.bindCertified_cost]
  exact Nat.add_le_add ha (hb first.val rfl)

namespace RegisterDyadicState

noncomputable def descId {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live) (i : Fin slots) : Comp (Fin slots) :=
  Comp.bind (Comp.invoke fun _ => state.nodeOf.read i) fun node =>
    Comp.invoke fun _ => state.nodeOwner.read node

noncomputable def findMin {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live) (i : Fin slots) :
    Comp (RegisterKeyEntry k) :=
  Comp.bind (Comp.invoke fun _ => state.nodeOf.read i) fun node =>
  Comp.bind (Comp.invoke fun _ => state.nodeOwner.read node) fun owner =>
    Comp.invoke fun _ => state.descriptorMinimum.read owner

theorem descId_val {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live) (i : Fin slots) :
    (descId state i).val = state.nodeOwner.view (state.nodeOf.view i) := by
  simp only [descId, Comp.bind_val', Comp.invoke_val, SFMHandleColumn.read_val]

theorem descId_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live) (i : Fin slots) :
    (descId state i).cost = 10 := by
  simp only [descId, Comp.bind_cost', Comp.invoke_cost, SFMHandleColumn.read_cost]

theorem findMin_val {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live) (i : Fin slots) :
    (findMin state i).val = state.descriptorMinimum.entry
      (state.nodeOwner.view (state.nodeOf.view i)) := by
  simp only [findMin, Comp.bind_val', Comp.invoke_val, SFMHandleColumn.read_val,
    RegisterKeyColumns.read_val]

theorem findMin_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live) (i : Fin slots) :
    (findMin state i).cost ≤ 32 := by
  refine bindBound _ _ 5 27 (by simp) (fun node => ?_)
  refine bindBound _ _ 5 22 (by simp) (fun owner => ?_)
  have h := RegisterKeyColumns.read_cost state.descriptorMinimum owner
  simpa only [Comp.invoke_cost] using Nat.add_le_add_left h 1

/-- Decrease the actual key, its maximal-node minimum and its descriptor
minimum. Routing columns are unchanged. Every affected key uses four scalar
stores; signed payloads are never decoded for any comparison or update. -/
noncomputable def decrease {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live)
    (i : Fin slots) (value : RegisterKeyEntry k) : Comp (RegisterDyadicState capacity slots k live) :=
  let candidate : RegisterKeyEntry k := value
  Comp.bind (Comp.invoke fun _ => state.keys.read i) fun old =>
  Comp.bind (Comp.invoke fun _ => RegisterKeyEntry.compMin old candidate) fun smaller =>
  (Comp.invoke fun _ => state.keys.write i smaller).bindCertified fun keys hkeys =>
  Comp.bind (Comp.invoke fun _ => state.nodeOf.read i) fun node =>
  Comp.bind (Comp.invoke fun _ => state.nodeMinimum.read node) fun oldNode =>
  Comp.bind (Comp.invoke fun _ => RegisterKeyEntry.compMin oldNode candidate) fun nodeMin =>
  (Comp.invoke fun _ => state.nodeMinimum.write node nodeMin).bindCertified fun nodeMinimum hnodes =>
  Comp.bind (Comp.invoke fun _ => state.nodeOwner.read node) fun owner =>
  Comp.bind (Comp.invoke fun _ => state.descriptorMinimum.read owner) fun oldOwner =>
  Comp.bind (Comp.invoke fun _ => RegisterKeyEntry.compMin oldOwner candidate) fun ownerMin =>
  (Comp.invoke fun _ => state.descriptorMinimum.write owner ownerMin).bindCertified fun descriptorMinimum hdesc =>
    Comp.pure { state with
      keys := keys
      nodeMinimum := nodeMinimum
      descriptorMinimum := descriptorMinimum
      memory_disjoint := by
        rw [hkeys, hnodes, hdesc]
        simpa only [Comp.invoke_val, RegisterKeyColumns.write_finite_span,
          RegisterKeyColumns.write_positive_span, RegisterKeyColumns.write_negative_span,
          RegisterKeyColumns.write_index_span] using state.memory_disjoint }

theorem decrease_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (i : Fin slots) (value : RegisterKeyEntry k) :
    (decrease state i value).cost ≤ 217 := by
  unfold decrease
  refine bindBound _ _ 22 195 (by have := RegisterKeyColumns.read_cost state.keys i; simp only [Comp.invoke_cost]; omega) (fun old => ?_)
  refine bindBound _ _ 24 171 (by have := RegisterKeyEntry.compMin_cost old value; simp only [Comp.invoke_cost]; omega) (fun smaller => ?_)
  refine bindCertifiedBound _ _ 23 148 (by have := RegisterKeyColumns.write_cost state.keys i smaller; simp only [Comp.invoke_cost]; omega) (fun keys hkeys => ?_)
  refine bindBound _ _ 5 143 (by simp) (fun node => ?_)
  refine bindBound _ _ 22 121 (by have := RegisterKeyColumns.read_cost state.nodeMinimum node; simp only [Comp.invoke_cost]; omega) (fun oldNode => ?_)
  refine bindBound _ _ 24 97 (by have := RegisterKeyEntry.compMin_cost oldNode value; simp only [Comp.invoke_cost]; omega) (fun nodeMin => ?_)
  refine bindCertifiedBound _ _ 23 74 (by have := RegisterKeyColumns.write_cost state.nodeMinimum node nodeMin; simp only [Comp.invoke_cost]; omega) (fun nodeMinimum hnodes => ?_)
  refine bindBound _ _ 5 69 (by simp) (fun owner => ?_)
  refine bindBound _ _ 22 47 (by have := RegisterKeyColumns.read_cost state.descriptorMinimum owner; simp only [Comp.invoke_cost]; omega) (fun oldOwner => ?_)
  refine bindBound _ _ 24 23 (by have := RegisterKeyEntry.compMin_cost oldOwner value; simp only [Comp.invoke_cost]; omega) (fun ownerMin => ?_)
  refine bindCertifiedBound _ _ 23 0 (by have := RegisterKeyColumns.write_cost state.descriptorMinimum owner ownerMin; simp only [Comp.invoke_cost]; omega) (fun descriptorMinimum hdesc => ?_)
  rfl

@[simp] theorem decrease_layout {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live)
    (i : Fin slots) (value : RegisterKeyEntry k) :
    (decrease state i value).val.layout = state.layout := rfl

@[simp] theorem decrease_nodeOf {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live)
    (i : Fin slots) (value : RegisterKeyEntry k) :
    (decrease state i value).val.nodeOf = state.nodeOf := rfl

@[simp] theorem decrease_nodeOwner {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live)
    (i : Fin slots) (value : RegisterKeyEntry k) :
    (decrease state i value).val.nodeOwner = state.nodeOwner := rfl

theorem decrease_key {capacity slots k : ℕ} {live : List (ScalarSpan capacity)} (state : RegisterDyadicState capacity slots k live)
    (i j : Fin slots) (value : RegisterKeyEntry k) :
    ((decrease state i value).val.keys.entry j).denote =
      if j = i then min (state.keys.entry i).denote value.denote
      else (state.keys.entry j).denote := by
  simp only [decrease, Comp.bind_val', Comp.bindCertified_val, Comp.invoke_val, Comp.pure_val]
  by_cases h : j = i
  · subst j
    rw [RegisterKeyColumns.write_same, RegisterKeyEntry.compMin_val,
      RegisterKeyColumns.read_val]
    simp only [ite_true]
  · rw [RegisterKeyColumns.write_other _ _ _ _ (Ne.symm h)]
    simp only [h, ite_false]

end RegisterDyadicState
end SSSP.Primitives
