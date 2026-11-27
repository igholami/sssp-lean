import SSSP.Primitives.CountedStorage
import SSSP.Model.ControlPrimitives

/-! One-cell operations on already initialized scalar arrays.
The address is computed and consumed by the access. The offset subtraction
makes the relative-array interpretation explicit, matching CountedStorage.
Each column has its own retained object identity; these operations do not
reserve storage, initialize missing cells, or treat compound values as cells.
-/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

@[inline] def readScalarCell {α : Type} (_kind : ScalarCell α) (values : Array α)
    (i : Fin values.size) : Comp α :=
  (Comp.wordAdd i.val 3).bindCertified fun address haddress =>
  (Comp.wordSub address 3).bindCertified fun offset hoffset =>
    Comp.emit .arrayRead (values[offset]'(by
      rw [hoffset, Comp.wordSub_val, haddress, Comp.wordAdd_val,
        Nat.add_sub_cancel]; exact i.isLt))

@[simp] theorem readScalarCell_val {α : Type} (kind : ScalarCell α) (values : Array α)
    (i : Fin values.size) : (readScalarCell kind values i).val = values[i] := by
  simp only [readScalarCell, Comp.bindCertified, Comp.wordAdd, Comp.wordSub,
    Comp.emit, Nat.add_sub_cancel]
  rfl

@[simp] theorem readScalarCell_cost {α : Type} (kind : ScalarCell α) (values : Array α)
    (i : Fin values.size) : (readScalarCell kind values i).cost = 3 := by
  simp only [readScalarCell, Comp.bindCertified_cost, Comp.wordAdd_cost,
    Comp.wordSub_cost, Comp.emit_cost]

@[inline] def writeScalarCell {α : Type} (_kind : ScalarCell α) (values : Array α)
    (i : Fin values.size) (value : α) : Comp (Array α) :=
  (Comp.wordAdd i.val 3).bindCertified fun address haddress =>
  (Comp.wordSub address 3).bindCertified fun offset hoffset =>
    Comp.emit .arrayWrite (values.set offset value (by
      rw [hoffset, Comp.wordSub_val, haddress, Comp.wordAdd_val,
        Nat.add_sub_cancel]; exact i.isLt))

@[simp] theorem writeScalarCell_val {α : Type} (kind : ScalarCell α) (values : Array α)
    (i : Fin values.size) (value : α) :
    (writeScalarCell kind values i value).val = values.set i value := by
  simp only [writeScalarCell, Comp.bindCertified, Comp.wordAdd, Comp.wordSub,
    Comp.emit, Nat.add_sub_cancel]

@[simp] theorem writeScalarCell_cost {α : Type} (kind : ScalarCell α) (values : Array α)
    (i : Fin values.size) (value : α) : (writeScalarCell kind values i value).cost = 3 := by
  simp only [writeScalarCell, Comp.bindCertified_cost, Comp.wordAdd_cost,
    Comp.wordSub_cost, Comp.emit_cost]

@[simp] theorem writeScalarCell_size {α : Type} (kind : ScalarCell α) (values : Array α)
    (i : Fin values.size) (value : α) : (writeScalarCell kind values i value).val.size = values.size := by
  rw [writeScalarCell_val, Array.size_set]

/-- Every address used here is bounded linearly by the retained column size.
Thus a caller's polynomial bound on that size also bounds the intermediates. -/
theorem scalarCell_address_bound {α : Type} (values : Array α) (i : Fin values.size) :
    i.val + 3 < values.size + 3 ∧ (i.val + 3) - 3 < values.size := by
  constructor
  · omega
  · simpa only [Nat.add_sub_cancel] using i.isLt

end SSSP.Primitives
