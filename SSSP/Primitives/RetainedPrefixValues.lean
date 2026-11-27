import SSSP.Primitives.RetainedScalarStack
import SSSP.Primitives.RetainedPrefixMutation
import SSSP.Primitives.RetainedPrefixCompletion

/-! Proof-only list view of the written prefix. No traversal routine executes
these list operations to produce output cells or loop budgets. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedScalarPrefix
variable {capacity reserved : ℕ} {α : Type} {live : List (ScalarSpan capacity)}

def values (table : RetainedScalarPrefix capacity α reserved) : List α :=
  List.ofFn fun i : Fin table.written=>
    table.cells[i.val]'(by rw [table.size_eq];exact i.isLt.trans_le table.written_le)

@[simp] theorem values_length (table : RetainedScalarPrefix capacity α reserved) :
    table.values.length=table.written :=List.length_ofFn

theorem values_eq_take (table : RetainedScalarPrefix capacity α reserved) :
    table.values=table.cells.toList.take table.written :=by
  apply List.ext_getElem
  · simp only [values_length,List.length_take,Array.length_toList,table.size_eq,
      Nat.min_eq_left table.written_le]
  · intro i hi hj
    simp only [values,List.getElem_ofFn,List.getElem_take,Array.getElem_toList]

theorem append_values (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (value : α) (room : table.written<reserved) :
    (appendRetainedScalarPrefix table owned value room).val.values=table.values++[value] :=by
  unfold values
  simp only [appendRetainedScalarPrefix_written,appendRetainedScalarPrefix_cells]
  rw [List.ofFn_succ_last]
  congr 1
  · congr 1
    funext i
    have old : table.written≠i.val :=by have:=i.isLt;omega
    simp only [Array.getElem_set,Fin.val_castSucc,old,↓reduceIte]
  · simp only [Array.getElem_set,Fin.val_last,↓reduceIte]

theorem pop_values (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (positive : 0<table.written) :
    (popRetainedScalarPrefix table owned positive).val.after.values=table.values.take (table.written-1) :=by
  apply List.ext_getElem
  · simp only [values_length,List.length_take]
    change table.written-1=min (table.written-1) table.written
    exact (Nat.min_eq_left (Nat.sub_le _ _)).symm
  · intro i hi hj
    simp only [values,List.getElem_ofFn,List.getElem_take]
    rfl

theorem completed_values (table : RetainedScalarPrefix capacity α reserved)
    (full : table.written=reserved) : (table.completed full).cells.toList=table.values :=by
  rw [values_eq_take]
  simp only [completed_cells]
  exact (List.take_of_length_le (by rw [Array.length_toList,table.size_eq,full])).symm
end SSSP.Primitives.RetainedScalarPrefix
