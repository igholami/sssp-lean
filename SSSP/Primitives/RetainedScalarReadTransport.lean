import SSSP.Primitives.RetainedScalarTransport

/-! Erased transport of an already stored scalar cell across equal length
indices. No payload map or additional memory read is performed. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedScalarArray
variable {capacity n m : ℕ} {α : Type}

theorem castLength_at (table : RetainedScalarArray capacity α n) (same : n=m) (i : Fin m) :
    (table.castLength same).cells[i.val]'
      (by rw [(table.castLength same).size_eq];exact i.isLt)=
      table.cells[(Fin.cast same.symm i).val]'
        (by rw [table.size_eq];exact (Fin.cast same.symm i).isLt) :=by
  cases same
  rfl

theorem castLength_constant (table : RetainedScalarArray capacity α n) (same : n=m) (value : α)
    (constant : ∀i : Fin n,table.cells[i.val]'(by rw [table.size_eq];exact i.isLt)=value) :
    ∀i : Fin m,(table.castLength same).cells[i.val]'
      (by rw [(table.castLength same).size_eq];exact i.isLt)=value :=by
  intro i
  rw [castLength_at]
  exact constant _
end SSSP.Primitives.RetainedScalarArray
