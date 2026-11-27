import SSSP.Primitives.RetainedScalarPrefix
import SSSP.Primitives.RetainedScalarArray

/-! Erased view change after every reserved cell has been written. This aliases
the existing span/cells; it performs no extraction, mapping or array copy. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedScalarPrefix
variable {capacity reserved : ℕ} {α : Type}

@[inline] def completed (table : RetainedScalarPrefix capacity α reserved)
    (full : table.written=reserved) : RetainedScalarArray capacity α reserved where
  span:=table.span
  span_length_eq:=table.span_length_eq
  cells:=table.cells
  size_eq:=table.size_eq
  scalar:=table.scalar
  initialized:=by simpa only [full] using table.initialized

@[simp] theorem completed_span (table : RetainedScalarPrefix capacity α reserved)
    (full : table.written=reserved) : (completed table full).span=table.span :=rfl
@[simp] theorem completed_cells (table : RetainedScalarPrefix capacity α reserved)
    (full : table.written=reserved) : (completed table full).cells=table.cells :=rfl

theorem completed_owned {live : List (ScalarSpan capacity)}
    (table : RetainedScalarPrefix capacity α reserved) (full : table.written=reserved)
    (owned : ScalarPrefixOwnership live table) : ScalarArrayOwnership live (completed table full) :=owned
end SSSP.Primitives.RetainedScalarPrefix
