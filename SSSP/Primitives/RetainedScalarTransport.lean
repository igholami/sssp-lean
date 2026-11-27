import SSSP.Primitives.RetainedScalarArray

/-! Erased transport of length indices. Physical span metadata and scalar
cells are preserved, so clients can consume an actual loaded length register
rather than recomputing a canonical expression occurring in a type. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace RetainedScalarArray
variable {capacity n m : ℕ} {α : Type}

@[inline] def castLength (table : RetainedScalarArray capacity α n) (same : n=m) :
    RetainedScalarArray capacity α m :=same ▸ table

@[simp] theorem castLength_span (table : RetainedScalarArray capacity α n) (same : n=m) :
    (castLength table same).span=table.span :=by cases same;rfl
@[simp] theorem castLength_cells (table : RetainedScalarArray capacity α n) (same : n=m) :
    (castLength table same).cells=table.cells :=by cases same;rfl

theorem castLength_owned {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (same : n=m) (owned : ScalarArrayOwnership live table) :
    ScalarArrayOwnership live (castLength table same) :=by cases same;exact owned
end RetainedScalarArray
end SSSP.Primitives
