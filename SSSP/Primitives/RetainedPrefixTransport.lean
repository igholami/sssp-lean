import SSSP.Primitives.RetainedScalarPrefix
import SSSP.Primitives.RetainedScalarArray

/-! Erased length-index transport of an actual written prefix. Neither its
cells nor its execution-produced cursor changes. This is not a payload map. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace RetainedScalarPrefix
variable {capacity n m : ℕ} {α : Type}
@[inline] def castLength (table : RetainedScalarPrefix capacity α n) (same : n=m) :
    RetainedScalarPrefix capacity α m :=same ▸table
@[simp] theorem castLength_span (table : RetainedScalarPrefix capacity α n) (same : n=m) :
    (table.castLength same).span=table.span :=by cases same;rfl
@[simp] theorem castLength_cells (table : RetainedScalarPrefix capacity α n) (same : n=m) :
    (table.castLength same).cells=table.cells :=by cases same;rfl
@[simp] theorem castLength_written (table : RetainedScalarPrefix capacity α n) (same : n=m) :
    (table.castLength same).written=table.written :=by cases same;rfl
 theorem castLength_owned {live : List (ScalarSpan capacity)}
    (table : RetainedScalarPrefix capacity α n) (same : n=m) (owned : ScalarPrefixOwnership live table) :
    ScalarPrefixOwnership live (table.castLength same) :=by cases same;exact owned
end RetainedScalarPrefix

theorem RetainedScalarAllocation.preservePrefixOwnership {capacity n m : ℕ} {α β : Type}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (allocation : RetainedScalarAllocation α n before live)
    (table : RetainedScalarPrefix capacity β m) (owned : ScalarPrefixOwnership live table) :
    ScalarPrefixOwnership (allocation.table.span::live) table :=
  ⟨List.mem_cons_of_mem _ owned.1,allocation.owned.2⟩
end SSSP.Primitives
