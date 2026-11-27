import SSSP.Primitives.RetainedScalarPrefix
import SSSP.Primitives.RetainedScalarArray

/-! Erased frame receipts for actual prefix reservations. These facts neither
fill unread cells nor authorize reads beyond the execution-produced cursor. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedPrefixAllocation
variable {capacity reserved length : ℕ} {α β : Type}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}

@[simp] theorem after_cursor (allocation : RetainedPrefixAllocation α reserved before live) :
    allocation.after.cursor=before.cursor+3+reserved :=by
  rw [allocation.cursor_eq,allocation.table.span.limit_eq,allocation.table.span.payload_eq,
    allocation.header_eq,allocation.table.span_length_eq]

theorem live_bounded (allocation : RetainedPrefixAllocation α reserved before live) :
    ∀span∈allocation.table.span::live,span.limit≤allocation.after.cursor :=by
  intro span member
  rcases List.mem_cons.mp member with same|old
  · subst span;exact allocation.cursor_eq.symm.le
  · have prior:=allocation.old_before span old
    rw [allocation.after_cursor]
    rw [allocation.header_eq] at prior
    omega

theorem preserveOwnership (allocation : RetainedPrefixAllocation α reserved before live)
    (table : RetainedScalarArray capacity β length) (owned : ScalarArrayOwnership live table) :
    ScalarArrayOwnership (allocation.table.span::live) table :=
  ⟨List.mem_cons_of_mem _ owned.1,allocation.owned.2⟩

theorem preservePrefixOwnership (allocation : RetainedPrefixAllocation α reserved before live)
    (table : RetainedScalarPrefix capacity β length) (owned : ScalarPrefixOwnership live table) :
    ScalarPrefixOwnership (allocation.table.span::live) table :=
  ⟨List.mem_cons_of_mem _ owned.1,allocation.owned.2⟩
end SSSP.Primitives.RetainedPrefixAllocation
