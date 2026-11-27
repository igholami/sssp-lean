import SSSP.Primitives.RegisterSFMState

/-! Scalar node handles in the append-only descriptor arena. The initialized
prefix is the only readable part of the reservation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace SFMNodePrefixColumn

@[inline] def read {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live)
    (i : Fin reserved) (readable : i.val < column.table.written) : Comp (Fin nodes) :=
  let loaded := readRetainedScalarPrefix column.table column.owned i readable
  { val := ⟨loaded.val, by
      rw [readRetainedScalarPrefix_val]
      exact column.valid i.val i.isLt readable⟩
    trace := loaded.trace }

theorem read_cost {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live)
    (i : Fin reserved) (readable : i.val < column.table.written) :
    (column.read i readable).cost = 4 := rfl

@[inline] def append {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live)
    (node : Fin nodes) (room : column.table.written < reserved) :
    Comp (SFMNodePrefixColumn capacity reserved nodes live) := by
  let stored := appendRetainedScalarPrefix column.table column.owned node.val room
  have valid : ∀ i (hi : i < reserved) (readable : i < stored.val.written),
      stored.val.cells[i]'(by rw [stored.val.size_eq]; exact hi) < nodes := by
    intro i hi readable
    have hw : stored.val.written = column.table.written + 1 :=
      appendRetainedScalarPrefix_written _ _ _ _
    by_cases he : i = column.table.written
    · subst i
      rw [appendRetainedScalarPrefix_at]
      exact node.isLt
    · have old : i < column.table.written := by omega
      rw [appendRetainedScalarPrefix_previous column.table column.owned node.val room ⟨i,hi⟩ old]
      exact column.valid i hi old
  exact { val := { table := stored.val
                   owned := appendRetainedScalarPrefix_owned _ _ _ _
                   valid := valid }
          trace := stored.trace }

theorem append_cost {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live)
    (node : Fin nodes) (room : column.table.written < reserved) :
    (column.append node room).cost = 5 := rfl

@[simp] theorem append_span {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live)
    (node : Fin nodes) (room : column.table.written < reserved) :
    (column.append node room).val.table.span = column.table.span := rfl

@[simp] theorem append_written {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live)
    (node : Fin nodes) (room : column.table.written < reserved) :
    (column.append node room).val.table.written = column.table.written + 1 := rfl

/-- Reservation result keeps its actual arena cursor and ambient ownership.
No node handle is available for reading until an append has written it. -/
structure Allocation {capacity : ℕ} (reserved nodes : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  raw : RetainedPrefixAllocation ℕ reserved before live
  empty : raw.table.written = 0

namespace Allocation

def column {capacity reserved nodes : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocated : Allocation reserved nodes before live) :
    SFMNodePrefixColumn capacity reserved nodes (allocated.raw.table.span :: live) := {
  table := allocated.raw.table
  owned := allocated.raw.owned
  valid := by
    intro i hi readable
    rw [allocated.empty] at readable
    omega }

end Allocation

@[inline] def reserve {capacity : ℕ} (reserved nodes : ℕ) (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀ span ∈ live,span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (space : before.cursor+3+reserved ≤ capacity) :
    Comp (Allocation reserved nodes before live) :=
  let allocated := reserveRetainedScalarPrefix ScalarCell.word 0 before live bounded disjoint reserved space
  { val := ⟨allocated.val,rfl⟩, trace := allocated.trace }

theorem reserve_cost {capacity : ℕ} (reserved nodes : ℕ) (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀ span ∈ live,span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (space : before.cursor+3+reserved ≤ capacity) :
    (reserve reserved nodes before live bounded disjoint space).cost = 11 :=
  reserveRetainedScalarPrefix_cost ScalarCell.word 0 before live bounded disjoint reserved space

end SFMNodePrefixColumn
end SSSP.Primitives
