import SSSP.Primitives.SFMDyadicAllocation
import SSSP.Primitives.RegisterKeyStorage
import SSSP.Primitives.SFMNodePrefixOperations

/-! Fixed register-bundle views of returned scalar allocations. These views
only select the already computed terminal arena cursor and live descriptors;
they do not initialize, copy, or release any cells. -/
set_option autoImplicit false
namespace SSSP.Primitives

namespace DyadicRoutingAllocation
abbrev after {capacity nodes padded : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : DyadicRoutingAllocation nodes padded before live) :=
  allocation.right.raw.after
abbrev inventory {capacity nodes padded : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : DyadicRoutingAllocation nodes padded before live) :=
  allocation.right.raw.table.span::allocation.left.raw.table.span::
    allocation.upper.raw.table.span::allocation.lower.raw.table.span::live

theorem bounded {capacity nodes padded : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : DyadicRoutingAllocation nodes padded before live) :
    ∀ span∈allocation.inventory,span.limit≤allocation.after.cursor := allocation.right.raw.sfm_live_bound

theorem disjoint {capacity nodes padded : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : DyadicRoutingAllocation nodes padded before live) :
    allocation.inventory.Pairwise ScalarSpan.Disjoint := allocation.right.raw.owned.2

theorem cursor {capacity nodes padded : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : DyadicRoutingAllocation nodes padded before live) :
    allocation.after.cursor=before.cursor+4*(nodes+3) := by
  have h1 := allocation.lower.raw.sfm_cursor
  have h2 := allocation.upper.raw.sfm_cursor
  have h3 := allocation.left.raw.sfm_cursor
  have h4 := allocation.right.raw.sfm_cursor
  dsimp only [after]
  omega
end DyadicRoutingAllocation

namespace RegisterKeyAllocation
abbrev after {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : RegisterKeyAllocation slots k before live) :=
  allocation.indices.after
abbrev inventory {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : RegisterKeyAllocation slots k before live) :=
  allocation.indices.table.span::allocation.negative.table.span::
    allocation.positive.table.span::allocation.flags.table.span::live

theorem bounded {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : RegisterKeyAllocation slots k before live) :
    ∀ span∈allocation.inventory,span.limit≤allocation.after.cursor := allocation.indices.sfm_live_bound

theorem disjoint {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : RegisterKeyAllocation slots k before live) :
    allocation.inventory.Pairwise ScalarSpan.Disjoint := allocation.indices.owned.2

theorem cursor {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : RegisterKeyAllocation slots k before live) :
    allocation.after.cursor=before.cursor+4*(slots+3) := by
  have h1 := allocation.flags.sfm_cursor
  have h2 := allocation.positive.sfm_cursor
  have h3 := allocation.negative.sfm_cursor
  have h4 := allocation.indices.sfm_cursor
  dsimp only [after]
  omega
end RegisterKeyAllocation

namespace SFMHandleAllocation
abbrev after {capacity slots limit : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : SFMHandleAllocation slots limit before live) := allocation.raw.after
abbrev inventory {capacity slots limit : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : SFMHandleAllocation slots limit before live) := allocation.raw.table.span::live
abbrev liveBound {capacity slots limit : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : SFMHandleAllocation slots limit before live) := allocation.raw.sfm_live_bound
abbrev liveDisjoint {capacity slots limit : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : SFMHandleAllocation slots limit before live) := allocation.raw.owned.2
end SFMHandleAllocation

namespace SFMNodePrefixColumn.Allocation
abbrev after {capacity reserved nodes : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : Allocation reserved nodes before live) := allocation.raw.after
abbrev inventory {capacity reserved nodes : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : Allocation reserved nodes before live) := allocation.raw.table.span::live

theorem bounded {capacity reserved nodes : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : Allocation reserved nodes before live) :
    ∀ span∈allocation.inventory,span.limit≤allocation.after.cursor := by
  intro span member
  change span.limit≤allocation.raw.after.cursor
  rcases List.mem_cons.mp member with rfl|old
  · exact allocation.raw.cursor_eq.ge
  · exact (allocation.raw.old_before span old).trans (by
      have h1:=allocation.raw.table.span.payload_eq
      have h2:=allocation.raw.table.span.limit_eq
      have h3:=allocation.raw.cursor_eq
      omega)

theorem disjoint {capacity reserved nodes : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : Allocation reserved nodes before live) :
    allocation.inventory.Pairwise ScalarSpan.Disjoint := allocation.raw.owned.2

theorem cursor {capacity reserved nodes : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : Allocation reserved nodes before live) :
    allocation.after.cursor=before.cursor+3+reserved := by
  have h1:=allocation.raw.header_eq
  have h2:=allocation.raw.table.span.payload_eq
  have h3:=allocation.raw.table.span.limit_eq
  have h4:=allocation.raw.table.span_length_eq
  have h5:=allocation.raw.cursor_eq
  dsimp only [after]
  omega
end SFMNodePrefixColumn.Allocation

end SSSP.Primitives
