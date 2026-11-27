import SSSP.Primitives.RegisterKeyColumns
import SSSP.Primitives.RetainedScalarPrefix

/-! Retained arena-backed state of the registered dyadic backend. Every
runtime lookup is a scalar column lookup. Cut sets and mathematical node labels
belong to correctness relations; there are no runtime choice callbacks.
-/
set_option autoImplicit false
namespace SSSP.Primitives

structure SFMHandleColumn (capacity length limit : ℕ) (live : List (ScalarSpan capacity)) where
  table : RetainedScalarArray capacity ℕ length
  owned : ScalarArrayOwnership live table
  valid : ∀ i (hi : i < length), table.cells[i]'(by rw [table.size_eq]; exact hi) < limit

structure DyadicRoutingColumns (capacity nodes padded : ℕ) (live : List (ScalarSpan capacity)) where
  lower : SFMHandleColumn capacity nodes (padded + 1) live
  upper : SFMHandleColumn capacity nodes (padded + 1) live
  left : SFMHandleColumn capacity nodes nodes live
  right : SFMHandleColumn capacity nodes nodes live
  disjoint : [lower.table.span, upper.table.span, left.table.span, right.table.span].Pairwise ScalarSpan.Disjoint

structure RegisterDyadicLayout (capacity k : ℕ) (live : List (ScalarSpan capacity)) where
  padded : ℕ
  padded_positive : 0 < padded
  covered : k ≤ padded
  padded_linear : padded ≤ 2 * k
  nodes : ℕ
  nodes_positive : 0 < nodes
  nodes_linear : nodes ≤ 4 * k
  routing : DyadicRoutingColumns capacity nodes padded live

namespace RegisterDyadicLayout
abbrev lower {capacity slots} {live} (layout : RegisterDyadicLayout capacity slots live) := layout.routing.lower
abbrev upper {capacity slots} {live} (layout : RegisterDyadicLayout capacity slots live) := layout.routing.upper
abbrev left {capacity slots} {live} (layout : RegisterDyadicLayout capacity slots live) := layout.routing.left
abbrev right {capacity slots} {live} (layout : RegisterDyadicLayout capacity slots live) := layout.routing.right
end RegisterDyadicLayout

structure SFMNodePrefixColumn (capacity reserved nodes : ℕ) (live : List (ScalarSpan capacity)) where
  table : RetainedScalarPrefix capacity ℕ reserved
  owned : ScalarPrefixOwnership live table
  valid : ∀ i (hi : i < reserved) (readable : i < table.written),
    table.cells[i]'(by rw [table.size_eq]; exact hi) < nodes

structure RegisterDescriptorArena (capacity k nodes words : ℕ) (live : List (ScalarSpan capacity)) where
  contents : SFMNodePrefixColumn capacity words nodes live
  begin : SFMHandleColumn capacity k (words + 1) live
  finish : SFMHandleColumn capacity k (words + 1) live
  interval : ∀ i (hi : i < k),
    begin.table.cells[i]'(by rw [begin.table.size_eq]; exact hi) ≤
      finish.table.cells[i]'(by rw [finish.table.size_eq]; exact hi) ∧
    finish.table.cells[i]'(by rw [finish.table.size_eq]; exact hi) ≤ contents.table.written

namespace RegisterDescriptorArena
abbrev used {capacity k nodes words} {live}
    (arena : RegisterDescriptorArena capacity k nodes words live) := arena.contents.table.written

theorem used_bound {capacity k nodes words} {live}
    (arena : RegisterDescriptorArena capacity k nodes words live) : arena.used ≤ words :=
  arena.contents.table.written_le
end RegisterDescriptorArena

structure RegisterDyadicState (capacity slots k : ℕ) (live : List (ScalarSpan capacity)) where
  layout : RegisterDyadicLayout capacity slots live
  keys : RegisterKeyColumns capacity slots k live
  nodeOf : SFMHandleColumn capacity slots layout.nodes live
  nodeMinimum : RegisterKeyColumns capacity layout.nodes k live
  nodeOwner : SFMHandleColumn capacity layout.nodes slots live
  descriptorHigh : SFMHandleColumn capacity slots (slots + 1) live
  descriptorMinimum : RegisterKeyColumns capacity slots k live
  arenaCapacity : ℕ
  arena : RegisterDescriptorArena capacity slots layout.nodes arenaCapacity live
  cutFlag : RetainedScalarArray capacity Bool slots
  cutFlag_owned : ScalarArrayOwnership live cutFlag
  /-- Local separation, stronger than membership of each object in an ambient
  inventory: no two columns in this mutable backend may alias the same span. -/
  memory_disjoint : [
    layout.lower.table.span, layout.upper.table.span,
    layout.left.table.span, layout.right.table.span,
    keys.finite.span, keys.positive.span, keys.negative.span, keys.index.span,
    nodeOf.table.span,
    nodeMinimum.finite.span, nodeMinimum.positive.span,
    nodeMinimum.negative.span, nodeMinimum.index.span,
    nodeOwner.table.span, descriptorHigh.table.span,
    descriptorMinimum.finite.span, descriptorMinimum.positive.span,
    descriptorMinimum.negative.span, descriptorMinimum.index.span,
    arena.contents.table.span, arena.begin.table.span, arena.finish.table.span,
    cutFlag.span].Pairwise ScalarSpan.Disjoint

end SSSP.Primitives
