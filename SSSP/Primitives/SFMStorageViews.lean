import SSSP.Primitives.RegisterSFMState

/-! Erased ambient-inventory changes for already loaded scalar descriptors.
All data fields stay identical; only permission proof indices change. These
are register aliases, not scalar copies or fresh stored object allocations. -/
set_option autoImplicit false
namespace SSSP.Primitives

namespace SFMHandleColumn
@[inline] def inInventory {capacity length limit : ℕ} {old current : List (ScalarSpan capacity)}
    (column : SFMHandleColumn capacity length limit old) (embedding : old⊆current)
    (disjoint : current.Pairwise ScalarSpan.Disjoint) : SFMHandleColumn capacity length limit current :=
  { table := column.table
    owned := ⟨embedding column.owned.1,disjoint⟩
    valid := column.valid }
end SFMHandleColumn

namespace RegisterKeyColumns
@[inline] def inInventory {capacity slots k : ℕ} {old current : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k old) (embedding : old⊆current)
    (disjoint : current.Pairwise ScalarSpan.Disjoint) : RegisterKeyColumns capacity slots k current := {
  finite := columns.finite
  positive := columns.positive
  negative := columns.negative
  index := columns.index
  finite_owned := ⟨embedding columns.finite_owned.1,disjoint⟩
  positive_owned := ⟨embedding columns.positive_owned.1,disjoint⟩
  negative_owned := ⟨embedding columns.negative_owned.1,disjoint⟩
  index_owned := ⟨embedding columns.index_owned.1,disjoint⟩
  index_bound := columns.index_bound
  disjoint := columns.disjoint }
end RegisterKeyColumns

namespace DyadicRoutingColumns
@[inline] def inInventory {capacity nodes padded : ℕ} {old current : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded old) (embedding : old⊆current)
    (disjoint : current.Pairwise ScalarSpan.Disjoint) : DyadicRoutingColumns capacity nodes padded current := {
  lower := columns.lower.inInventory embedding disjoint
  upper := columns.upper.inInventory embedding disjoint
  left := columns.left.inInventory embedding disjoint
  right := columns.right.inInventory embedding disjoint
  disjoint := columns.disjoint }
end DyadicRoutingColumns

namespace SFMNodePrefixColumn
@[inline] def inInventory {capacity reserved nodes : ℕ} {old current : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes old) (embedding : old⊆current)
    (disjoint : current.Pairwise ScalarSpan.Disjoint) : SFMNodePrefixColumn capacity reserved nodes current :=
  { table := column.table
    owned := ⟨embedding column.owned.1,disjoint⟩
    valid := column.valid }
end SFMNodePrefixColumn

end SSSP.Primitives
