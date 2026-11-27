import SSSP.Primitives.ReadonlyGraphInput
import SSSP.Primitives.RetainedPrefixAllocationFrame

/-! Alias supplied readonly columns after an actual unread-prefix reservation.
This changes only erased ownership and the returned arena descriptor. -/
set_option autoImplicit false
namespace SSSP.Primitives.ReadonlyGraphInput
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {live : List (ScalarSpan capacity)}

@[inline] def extendPrefix {α : Type} {reserved : ℕ} (input : ReadonlyGraphInput capacity G live)
    (allocation : RetainedPrefixAllocation α reserved input.arena live) :
    ReadonlyGraphInput capacity G (allocation.table.span::live) where
  arena:=allocation.after
  nWord:=input.nWord
  mWord:=input.mWord
  nWord_eq:=input.nWord_eq
  mWord_eq:=input.mWord_eq
  node_bound:=input.node_bound
  edge_bound:=input.edge_bound
  source:=input.source
  target:=input.target
  weight:=input.weight
  source_owned:=allocation.preserveOwnership input.source input.source_owned
  target_owned:=allocation.preserveOwnership input.target input.target_owned
  weight_owned:=allocation.preserveOwnership input.weight input.weight_owned
  bounded:=allocation.live_bounded
  disjoint:=allocation.owned.2
  columns_disjoint:=input.columns_disjoint
  source_spec:=input.source_spec
  target_spec:=input.target_spec
  weight_spec:=input.weight_spec
end SSSP.Primitives.ReadonlyGraphInput
