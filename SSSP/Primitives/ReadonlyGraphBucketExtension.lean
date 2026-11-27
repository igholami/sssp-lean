import SSSP.Primitives.ReadonlyGraphInput
import SSSP.Primitives.RetainedBucketAllocation

/-! Borrow supplied graph columns after two real bucket-column allocations.
Only fixed descriptors are aliased; input cells remain unchanged and the
allocation's current arena and complete live inventory are retained. -/
set_option autoImplicit false
namespace SSSP.Primitives.ReadonlyGraphInput
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {live : List (ScalarSpan capacity)}

@[inline] def extendBuckets {rows keys : ℕ} (input : ReadonlyGraphInput capacity G live)
    (allocation : RetainedBucketAllocation rows keys input.arena live) :
    ReadonlyGraphInput capacity G (allocation.next.span::allocation.heads.span::live) := {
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
  source_owned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ input.source_owned.1),allocation.next_owned.2⟩
  target_owned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ input.target_owned.1),allocation.next_owned.2⟩
  weight_owned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ input.weight_owned.1),allocation.next_owned.2⟩
  bounded:=allocation.bounded
  disjoint:=allocation.next_owned.2
  columns_disjoint:=input.columns_disjoint
  source_spec:=input.source_spec
  target_spec:=input.target_spec
  weight_spec:=input.weight_spec }
end SSSP.Primitives.ReadonlyGraphInput
