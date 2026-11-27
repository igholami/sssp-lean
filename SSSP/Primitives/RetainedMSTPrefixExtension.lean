import SSSP.Primitives.RetainedMSTQuotient
import SSSP.Primitives.ReadonlyGraphPrefixExtension
import SSSP.Primitives.RetainedBucketPrefixExtension

/-! Preserve the actual quotient/incidence readers across an actual selected
ID prefix reservation. No values or old array snapshots are manufactured. -/
set_option autoImplicit false
namespace SSSP.Primitives

namespace RetainedMSTQuotient
variable {capacity : ℕ} {G : Model.Multigraph} {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}

@[inline] def extendPrefix {α : Type} {reserved : ℕ} (input : RetainedMSTQuotient Q live)
    (allocation : RetainedPrefixAllocation α reserved input.graph.arena live) :
    RetainedMSTQuotient Q (allocation.table.span::live) where
  graph:=input.graph.extendPrefix allocation
  origin:=input.origin
  origin_owned:=allocation.preserveOwnership input.origin input.origin_owned
  origin_spec:=input.origin_spec
end RetainedMSTQuotient
end SSSP.Primitives
