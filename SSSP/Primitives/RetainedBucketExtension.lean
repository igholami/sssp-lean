import SSSP.Primitives.HandleBucketViews
import SSSP.Primitives.RetainedScalarGeneration

/-! Borrow existing incidence/sort bucket columns after actual caller
allocation. Only fixed descriptors alias the same cells; the complete live
inventory and the current allocation cursor belong to the caller. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedHandleBuckets
variable {capacity handles nodes length : ℕ} {α : Type}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}

@[inline] def extend (buckets : RetainedHandleBuckets capacity handles nodes live)
    (allocation : RetainedScalarAllocation α length before live) :
    RetainedHandleBuckets capacity handles nodes (allocation.table.span::live) where
  heads:=buckets.heads
  next:=buckets.next
  heads_owned:=allocation.preserveOwnership buckets.heads buckets.heads_owned
  next_owned:=allocation.preserveOwnership buckets.next buckets.next_owned
  separate:=buckets.separate
  head_le:=buckets.head_le
  next_le:=buckets.next_le
  advances:=buckets.advances

@[simp] theorem extend_chain (buckets : RetainedHandleBuckets capacity handles nodes live)
    (allocation : RetainedScalarAllocation α length before live) (node : Fin nodes) :
    (buckets.extend allocation).chain node=buckets.chain node :=
  chain_congr (buckets.extend allocation) buckets (fun _=>rfl) (fun _=>rfl) node

@[simp] theorem extend_chainFrom (buckets : RetainedHandleBuckets capacity handles nodes live)
    (allocation : RetainedScalarAllocation α length before live) (position : ℕ) :
    (buckets.extend allocation).chainFrom position=buckets.chainFrom position :=
  chainFrom_congr (buckets.extend allocation) buckets (fun _=>rfl) position
end SSSP.Primitives.RetainedHandleBuckets
