import SSSP.Primitives.HandleBucketViews
import SSSP.Primitives.RetainedPrefixAllocationFrame

/-! Alias current bucket columns after an actual unread-prefix reservation;
all prior live spans stay in the complete ownership inventory. -/
set_option autoImplicit false
namespace SSSP.Primitives

namespace RetainedHandleBuckets
variable {capacity handles nodes reserved : ℕ} {α : Type}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}

@[inline] def extendPrefix (buckets : RetainedHandleBuckets capacity handles nodes live)
    (allocation : RetainedPrefixAllocation α reserved before live) :
    RetainedHandleBuckets capacity handles nodes (allocation.table.span::live) where
  heads:=buckets.heads
  next:=buckets.next
  heads_owned:=allocation.preserveOwnership buckets.heads buckets.heads_owned
  next_owned:=allocation.preserveOwnership buckets.next buckets.next_owned
  separate:=buckets.separate
  head_le:=buckets.head_le
  next_le:=buckets.next_le
  advances:=buckets.advances

@[simp] theorem extendPrefix_chain (buckets : RetainedHandleBuckets capacity handles nodes live)
    (allocation : RetainedPrefixAllocation α reserved before live) (node : Fin nodes) :
    (buckets.extendPrefix allocation).chain node=buckets.chain node :=
  chain_congr (buckets.extendPrefix allocation) buckets (fun _=>rfl) (fun _=>rfl) node
end RetainedHandleBuckets

end SSSP.Primitives
