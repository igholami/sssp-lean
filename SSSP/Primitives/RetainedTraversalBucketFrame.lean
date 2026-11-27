import SSSP.Primitives.RetainedTraversalState
import SSSP.Primitives.HandleBucketViews

/-! Preserve the actual incidence columns across traversal allocation. Only
erased ownership changes; no copy or stale mutable snapshot is produced. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedTraversalLayout
variable {capacity n handles nodes : ℕ} {prior : List (ScalarSpan capacity)}

@[inline] def borrowBuckets (layout : RetainedTraversalLayout capacity n prior)
    (buckets : RetainedHandleBuckets capacity handles nodes prior) :
    RetainedHandleBuckets capacity handles nodes layout.live where
  heads:=buckets.heads
  next:=buckets.next
  heads_owned:=⟨by simpa only [RetainedTraversalLayout.live,List.mem_cons] using
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr buckets.heads_owned.1))))),layout.disjoint⟩
  next_owned:=⟨by simpa only [RetainedTraversalLayout.live,List.mem_cons] using
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr buckets.next_owned.1))))),layout.disjoint⟩
  separate:=buckets.separate
  head_le:=buckets.head_le
  next_le:=buckets.next_le
  advances:=buckets.advances

@[simp] theorem borrowBuckets_chain (layout : RetainedTraversalLayout capacity n prior)
    (buckets : RetainedHandleBuckets capacity handles nodes prior) (vertex : Fin nodes) :
    (layout.borrowBuckets buckets).chain vertex=buckets.chain vertex :=
  RetainedHandleBuckets.chain_congr (layout.borrowBuckets buckets) buckets
    (fun _=>rfl) (fun _=>rfl) vertex
end SSSP.Primitives.RetainedTraversalLayout
