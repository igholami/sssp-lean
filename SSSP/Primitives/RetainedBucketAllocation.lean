import SSSP.Primitives.RetainedHandleBuckets

/-! Two disjoint, fully initialized pointer columns for counting sort. The
live inventory is a proof index derived from the returned spans, not another
execution-time allocation list. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedBucketAllocation {capacity : ℕ} (n k : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  heads : RetainedScalarArray capacity ℕ k
  next : RetainedScalarArray capacity ℕ n
  heads_owned : ScalarArrayOwnership (next.span::heads.span::live) heads
  next_owned : ScalarArrayOwnership (next.span::heads.span::live) next
  separate : heads.span.Disjoint next.span
  cursor_eq : after.cursor=before.cursor+3+k+3+n
  bounded : ∀span∈next.span::heads.span::live,span.limit≤after.cursor
  heads_filled : ∀i : Fin k, heads.cells[i.val]'(by rw [heads.size_eq];exact i.isLt)=n
  next_filled : ∀i : Fin n, next.cells[i.val]'(by rw [next.size_eq];exact i.isLt)=n

/-- The operational bucket view aliases the two returned array handles. -/
@[inline] def RetainedBucketAllocation.buckets {capacity n k : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (a : RetainedBucketAllocation n k before live) :
    RetainedHandleBuckets capacity n k (a.next.span::a.heads.span::live) where
  heads:=a.heads
  next:=a.next
  heads_owned:=a.heads_owned
  next_owned:=a.next_owned
  separate:=a.separate
  head_le:=by intro i;rw [a.heads_filled]
  next_le:=by intro i;rw [a.next_filled]
  advances:=by intro i;rw [a.next_filled];exact i.isLt

noncomputable def allocateRetainedBuckets {capacity : ℕ} (n k : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+k+3+n≤capacity) :
    Comp (RetainedBucketAllocation n k before live) :=by
  let firstCall:=Comp.emit .call ()
  let heads:=initializeRetainedScalarArray .word n before live bounded disjoint k (by omega)
  have headsCursor : heads.val.after.cursor=before.cursor+3+k :=by
    rw [heads.val.cursor_eq,heads.val.table.span.limit_eq,heads.val.table.span.payload_eq,
      heads.val.header_eq,heads.val.table.span_length_eq]
  have boundedHead : ∀span∈heads.val.table.span::live,span.limit≤heads.val.after.cursor :=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span;exact heads.val.cursor_eq.symm.le
    · have hb:=bounded span old
      rw [headsCursor]
      omega
  let secondCall:=Comp.emit .call ()
  let next:=initializeRetainedScalarArray .word n heads.val.after
    (heads.val.table.span::live) boundedHead heads.val.owned.2 n
    (by rw [headsCursor];exact space)
  have nextCursor : next.val.after.cursor=heads.val.after.cursor+3+n :=by
    rw [next.val.cursor_eq,next.val.table.span.limit_eq,next.val.table.span.payload_eq,
      next.val.header_eq,next.val.table.span_length_eq]
  let result : RetainedBucketAllocation n k before live := {
    after:=next.val.after
    heads:=heads.val.table
    next:=next.val.table
    heads_owned:=next.val.preserveOwnership heads.val.table heads.val.owned
    next_owned:=next.val.owned
    separate:=by
      apply Or.inl
      rw [next.val.header_eq,←heads.val.cursor_eq]
    cursor_eq:=by rw [nextCursor,headsCursor]
    bounded:=by
      intro span member
      rcases List.mem_cons.mp member with same|old
      · subst span;exact next.val.cursor_eq.symm.le
      · have hb:=boundedHead span old
        rw [nextCursor]
        omega
    heads_filled:=initializeRetainedScalarArray_at .word n before live bounded disjoint k _
    next_filled:=initializeRetainedScalarArray_at .word n heads.val.after
      (heads.val.table.span::live) boundedHead heads.val.owned.2 n _ }
  exact ⟨result,firstCall.trace++heads.trace++secondCall.trace++next.trace⟩

theorem allocateRetainedBuckets_cost {capacity : ℕ} (n k : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+k+3+n≤capacity) :
    (allocateRetainedBuckets n k before live bounded disjoint space).cost=8*k+8*n+32 :=by
  unfold allocateRetainedBuckets
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,initializeRetainedScalarArray_cost,Comp.emit_cost]
  omega

theorem RetainedBucketAllocation.headsAbove {capacity n k : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (a : RetainedBucketAllocation n k before live) :
    a.buckets.HeadsAbove n :=by
  intro key
  exact (a.heads_filled key).symm.le
end SSSP.Primitives
