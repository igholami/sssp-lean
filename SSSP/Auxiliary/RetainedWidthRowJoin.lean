import SSSP.Auxiliary.RetainedJoinPartitionCost
import SSSP.Primitives.RetainedHandleGroupPartition
import SSSP.Primitives.RetainedHandleEnumeration

/-! A complete arena-threaded join execution. The returned request column is
allocated before private handle/sort/group scratch. After the actual scans,
only that column and the caller's old live inventory escape the checkpoint. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Auxiliary.RetainedWidthRowJoin
open SSSP.Model SSSP.Primitives SSSP.Auxiliary.StoredJoinRanges

structure Allocation {capacity : ℕ} (requests : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  pointers : RetainedScalarArray capacity ℕ requests
  owned : ScalarArrayOwnership (pointers.span::live) pointers
  header_eq : pointers.span.header=before.cursor
  cursor_eq : after.cursor=pointers.span.limit
  old_before : ∀span∈live,span.limit≤pointers.span.header

noncomputable def build {capacity : ℕ} (requests rows firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (readFirst : Fin (requests+rows)→Comp (Fin firstCount))
    (readSecond : Fin (requests+rows)→Comp (Fin secondCount))
    (space : before.cursor+requests+10*(requests+rows)+firstCount+secondCount+128≤capacity) :
    Comp (Allocation requests before live) :=by
  let length:=Comp.emit .wordAdd (requests+rows)
  have length_eq : length.val=requests+rows :=rfl
  let target:=Comp.invoke fun _=>initializeRetainedScalarArray .word 0 before live bounded disjoint requests (by omega)
  let checkpoint:=checkpointScalarArena target.val.after
  let ids:=Comp.invoke fun _=>enumerateRetainedHandles length.val target.val.after
    (target.val.table.span::live) target.val.live_bounded target.val.owned.2
    (by have ht:=target.val.after_cursor;change target.val.after.cursor+3+(requests+rows)≤capacity;omega)
  let grouped:=Comp.invoke fun _=>buildRetainedHandleGroups length.val firstCount secondCount ids.val.after
    (ids.val.table.span::target.val.table.span::live) ids.val.live_bounded ids.val.owned.2 ids.val.table ids.val.owned
    readFirst readSecond (by have ht:=target.val.after_cursor;have hi:=ids.val.after_cursor;change ids.val.after.cursor+8*(requests+rows)+firstCount+secondCount+64≤capacity;omega)
  have partition:=buildRetainedHandleGroups_partition length.val firstCount secondCount ids.val.after
    (ids.val.table.span::target.val.table.span::live) ids.val.live_bounded ids.val.owned.2 ids.val.table ids.val.owned
    readFirst readSecond (by have ht:=target.val.after_cursor;have hi:=ids.val.after_cursor;change ids.val.after.cursor+8*(requests+rows)+firstCount+secondCount+64≤capacity;omega)
  have pointerOld : ScalarArrayOwnership (ids.val.table.span::target.val.table.span::live) target.val.table :=
    ids.val.preserveOwnership target.val.table target.val.owned
  have pointersOwned:=grouped.val.preserveOwnership target.val.table pointerOld
  have pointerInKeys : target.val.table.span∈grouped.val.keys.inventory :=by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ pointerOld.1)))
  have orderSeparate : grouped.val.keys.sorted.output.span.Disjoint target.val.table.span :=by
    exact (List.pairwise_cons.mp grouped.val.keys.sorted.primary.owned.2).1 _
      (List.mem_cons_of_mem _ pointerOld.1)
  have startsSeparate : grouped.val.starts.span.Disjoint target.val.table.span :=by
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp grouped.val.endsOwned.2).2).1 _ pointerInKeys
  have endsSeparate : grouped.val.ends.span.Disjoint target.val.table.span :=by
    exact (List.pairwise_cons.mp grouped.val.endsOwned.2).1 _ (List.mem_cons_of_mem _ pointerInKeys)
  let joined:=Comp.invoke fun _=>joinRetainedGroupRanges grouped.val.count.val partition.count_le grouped.val.columns partition.valid
    grouped.val.keys.sorted.output grouped.val.order_owned 0 target.val.table pointersOwned orderSeparate startsSeparate endsSeparate
  have outputSpan : joined.val.pointers.span=target.val.table.span :=joined.val.span_eq
  have older : checkpoint.val.saved≤grouped.val.after.cursor :=by
    rw [checkpointScalarArena_saved]
    have hg:=grouped.val.cursor_value
    have hi:=ids.val.after_cursor
    change target.val.after.cursor≤grouped.val.after.cursor
    omega
  have released : ScalarReleasePermit (joined.val.pointers.span::live) checkpoint.val :=by
    intro span member
    rw [checkpointScalarArena_saved]
    rcases List.mem_cons.mp member with same|old
    · subst span;rw [outputSpan,←target.val.cursor_eq]
    · exact target.val.live_bounded span (List.mem_cons_of_mem _ old)
  let restored:=restoreScalarArena grouped.val.after checkpoint.val older (joined.val.pointers.span::live) released
  exact {
    val:={
      after:=restored.val
      pointers:=joined.val.pointers
      owned:=by unfold ScalarArrayOwnership;rw [outputSpan];exact target.val.owned
      header_eq:=by rw [outputSpan];exact target.val.header_eq
      cursor_eq:=by rw [restoreScalarArena_cursor,checkpointScalarArena_saved,outputSpan];exact target.val.cursor_eq
      old_before:=by intro span member;rw [outputSpan];exact target.val.old_before span member }
    trace:=length.trace++target.trace++checkpoint.trace++ids.trace++grouped.trace++joined.trace++restored.trace }

end SSSP.Auxiliary.RetainedWidthRowJoin
