import SSSP.Auxiliary.RetainedWidthRowJoin

/-! The complete retained join's cost is derived from its executed allocation,
enumeration, sorting, boundary scan, join scans, and scratch restoration. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
namespace SSSP.Auxiliary.RetainedWidthRowJoin
open SSSP.Model SSSP.Primitives SSSP.Auxiliary.StoredJoinRanges

attribute [local irreducible] initializeRetainedScalarArray enumerateRetainedHandles buildRetainedHandleGroups
  restoreScalarArena

theorem build_cost {capacity : ℕ} (requests rows firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (readFirst : Fin (requests+rows)→Comp (Fin firstCount))
    (readSecond : Fin (requests+rows)→Comp (Fin secondCount))
    (space : before.cursor+requests+10*(requests+rows)+firstCount+secondCount+128≤capacity)
    (BFirst BSecond : ℕ) (firstBound : ∀h,(readFirst h).cost≤BFirst) (secondBound : ∀h,(readSecond h).cost≤BSecond) :
    (build requests rows firstCount secondCount before live bounded disjoint readFirst readSecond space).cost≤
      (2*(BFirst+BSecond)+240)*(requests+rows)+8*requests+19*(firstCount+secondCount)+320 :=by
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
  have targetCost : target.cost=1+(8*requests+15) :=by
    dsimp only [target]
    rw [Comp.invoke_cost,initializeRetainedScalarArray_cost]
  have idsCost : ids.cost≤1+(10*(requests+rows)+15) :=by
    dsimp only [ids]
    rw [Comp.invoke_cost]
    have h:=enumerateRetainedHandles_cost length.val target.val.after
      (target.val.table.span::live) target.val.live_bounded target.val.owned.2
      (by have ht:=target.val.after_cursor;change target.val.after.cursor+3+(requests+rows)≤capacity;omega)
    simpa only [length,Comp.emit_val] using (Nat.add_le_add_left h 1)
  have groupsCost : grouped.cost≤1+((2*(BFirst+BSecond)+177)*(requests+rows)+19*(firstCount+secondCount)+255) :=by
    dsimp only [grouped]
    rw [Comp.invoke_cost]
    have h:=buildRetainedHandleGroups_cost length.val firstCount secondCount ids.val.after
      (ids.val.table.span::target.val.table.span::live) ids.val.live_bounded ids.val.owned.2 ids.val.table ids.val.owned
      readFirst readSecond
      (by have ht:=target.val.after_cursor;have hi:=ids.val.after_cursor;change ids.val.after.cursor+8*(requests+rows)+firstCount+secondCount+64≤capacity;omega)
      BFirst BSecond firstBound secondBound
    simpa only [length,Comp.emit_val] using (Nat.add_le_add_left h 1)
  have joinCost : joined.cost≤1+(46*(requests+rows)+2) :=by
    dsimp only [joined]
    rw [Comp.invoke_cost]
    exact Nat.add_le_add_left (joinRetainedGroupRanges_cost_partition grouped.val.count.val grouped.val.columns partition
      grouped.val.keys.sorted.output grouped.val.order_owned target.val.table pointersOwned orderSeparate startsSeparate endsSeparate) 1
  have checkCost : checkpoint.cost=2 :=checkpointScalarArena_cost _
  have restoreCost : restored.cost=2 :=restoreScalarArena_cost _ _ _ _ _
  have lengthCost : length.cost=1 :=rfl
  unfold build
  simp only [Comp.cost,List.length_append]
  change length.cost+target.cost+checkpoint.cost+ids.cost+grouped.cost+joined.cost+restored.cost≤_
  simp only [Nat.add_mul,Nat.mul_add] at groupsCost ⊢
  omega

end SSSP.Auxiliary.RetainedWidthRowJoin
