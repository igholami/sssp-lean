import SSSP.Auxiliary.RetainedWidthRowJoin
import SSSP.Auxiliary.RetainedJoinGroupSemantics
import SSSP.Auxiliary.RetainedJoinKeyGroups
import SSSP.Primitives.RetainedHandleGroupSemantics

/-! The complete retained join returns an actual row pointer for each request
whose pair key has a row. All invariants below are derived from the produced
sort, key, boundary, and pointer columns. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
namespace SSSP.Auxiliary.RetainedWidthRowJoin
open SSSP.Model SSSP.Primitives SSSP.Auxiliary.StoredJoinRanges

theorem build_correct {capacity : ℕ} (requests rows firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (readFirst : Fin (requests+rows)→Comp (Fin firstCount))
    (readSecond : Fin (requests+rows)→Comp (Fin secondCount))
    (space : before.cursor+requests+10*(requests+rows)+firstCount+secondCount+128≤capacity)
    (presence : ∀request : Fin requests,∃row : Fin rows,
      KeyCompatible (fun h=>(some (readFirst h).val,some (readSecond h).val)) request row) :
    let out:=(build requests rows firstCount secondCount before live bounded disjoint readFirst readSecond space).val
    ∀request : Fin requests,∃row : Fin rows,pointerView out.pointers request=row.val+1 ∧
      KeyCompatible (fun h=>(some (readFirst h).val,some (readSecond h).val)) request row :=by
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
  let order:=grouped.val.keys.sorted.output
  let key:=fun h : Fin (requests+rows)=>(some (readFirst h).val,some (readSecond h).val)
  let positionKey:=retainedPairKey grouped.val.keys.first.table grouped.val.keys.second.table
  have keyAt : ∀i : Fin (requests+rows),positionKey i.val=key (handleView order i) :=by
    intro i
    have h:=buildRetainedHandleGroups_key_at length.val firstCount secondCount ids.val.after
      (ids.val.table.span::target.val.table.span::live) ids.val.live_bounded ids.val.owned.2 ids.val.table ids.val.owned
      readFirst readSecond
      (by have ht:=target.val.after_cursor;have hi:=ids.val.after_cursor;change ids.val.after.cursor+8*(requests+rows)+firstCount+secondCount+64≤capacity;omega) i
    change positionKey i.val=key (readRetainedScalar order grouped.val.keys.sorted.owned i).val at h
    have readEq:=readRetainedScalar_val order grouped.val.keys.sorted.owned i
    change (readRetainedScalar order grouped.val.keys.sorted.owned i).val=handleView order i at readEq
    exact h.trans (congrArg key readEq)

  have boundaries:=buildRetainedHandleGroups_key_boundaries length.val firstCount secondCount ids.val.after
    (ids.val.table.span::target.val.table.span::live) ids.val.live_bounded ids.val.owned.2 ids.val.table ids.val.owned
    readFirst readSecond
    (by have ht:=target.val.after_cursor;have hi:=ids.val.after_cursor;change ids.val.after.cursor+8*(requests+rows)+firstCount+secondCount+64≤capacity;omega)
  have between:=buildRetainedHandleGroups_between_equal length.val firstCount secondCount ids.val.after
    (ids.val.table.span::target.val.table.span::live) ids.val.live_bounded ids.val.owned.2 ids.val.table ids.val.owned
    readFirst readSecond
    (by have ht:=target.val.after_cursor;have hi:=ids.val.after_cursor;change ids.val.after.cursor+8*(requests+rows)+firstCount+secondCount+64≤capacity;omega)
  have permutation : order.cells.toList.Perm (List.finRange (requests+rows)) :=by
    have contents:=buildRetainedHandleGroups_contents length.val firstCount secondCount ids.val.after
      (ids.val.table.span::target.val.table.span::live) ids.val.live_bounded ids.val.owned.2 ids.val.table ids.val.owned
      readFirst readSecond
      (by have ht:=target.val.after_cursor;have hi:=ids.val.after_cursor;change ids.val.after.cursor+8*(requests+rows)+firstCount+secondCount+64≤capacity;omega)
    have enumeration:=enumerateRetainedHandles_contents length.val target.val.after
      (target.val.table.span::live) target.val.live_bounded target.val.owned.2
      (by have ht:=target.val.after_cursor;change target.val.after.cursor+3+(requests+rows)≤capacity;omega)
    change order.cells.toList=_ at contents
    change ids.val.table.cells.toList=_ at enumeration
    rw [contents,enumeration]
    exact pairCountingSort_perm (fun h=>(readFirst h).val) (fun h=>(readSecond h).val) _
  have compatible : ∀g : Fin (requests+rows),g.val<grouped.val.count.val →
      RangeCompatible (KeyCompatible key) order (grouped.val.columns.lo g) (grouped.val.columns.hi g) :=by
    intro g used
    exact retainedKeyRange_compatible order grouped.val.columns partition key positionKey keyAt boundaries g used
  have coverage : ∀g : Fin (requests+rows),g.val<grouped.val.count.val →
      RangeRowCoverage order (grouped.val.columns.lo g) (grouped.val.columns.hi g) :=by
    intro g used
    exact retainedKeyRange_coverage order grouped.val.columns partition key positionKey keyAt boundaries
      between permutation presence g used
  have result : ∀request : Fin requests,∃row : Fin rows,
      pointerView joined.val.pointers request=row.val+1 ∧KeyCompatible key request row :=by
    intro request
    have initial : PointerValid (KeyCompatible key) target.val.table request :=by
      left
      exact initializeRetainedScalarArray_at .word 0 before live bounded disjoint requests (by omega) request
    have sound:=joinRetainedGroupRanges_valid grouped.val.count.val partition.count_le grouped.val.columns partition.valid
      order grouped.val.order_owned (KeyCompatible key) compatible 0 target.val.table pointersOwned
      orderSeparate startsSeparate endsSeparate request initial
    obtain ⟨position,handleEq⟩:=retainedHandle_position order permutation
      (⟨rows+request.val,by omega⟩ : Fin (requests+rows))
    obtain ⟨g,used,gl,gr⟩:=partition.covers position.val position.isLt
    have remaining : remainingGroupRequest grouped.val.columns order 0 grouped.val.count.val request :=
      ⟨g,Nat.zero_le _,used,position,gl,gr,congrArg Fin.val handleEq⟩
    have positive:=joinRetainedGroupRanges_present grouped.val.count.val partition.count_le grouped.val.columns partition.valid
      order grouped.val.order_owned coverage 0 target.val.table pointersOwned orderSeparate startsSeparate endsSeparate
      request (Or.inr remaining)
    rcases sound with absent|found
    · change pointerView joined.val.pointers request=0 at absent
      change 0<pointerView joined.val.pointers request at positive
      omega
    · exact found
  unfold build
  change ∀request : Fin requests,∃row : Fin rows,
    pointerView joined.val.pointers request=row.val+1 ∧KeyCompatible key request row
  exact result

end SSSP.Auxiliary.RetainedWidthRowJoin
