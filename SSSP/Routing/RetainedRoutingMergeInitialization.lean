import SSSP.Routing.RetainedRoutingMergeColumns
import SSSP.Routing.RetainedRoutingUFExtendRefinement
import SSSP.Routing.RetainedRoutingUFInitializationCost
import SSSP.Routing.RetainedRoutingArrayView

/-! Fresh actual merge-forest columns after the singleton UF. The doubled size
is computed by word addition and its returned register controls all three
node-column allocations; length casts below are erased views of those arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingMergeAllocation {capacity : ℕ} (r : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  ufCompSpan : ScalarSpan capacity
  ufNextSpan : ScalarSpan capacity
  ufSizeSpan : ScalarSpan capacity
  ufHeadSpan : ScalarSpan capacity
  ufTailSpan : ScalarSpan capacity
  nodeSpan : ScalarSpan capacity
  parentSpan : ScalarSpan capacity
  weightSpan : ScalarSpan capacity
  bandSpan : ScalarSpan capacity
  selectedSpan : ScalarSpan capacity
  after : ScalarArena capacity
  current : RoutingMergeColumns capacity r
    ([selectedSpan,bandSpan,weightSpan,parentSpan,nodeSpan,ufTailSpan,ufHeadSpan,ufSizeSpan,ufNextSpan,ufCompSpan]++live)
  uf_initial : current.uf.Refines (slInit r)
  selected_zero : current.selectedCount=0
  node_initial : ∀i : Fin r,(current.componentNode.cells[i.val]'(by rw [current.componentNode.size_eq];exact i.isLt)).val=i.val
  parent_initial : ∀i : Fin (2*r),current.parentCode.cells[i.val]'(by rw [current.parentCode.size_eq];exact i.isLt)=0
  weight_initial : ∀i : Fin (2*r),current.mergeWeight.cells[i.val]'(by rw [current.mergeWeight.size_eq];exact i.isLt)=0
  band_initial : ∀i : Fin (2*r),current.mergeBand.cells[i.val]'(by rw [current.mergeBand.size_eq];exact i.isLt)=0
  bounded : ∀span∈[selectedSpan,bandSpan,weightSpan,parentSpan,nodeSpan,ufTailSpan,ufHeadSpan,ufSizeSpan,ufNextSpan,ufCompSpan]++live,
    span.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+30+13*r

noncomputable def buildRoutingMergeColumns {capacity : ℕ} (r : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+30+13*r≤capacity) : Comp (RoutingMergeAllocation r before live) :=by
  let initial:=Comp.invoke fun _=>buildRetainedRoutingUF r before live bounded disjoint (by omega)
  let nodeCount:=Comp.emit .wordAdd (r+r)
  have nodeCountEq : nodeCount.val=2*r :=by change r+r=2*r;omega
  let roots:=Comp.invoke fun _=>generateRetainedScalarArray (.index (2*r)) initial.val.after _
    initial.val.bounded initial.val.state.tailsOwned.2 r
    (by have c:=initial.val.cursor_eq;omega)
    (fun i=>Comp.emit .wordAdd (⟨i.val,by omega⟩ : Fin (2*r)))
  let parents:=Comp.invoke fun _=>generateRetainedScalarArray .word roots.val.after _
    roots.val.live_bounded roots.val.owned.2 nodeCount.val
    (by have c:=initial.val.cursor_eq;have a:=roots.val.after_cursor;omega)
    (fun _=>Comp.pure (0:ℕ))
  let weights:=Comp.invoke fun _=>generateRetainedScalarArray .real parents.val.after _
    parents.val.live_bounded parents.val.owned.2 nodeCount.val
    (by have c:=initial.val.cursor_eq;have a:=roots.val.after_cursor;have b:=parents.val.after_cursor;omega)
    (fun _=>Comp.pure (0:ℝ))
  let bands:=Comp.invoke fun _=>generateRetainedScalarArray .word weights.val.after _
    weights.val.live_bounded weights.val.owned.2 nodeCount.val
    (by have c:=initial.val.cursor_eq;have a:=roots.val.after_cursor;have b:=parents.val.after_cursor
        have w:=weights.val.after_cursor;omega) (fun _=>Comp.pure (0:ℕ))
  let selected:=Comp.invoke fun _=>generateRetainedScalarArray .word bands.val.after _
    bands.val.live_bounded bands.val.owned.2 r
    (by have c:=initial.val.cursor_eq;have a:=roots.val.after_cursor;have b:=parents.val.after_cursor
        have w:=weights.val.after_cursor;have d:=bands.val.after_cursor;omega) (fun _=>Comp.pure (0:ℕ))
  let uf:=(((((RoutingUFColumns.ofState initial.val.state).extend roots.val).extend parents.val).extend weights.val).extend bands.val).extend selected.val
  let nodeBase:=Comp.emit .wordAdd (r+0)
  let selectedCount:=Comp.emit .wordAdd (0+0)
  let current : RoutingMergeColumns capacity r _ :={
    uf:=uf
    componentNode:=roots.val.table
    parentCode:=routingArrayView parents.val.table nodeCountEq
    mergeWeight:=routingArrayView weights.val.table nodeCountEq
    mergeBand:=routingArrayView bands.val.table nodeCountEq
    selectedRow:=selected.val.table
    componentOwned:=selected.val.preserveOwnership _ (bands.val.preserveOwnership _
      (weights.val.preserveOwnership _ (parents.val.preserveOwnership _ roots.val.owned)))
    parentOwned:=routingArrayView_owned _ nodeCountEq (selected.val.preserveOwnership _
      (bands.val.preserveOwnership _ (weights.val.preserveOwnership _ parents.val.owned)))
    weightOwned:=routingArrayView_owned _ nodeCountEq (selected.val.preserveOwnership _
      (bands.val.preserveOwnership _ weights.val.owned))
    bandOwned:=routingArrayView_owned _ nodeCountEq (selected.val.preserveOwnership _ bands.val.owned)
    selectedOwned:=selected.val.owned
    separate:=by
      simp only [routingArrayView_span,uf,RoutingUFColumns.extend_spans]
      simp only [RoutingUFColumns.spans,RoutingUFColumns.ofState]
      rw [initial.val.state_spans]
      exact selected.val.owned.2.sublist (List.sublist_append_left _ live)
    nodeCapacity:=nodeCount.val
    nodeCapacity_eq:=nodeCountEq
    nodeBase:=nodeBase.val
    nodeBase_eq:=by simp only [nodeBase,Comp.emit_val,Nat.add_zero]
    selectedCount:=selectedCount.val }
  exact ⟨{
    ufCompSpan:=initial.val.compSpan,ufNextSpan:=initial.val.nextSpan,ufSizeSpan:=initial.val.sizeSpan
    ufHeadSpan:=initial.val.headSpan,ufTailSpan:=initial.val.tailSpan,nodeSpan:=roots.val.table.span
    parentSpan:=parents.val.table.span,weightSpan:=weights.val.table.span,bandSpan:=bands.val.table.span
    selectedSpan:=selected.val.table.span,after:=selected.val.after,current:=current
    uf_initial:=by
      have start : (RoutingUFColumns.ofState initial.val.state).Refines (slInit r) :=⟨initial.val.state,rfl⟩
      exact RoutingUFColumns.extend_refines _ _
        (RoutingUFColumns.extend_refines _ _ (RoutingUFColumns.extend_refines _ _
          (RoutingUFColumns.extend_refines _ _ (RoutingUFColumns.extend_refines _ _ start roots.val) parents.val)
            weights.val) bands.val) selected.val
    selected_zero:=rfl
    node_initial:=by
      intro i
      have h:=generateRetainedScalarArray_at (.index (2*r)) initial.val.after _
        initial.val.bounded initial.val.state.tailsOwned.2 r (by have c:=initial.val.cursor_eq;omega)
        (fun i=>Comp.emit .wordAdd (⟨i.val,by omega⟩ : Fin (2*r))) i
      exact congrArg Fin.val h
    parent_initial:=by
      intro i
      let j : Fin nodeCount.val:=⟨i.val,by rw [nodeCountEq];exact i.isLt⟩
      exact generateRetainedScalarArray_at .word roots.val.after _ roots.val.live_bounded roots.val.owned.2
        nodeCount.val _ (fun _=>Comp.pure (0:ℕ)) j
    weight_initial:=by
      intro i
      let j : Fin nodeCount.val:=⟨i.val,by rw [nodeCountEq];exact i.isLt⟩
      exact generateRetainedScalarArray_at .real parents.val.after _ parents.val.live_bounded parents.val.owned.2
        nodeCount.val _ (fun _=>Comp.pure (0:ℝ)) j
    band_initial:=by
      intro i
      let j : Fin nodeCount.val:=⟨i.val,by rw [nodeCountEq];exact i.isLt⟩
      exact generateRetainedScalarArray_at .word weights.val.after _ weights.val.live_bounded weights.val.owned.2
        nodeCount.val _ (fun _=>Comp.pure (0:ℕ)) j
    bounded:=selected.val.live_bounded
    cursor_eq:=by
      have c:=initial.val.cursor_eq;have a:=roots.val.after_cursor;have b:=parents.val.after_cursor
      have w:=weights.val.after_cursor;have d:=bands.val.after_cursor;have z:=selected.val.after_cursor;omega },
    initial.trace++nodeCount.trace++roots.trace++parents.trace++weights.trace++bands.trace++selected.trace++nodeBase.trace++selectedCount.trace⟩

end SSSP.Routing
