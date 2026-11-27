import SSSP.Routing.RetainedRoutingSelectedRefinement

/-! Executed selected-stream readers. A selected row ID is loaded from its
actual scalar prefix; the proof only certifies that this returned word is a
valid source index. The event callback is then actually invoked at that word. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

@[inline] noncomputable def readRoutingSelectedRow {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) (i : Fin state.selectedCount) : Comp (Fin count) :=by
  let position : Fin r:=⟨i.val,lt_of_lt_of_le i.isLt core.count_le⟩
  let word:=readRetainedScalar state.selectedRow state.selectedOwned position
  have member : word.val∈routingSelectedWords state :=by
    have hi : i.val<(routingSelectedWords state).length :=by
      simpa only [routingSelectedWords,List.length_take,Array.length_toList,state.selectedRow.size_eq,
        Nat.min_eq_left core.count_le] using i.isLt
    have present:=List.getElem_mem hi
    simpa only [routingSelectedWords,List.getElem_take,Array.getElem_toList,word,readRetainedScalar_val] using present
  exact ⟨⟨word.val,selected.bounded word.val member⟩,word.trace⟩

 theorem readRoutingSelectedRow_cost {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) (i : Fin state.selectedCount) :
    (readRoutingSelectedRow readEvent state reference core selected i).cost=4 :=readRetainedScalar_cost state.selectedRow state.selectedOwned ⟨i.val,lt_of_lt_of_le i.isLt core.count_le⟩

 theorem readRoutingSelectedRow_val {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) (i : Fin state.selectedCount) :
    (readRoutingSelectedRow readEvent state reference core selected i).val.val=
      state.selectedRow.cells[i.val]'(by rw [state.selectedRow.size_eq];exact lt_of_lt_of_le i.isLt core.count_le) :=by
  unfold readRoutingSelectedRow
  exact readRetainedScalar_val state.selectedRow state.selectedOwned ⟨i.val,lt_of_lt_of_le i.isLt core.count_le⟩

/-- The executable command is independent of the erased mathematical state
chosen to certify the very same physical prefix. -/
 theorem readRoutingSelectedRow_reference_irrel {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (a b : KruskalState r) (ca : RoutingMergeCoreRefines state a) (cb : RoutingMergeCoreRefines state b)
    (sa : RoutingMergeSelectedRefines readEvent state a) (sb : RoutingMergeSelectedRefines readEvent state b)
    (i : Fin state.selectedCount) :
    readRoutingSelectedRow readEvent state a ca sa i=readRoutingSelectedRow readEvent state b cb sb i :=rfl

noncomputable def readRoutingSelectedEvent {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) (i : Fin state.selectedCount) : Comp (RoutingMergeEvent r) :=
  let row:=readRoutingSelectedRow readEvent state reference core selected i
  let event:=Comp.invoke fun _=>readEvent row.val
  ⟨event.val,row.trace++event.trace⟩

 theorem readRoutingSelectedEvent_cost {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) (i : Fin state.selectedCount) :
    (readRoutingSelectedEvent readEvent state reference core selected i).cost=
      5+(readEvent (readRoutingSelectedRow readEvent state reference core selected i).val).cost :=by
  unfold readRoutingSelectedEvent
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  have h:=readRoutingSelectedRow_cost readEvent state reference core selected i
  simp only [Comp.cost] at h
  omega

end SSSP.Routing
