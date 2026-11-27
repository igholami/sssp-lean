import SSSP.Routing.RetainedRoutingSelectedRead

/-! Erased event-list view for paper proofs; executed consumers call the
charged indexed reader and never materialize this list. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 noncomputable def routingSelectedEvents {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) : List (RoutingMergeEvent r) :=
  (List.finRange state.selectedCount).map fun i=>(readRoutingSelectedEvent readEvent state reference core selected i).val

 theorem routingSelectedWords_reader {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) :
    routingSelectedWords state=(List.finRange state.selectedCount).map
      (fun i=>(readRoutingSelectedRow readEvent state reference core selected i).val.val) :=by
  apply List.ext_getElem
  · simp only [routingSelectedWords,List.length_take,Array.length_toList,state.selectedRow.size_eq,
      Nat.min_eq_left core.count_le,List.length_map,List.length_finRange]
  · intro i hi hj
    simp only [routingSelectedWords,List.getElem_take,Array.getElem_toList,List.getElem_map,
      List.getElem_finRange,readRoutingSelectedRow_val,Fin.val_cast]

 theorem routingSelectedEvents_pairs {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) :
    (routingSelectedEvents readEvent state reference core selected).map (fun event=>(event.source,event.target))=
      routingSelectedPairs readEvent state :=by
  unfold routingSelectedEvents routingSelectedPairs
  rw [routingSelectedWords_reader readEvent state reference core selected,List.filterMap_map,List.map_map]
  symm
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro i member
  have decoded:=routingDecodeSelectedRow_at readEvent (readRoutingSelectedRow readEvent state reference core selected i).val
  simpa only [Function.comp_apply,readRoutingSelectedEvent,Comp.invoke_val] using decoded

 theorem routingSelectedEvents_paper {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) :
    (routingSelectedEvents readEvent state reference core selected).map (fun event=>(event.source,event.target))=
      reference.forestRev.reverse :=by
  rw [routingSelectedEvents_pairs]
  have same:=congrArg List.reverse selected.pairs
  simpa only [List.reverse_reverse] using same

 theorem routingSelectedEvents_length {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (selected : RoutingMergeSelectedRefines readEvent state reference) :
    (routingSelectedEvents readEvent state reference core selected).length=state.selectedCount :=by
  simp only [routingSelectedEvents,List.length_map,List.length_finRange]

end SSSP.Routing
