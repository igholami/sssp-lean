import SSSP.Routing.RetainedRoutingSelectedRefinement
import SSSP.Routing.RetainedRoutingMergePassRefinement

/-! Selected prefix provenance for the entire actual merge-event pass. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem buildRoutingMergeColumns_selected {capacity r count : ℕ}
    (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+30+13*r≤capacity) :
    RoutingMergeSelectedRefines readEvent (buildRoutingMergeColumns r before live bounded disjoint space).val.current (kruskalInit r) :=by
  let data:=(buildRoutingMergeColumns r before live bounded disjoint space).val
  change RoutingMergeSelectedRefines readEvent data.current (kruskalInit r)
  refine ⟨?_,?_⟩
  · simp only [routingSelectedWords,data.selected_zero,List.take_zero,List.not_mem_nil,false_implies,implies_true]
  · simp only [routingSelectedPairs,routingSelectedWords,data.selected_zero,List.take_zero,List.filterMap_nil,List.reverse_nil]
    rfl

 theorem runRoutingMergePass_selected {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (fuel cursor : ℕ) (bounds : cursor+fuel≤count)
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) (selected : RoutingMergeSelectedRefines readEvent state reference)
    {E : Finset (Sym2 (Fin r))} (inv : SLInv E reference.uf) :
    RoutingMergeSelectedRefines readEvent (runRoutingMergePass readEvent fuel cursor bounds state).val
      (routingKruskalPassReference readEvent fuel cursor bounds reference) :=by
  induction fuel generalizing cursor state reference E with
  | zero=>
    rw [runRoutingMergePass]
    simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,routingKruskalPassReference] using selected
  | succ fuel ih=>
    let i : Fin count:=⟨cursor,by omega⟩
    let event:=(readEvent i).val
    let next:=routingKruskalStep reference event
    have nextInv : SLInv (insert s(event.source,event.target) E) next.uf :=by
      rw [routingKruskalStep_uf reference inv event]
      exact (slUnion_spec inv event.source event.target).1
    have nextCore:=routingMergeStep_core state reference core inv event i
    have nextSelected:=routingMergeStep_selected readEvent state reference core selected i
    have tail:=ih (cursor+1) (by omega) (state.step event.source event.target event.weight event.band i).val
      next nextCore nextSelected nextInv
    rw [runRoutingMergePass]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
      decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val,Comp.emit_val,Nat.add_sub_cancel]
    exact tail

end SSSP.Routing
