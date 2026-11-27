import SSSP.Routing.RetainedRoutingSelectedDecode
import SSSP.Routing.RetainedRoutingMergeStepRefinement

/-! Exact erased provenance of selected row IDs. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingMergeSelectedRefines {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r) : Prop where
  bounded : ∀i∈routingSelectedWords state,i<count
  pairs : (routingSelectedPairs readEvent state).reverse=reference.forestRev

 theorem routingMergeStep_selected {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) (selected : RoutingMergeSelectedRefines readEvent state reference)
    (row : Fin count) :
    RoutingMergeSelectedRefines readEvent
      (state.step (readEvent row).val.source (readEvent row).val.target (readEvent row).val.weight (readEvent row).val.band row).val
      (routingKruskalStep reference (readEvent row).val) :=by
  refine ⟨routingMergeStep_selected_bound _ _ _ _ _ _ selected.bounded,?_⟩
  obtain ⟨typed,same⟩:=core.uf
  have metadata:=RoutingUFColumns.unite_metadata typed (readEvent row).val.source (readEvent row).val.target
  rw [same] at metadata
  have oldFlag : (slUnion reference.uf (readEvent row).val.source (readEvent row).val.target).val.1=
      (state.uf.unite (readEvent row).val.source (readEvent row).val.target).val.merged :=
    (congrArg (fun triple : Bool×Fin r×Fin r=>triple.1) metadata).symm
  rw [routingMergeStep_selected_pairs]
  cases merged : (state.uf.unite (readEvent row).val.source (readEvent row).val.target).val.merged with
  | false=>
    have oldFalse:=oldFlag.trans merged
    simp only [Bool.false_eq_true,false_and,↓reduceIte,selected.pairs,
      routingKruskalStep,oldFalse]
  | true=>
    have oldTrue:=oldFlag.trans merged
    by_cases room : state.selectedCount<state.nodeBase
    · have bound : reference.nextNode<2*r :=by
        have baseEq:=state.nodeBase_eq
        have nextEq:=core.nextNode
        omega
      simp only [room,true_and,↓reduceIte,List.reverse_append,List.reverse_singleton,selected.pairs,
        routingKruskalStep,oldTrue,↓reduceDIte,bound,routingKruskalMerged,List.singleton_append]
    · have bound : ¬reference.nextNode<2*r :=by
        have baseEq:=state.nodeBase_eq
        have nextEq:=core.nextNode
        omega
      simp only [room,and_false,↓reduceIte,selected.pairs,routingKruskalStep,oldTrue,↓reduceDIte,bound]

end SSSP.Routing
