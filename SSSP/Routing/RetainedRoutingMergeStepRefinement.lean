import SSSP.Routing.RetainedRoutingMergeNoMerge
import SSSP.Routing.RetainedRoutingMergeCapacity
import SSSP.Routing.RetainedRoutingMergeSuccess

/-! Ordinary reference step for transferring existing Kruskal mathematics to
actual scalar columns. This module contains no executed semantic constructor. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def routingKruskalStep {r : ℕ} (reference : KruskalState r)
    (event : RoutingMergeEvent r) : KruskalState r :=
  let result:=(slUnion reference.uf event.source event.target).val
  if result.1 then
    if room : reference.nextNode<2*r then
      routingKruskalMerged reference event.source event.target ⟨reference.nextNode,room⟩ event.weight event.band
    else {reference with uf:=result.2.2.2}
  else reference

 theorem routingKruskalStep_uf {r : ℕ} (reference : KruskalState r) {E : Finset (Sym2 (Fin r))}
    (inv : SLInv E reference.uf) (event : RoutingMergeEvent r) :
    (routingKruskalStep reference event).uf=(slUnion reference.uf event.source event.target).val.2.2.2 :=by
  unfold routingKruskalStep
  dsimp only
  split_ifs with merged room
  · rfl
  · rfl
  · exact ((slUnion_spec inv event.source event.target).2.2.1 (Bool.eq_false_of_not_eq_true merged)).symm

 theorem routingMergeStep_core {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) {E : Finset (Sym2 (Fin r))}
    (inv : SLInv E reference.uf) (event : RoutingMergeEvent r) (row : Fin count) :
    RoutingMergeCoreRefines (state.step event.source event.target event.weight event.band row).val
      (routingKruskalStep reference event) :=by
  obtain ⟨typed,same⟩:=core.uf
  have metadata:=RoutingUFColumns.unite_metadata typed event.source event.target
  rw [same] at metadata
  have oldFlag : (slUnion reference.uf event.source event.target).val.1=
      (state.uf.unite event.source event.target).val.merged :=by
    exact (congrArg (fun triple : Bool×Fin r×Fin r=>triple.1) metadata).symm
  cases merged : (state.uf.unite event.source event.target).val.merged with
  | false=>
    have oldFalse:=oldFlag.trans merged
    have post:=routingMergeStep_noMerge state reference core inv event.source event.target event.weight event.band row merged
    simpa only [routingKruskalStep,oldFalse,Bool.false_eq_true,↓reduceIte] using post
  | true=>
    have oldTrue:=oldFlag.trans merged
    by_cases room : state.selectedCount<state.nodeBase
    · have bound : reference.nextNode<2*r :=by
        have baseEq:=state.nodeBase_eq
        have nextEq:=core.nextNode
        omega
      obtain ⟨node,node_eq,post⟩:=routingMergeStep_success state reference core inv
        event.source event.target event.weight event.band row merged room
      have sameNode : node=(⟨reference.nextNode,bound⟩ : Fin (2*r)) :=Fin.ext node_eq
      rw [sameNode] at post
      simpa only [routingKruskalStep,oldTrue,↓reduceIte,↓reduceDIte,bound] using post
    · have bound : ¬reference.nextNode<2*r :=by
        have baseEq:=state.nodeBase_eq
        have nextEq:=core.nextNode
        omega
      have post:=routingMergeStep_capacity state reference core inv event.source event.target event.weight event.band row merged room
      simpa only [routingKruskalStep,oldTrue,↓reduceIte,↓reduceDIte,bound] using post

end SSSP.Routing
