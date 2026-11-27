import SSSP.Routing.RetainedRoutingMergePass
import SSSP.Routing.RetainedRoutingUFPassAnalysis

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem runRoutingMergePass_cost_reference {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (fuel cursor : ℕ) (bounds : cursor+fuel≤count)
    (state : RoutingMergeColumns capacity r live) :
    (runRoutingMergePass readEvent fuel cursor bounds state).cost≤
      (runRetainedRoutingUFPass (mergeEventEndpoints readEvent) fuel cursor bounds state.uf).cost+39*fuel :=by
  induction fuel generalizing cursor state with
  | zero=>
    rw [runRoutingMergePass,runRetainedRoutingUFPass]
    simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    let i : Fin count:=⟨cursor,by omega⟩
    let event:=(readEvent i).val
    let updated:=state.step event.source event.target event.weight event.band i
    have tail:=ih (cursor+1) (by omega) updated.val
    rw [RoutingMergeColumns.step_uf] at tail
    have stepBound:=RoutingMergeColumns.step_cost state event.source event.target event.weight event.band i
    rw [runRoutingMergePass,runRetainedRoutingUFPass]
    simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.invoke_val,Comp.emit_val,Nat.add_sub_cancel]
    simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,Comp.emit,
      mergeEventEndpoints] at tail stepBound ⊢
    dsimp only [i,event,updated] at tail stepBound
    omega

 theorem runRoutingMergePass_analysis {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (B : ℕ) (body : ∀i,(readEvent i).cost≤B)
    (fuel cursor : ℕ) (bounds : cursor+fuel≤count)
    (state : RoutingMergeColumns capacity r live) (reference : SmallLargeUF r)
    (E : Finset (Sym2 (Fin r))) (refines : state.uf.Refines reference) (inv : SLInv E reference) :
    ∃next : SmallLargeUF r,
      SLInv (routingUFPassEdges (mergeEventEndpoints readEvent) fuel cursor bounds E) next ∧
      (runRoutingMergePass readEvent fuel cursor bounds state).val.uf.Refines next ∧
      (runRoutingMergePass readEvent fuel cursor bounds state).cost+16*slPotential next≤
        (B+102)*fuel+16*slPotential reference+2 :=by
  obtain ⟨next,nextInv,nextRefines,nextCost⟩:=runRetainedRoutingUFPass_analysis (mergeEventEndpoints readEvent)
    B body fuel cursor bounds state.uf reference E refines inv
  refine ⟨next,nextInv,?_,?_⟩
  · rw [runRoutingMergePass_uf]
    exact nextRefines
  · have cost:=runRoutingMergePass_cost_reference readEvent fuel cursor bounds state
    have arithmetic : (B+102)*fuel=(B+63)*fuel+39*fuel :=by ring
    rw [arithmetic]
    omega

end SSSP.Routing
