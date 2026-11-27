import SSSP.Routing.RetainedRoutingMergeStepRefinement
import SSSP.Routing.RetainedRoutingMergePass

/-! Erased exact interpretation of the executed merge loop. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def routingKruskalPassReference {r count : ℕ}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (fuel cursor : ℕ) (bounds : cursor+fuel≤count)
    (reference : KruskalState r) : KruskalState r :=
  match fuel with
  | 0=>reference
  | k+1=>routingKruskalPassReference readEvent k (cursor+1) (by omega)
      (routingKruskalStep reference (readEvent ⟨cursor,by omega⟩).val)

 theorem runRoutingMergePass_core {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (fuel cursor : ℕ) (bounds : cursor+fuel≤count)
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) {E : Finset (Sym2 (Fin r))}
    (inv : SLInv E reference.uf) :
    let final:=routingKruskalPassReference readEvent fuel cursor bounds reference
    SLInv (routingUFPassEdges (mergeEventEndpoints readEvent) fuel cursor bounds E) final.uf ∧
      RoutingMergeCoreRefines (runRoutingMergePass readEvent fuel cursor bounds state).val final :=by
  induction fuel generalizing cursor state reference E with
  | zero=>
    refine ⟨inv,?_⟩
    rw [runRoutingMergePass]
    simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,routingKruskalPassReference] using core
  | succ fuel ih=>
    let i : Fin count:=⟨cursor,by omega⟩
    let event:=(readEvent i).val
    let next:=routingKruskalStep reference event
    have nextInv : SLInv (insert s(event.source,event.target) E) next.uf :=by
      rw [routingKruskalStep_uf reference inv event]
      exact (slUnion_spec inv event.source event.target).1
    have nextCore:=routingMergeStep_core state reference core inv event i
    have tail:=ih (cursor+1) (by omega) (state.step event.source event.target event.weight event.band i).val
      next nextCore nextInv
    refine ⟨tail.1,?_⟩
    rw [runRoutingMergePass]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
      decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val,Comp.emit_val,Nat.add_sub_cancel]
    exact tail.2

end SSSP.Routing
