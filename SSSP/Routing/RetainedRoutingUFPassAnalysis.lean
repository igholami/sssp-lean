import SSSP.Routing.RetainedRoutingUFPass

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem runRetainedRoutingUFPass_analysis {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEdge : Fin count→Comp (Fin r×Fin r)) (B : ℕ) (body : ∀i,(readEdge i).cost≤B)
    (fuel cursor : ℕ) (bounds : cursor+fuel≤count)
    (state : RoutingUFColumns capacity r live) (reference : SmallLargeUF r)
    (E : Finset (Sym2 (Fin r))) (refines : state.Refines reference) (inv : SLInv E reference) :
    ∃next : SmallLargeUF r,
      SLInv (routingUFPassEdges readEdge fuel cursor bounds E) next ∧
      (runRetainedRoutingUFPass readEdge fuel cursor bounds state).val.Refines next ∧
      (runRetainedRoutingUFPass readEdge fuel cursor bounds state).cost+16*slPotential next≤
        (B+63)*fuel+16*slPotential reference+2 :=by
  induction fuel generalizing cursor state reference E with
  | zero=>
    refine ⟨reference,inv,?_,?_⟩
    · rw [runRetainedRoutingUFPass]
      simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val] using refines
    · rw [runRetainedRoutingUFPass,Comp.bind_cost']
      simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_cost]
      omega
  | succ fuel ih=>
    obtain ⟨typed,same⟩:=refines
    subst state
    let i : Fin count:=⟨cursor,by omega⟩
    let edge:=(readEdge i).val
    let united:=((RoutingUFColumns.ofState typed).unite edge.1 edge.2)
    obtain ⟨middle,middleInv,middleRefines,middleCost⟩:=RoutingUFColumns.unite_invariant typed inv edge.1 edge.2
    obtain ⟨next,nextInv,nextRefines,nextCost⟩:=ih (cursor+1) (by omega) united.val.current middle
      (insert s(edge.1,edge.2) E) middleRefines middleInv
    have valueEq : (runRetainedRoutingUFPass readEdge (fuel+1) cursor bounds (RoutingUFColumns.ofState typed)).val=
        (runRetainedRoutingUFPass readEdge fuel (cursor+1) (by omega) united.val.current).val :=by
      rw [runRetainedRoutingUFPass]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
        decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val,Comp.emit_val,Nat.add_sub_cancel]
      rfl
    have costEq : (runRetainedRoutingUFPass readEdge (fuel+1) cursor bounds (RoutingUFColumns.ofState typed)).cost=
        7+(readEdge i).cost+united.cost+
          (runRetainedRoutingUFPass readEdge fuel (cursor+1) (by omega) united.val.current).cost :=by
      rw [runRetainedRoutingUFPass,Comp.bind_cost']
      simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
        decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val,Comp.emit_val,Nat.add_sub_cancel,
        Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,Comp.emit,Comp.wordZeroGuard_trace]
      dsimp only [i,edge,united]
      omega
    refine ⟨next,?_,?_,?_⟩
    · exact nextInv
    · rw [valueEq]
      exact nextRefines
    · rw [costEq]
      have readBound:=body i
      change united.cost+16*slPotential middle≤56+16*slPotential reference at middleCost
      simp only [Nat.mul_succ]
      omega

end SSSP.Routing
