import SSSP.Routing.RetainedRoutingUFUnionAnalysis

/-! Forward union pass over an actual indexed endpoint reader. The callback's
trace is retained, as are loop control, source invocation and union invocation.
No source list or historical function state is constructed by this loop. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def runRetainedRoutingUFPass {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEdge : Fin count→Comp (Fin r×Fin r)) (fuel cursor : ℕ) (bounds : cursor+fuel≤count)
    (state : RoutingUFColumns capacity r live) : Comp (RoutingUFColumns capacity r live) :=
  (Comp.wordZeroGuard fuel).bind fun guard=>
  if stopped : guard.val=true then Comp.pure state else
    have positive : 0<fuel :=by
      by_contra not
      have zero : fuel=0 :=by omega
      exact stopped (by rw [guard.property,zero];rfl)
    let edge:=Comp.invoke fun _=>readEdge ⟨cursor,by omega⟩
    let united:=Comp.invoke fun _=>state.unite edge.val.1 edge.val.2
    let next:=Comp.emit .wordAdd (cursor+1)
    let remaining:=Comp.emit .wordSub (fuel-1)
    let tail:=runRetainedRoutingUFPass readEdge remaining.val next.val (by
      change cursor+1+(fuel-1)≤count;omega) united.val.current
    ⟨tail.val,edge.trace++united.trace++next.trace++remaining.trace++[Op.call]++tail.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega

/-- Erased exact edge-set recurrence of the endpoint reader. -/
def routingUFPassEdges {r count : ℕ} (readEdge : Fin count→Comp (Fin r×Fin r))
    (fuel cursor : ℕ) (bounds : cursor+fuel≤count) (edges : Finset (Sym2 (Fin r))) : Finset (Sym2 (Fin r)) :=
  match fuel with
  | 0=>edges
  | k+1=>
    let edge:=(readEdge ⟨cursor,by omega⟩).val
    routingUFPassEdges readEdge k (cursor+1) (by omega) (insert s(edge.1,edge.2) edges)

end SSSP.Routing
