import SSSP.Routing.RetainedRoutingBandStep

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingBandColumns
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

 theorem reset_cost (cursor : Fin n) (state : RoutingBandColumns capacity n cursor.val live)
    (exponent : ℕ) (weight : ℝ) : (reset cursor state exponent weight).cost=5*exponent+12 :=by
  unfold reset
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  change 1+(Comp.doubleReal exponent weight).cost+
    (writeRetainedScalar state.anchors state.anchorsOwned _ weight).cost+
    (writeRetainedScalar state.assigned state.assignedOwned cursor state.used).cost+1=_
  rw [Comp.doubleReal_cost,writeRetainedScalar_cost,writeRetainedScalar_cost]
  omega

 theorem process_cost (cursor : Fin n) (state : RoutingBandColumns capacity n cursor.val live)
    (exponent : ℕ) (weight : ℝ) : (process cursor state exponent weight).cost≤5*exponent+17 :=by
  have resetBound:=reset_cost cursor state exponent weight
  unfold process
  dsimp only
  split_ifs
  all_goals simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,
    Comp.emit,Comp.realLt,Comp.wordZeroGuard_trace,writeRetainedScalar]
  all_goals simp only [Comp.cost] at resetBound
  all_goals omega

end RoutingBandColumns
end SSSP.Routing
