import SSSP.Routing.RetainedRoutingMergeColumns

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingMergeColumns
variable {capacity r count : ℕ} {live : List (ScalarSpan capacity)}

 theorem step_cost (state : RoutingMergeColumns capacity r live)
    (source target : Fin r) (weight : ℝ) (band : ℕ) (row : Fin count) :
    (state.step source target weight band row).cost≤(state.uf.unite source target).cost+39 :=by
  unfold step
  dsimp only
  split_ifs
  all_goals simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,
    Comp.pure,Comp.emit,Comp.wordLt,readRetainedScalar,writeRetainedScalar]
  all_goals omega

end RoutingMergeColumns
end SSSP.Routing
