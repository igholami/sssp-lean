import SSSP.Routing.RetainedDijkstraBetterInvariant
import SSSP.Routing.RetainedDijkstraRelaxation

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.RetainedDijkstraState
open SSSP.Model SSSP.Primitives
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

 theorem relaxEdge_queueInvariant {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (invariant : state.QueueInvariant) (vertex : Fin n) (edge : Fin m) (fromDistance weight : ℝ) :
    (state.relaxEdge vertex edge fromDistance weight).val.QueueInvariant :=by
  rw [relaxEdge_val]
  split_ifs with settled reached improves
  · exact invariant
  · exact state.installBetter_queueInvariant invariant vertex edge _ reached
      (Bool.eq_false_of_not_eq_true settled) (of_decide_eq_true improves)
  · exact invariant
  · exact state.installFirst_queueInvariant invariant vertex edge _
      (Bool.eq_false_of_not_eq_true reached) (Bool.eq_false_of_not_eq_true settled)

 theorem relaxEdge_settled {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (fromDistance weight : ℝ) :
    (state.relaxEdge vertex edge fromDistance weight).val.settled=state.settled :=by
  rw [relaxEdge_val]
  split_ifs <;>rfl

end SSSP.Routing.RetainedDijkstraState
