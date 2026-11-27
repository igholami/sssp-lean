import SSSP.Routing.RetainedRoutingMergeRun
import SSSP.Routing.RetainedRoutingMergePaperRefinement

/-! The complete actual scalar execution inherits the paper Kruskal semantics
through ordinary erased proofs, without executing its functional state. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem buildRoutingMergeRun_core {capacity r count : ℕ}
    (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (w : Sym2 (Fin r)→ℝ)
    (weights : ∀i,(readEvent i).val.weight=w s((readEvent i).val.source,(readEvent i).val.target))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+30+13*r≤capacity) :
    RoutingMergeCoreRefines (buildRoutingMergeRun readEvent before live bounded disjoint space).val.current
      (kruskalLoop w (kruskalInit r) (routingKruskalRows readEvent count 0 (by omega))).val :=by
  let initial:=buildRoutingMergeColumns r before live bounded disjoint space
  have initialCore:=buildRoutingMergeColumns_core r before live bounded disjoint space
  have finalCore:=(runRoutingMergePass_core readEvent count 0 (by omega) initial.val.current
    (kruskalInit r) initialCore (slInit_inv r)).2
  rw [routingKruskalPass_paper readEvent w weights] at finalCore
  unfold buildRoutingMergeRun
  simp only [Comp.invoke_val]
  exact finalCore

end SSSP.Routing
