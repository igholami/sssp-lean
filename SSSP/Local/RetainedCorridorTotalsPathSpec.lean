import SSSP.Local.RetainedCorridorTotalsAncestorSpec
import SSSP.Local.RetainedCorridorMedianFacts

/-! The actual combined walk returns the exact path length and canonical
maximum/tie witness. No distance or bottleneck oracle runs in the algorithm. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n} {capacity : ℕ}
  {live : List (ScalarSpan capacity)}

 theorem walkCorridorTotals_spec_path (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (fuel : ℕ) (x y : Fin G.n) (best : CorridorCandidate G.toMultigraph) (total : ℝ)
    (enough : (treePath T x y).edges≤fuel) :
    CorridorMaximum G.toMultigraph (walkCorridorTotals input fuel x y best total).val.best.id
      (insert best.id (treePath T x y).edgeList.toFinset) ∧
      (walkCorridorTotals input fuel x y best total).val.length=total+D_T T x y :=by
  obtain ⟨a,onPath,onYRoot,onRootX⟩:=treePath_median T x y root
  have ax : (rootedOfTree T root).IsAncestor a x:=by
    apply (rootedAncestor_iff_mem_rootPath T root a x).mpr
    rw [←treePath_reverse T root x,walk_support_reverse_mem]
    exact onRootX
  have ay : (rootedOfTree T root).IsAncestor a y:=
    (rootedAncestor_iff_mem_rootPath T root a y).mpr onYRoot
  have facts:=corridorMedian_facts T root a x y ax ay onPath
  have adequate : corridorDepthBudget (rootedOfTree T root) a x y≤fuel:=by rw [facts.2.1];exact enough
  have result:=walkCorridorTotals_spec_ancestor input fuel x y a best total ax ay
    (corridorLowest_of_path T root a x y onPath) adequate
  constructor
  · have maximum:=result.1
    rw [facts.1] at maximum
    exact maximum
  · linarith only [result.2,facts.2.2]

 theorem walkCorridorTotals_spec_nodeWord (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G.toMultigraph) (total : ℝ) :
    CorridorMaximum G.toMultigraph (walkCorridorTotals input input.graph.nWord x y best total).val.best.id
      (insert best.id (treePath T x y).edgeList.toFinset) ∧
      (walkCorridorTotals input input.graph.nWord x y best total).val.length=total+D_T T x y :=by
  apply walkCorridorTotals_spec_path
  rw [input.graph.nWord_eq]
  exact ((treePath T x y).nodup_edges_lt (treePath_nodup T x y)).le

end SSSP.Local
