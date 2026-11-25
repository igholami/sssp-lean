import SSSP.Outer.OuterBottleneckSystem
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem forwardOuterBlockOrder_cost :
    (forwardOuterBlockOrder D cert hmst).cost ≤ 150 * (G.m + G.n) := by
  have hc := topoSortDAG_cost_le (builtOuterQuotient D cert hmst) (builtOuterQuotient_isDAG D cert hmst)
  have hk := augNumBlocks_le D cert hmst
  have hl := builtOuterQuotient_l_le D cert hmst
  have ha := outerArcList_length_le D cert hmst
  have hn := G.n_pos
  change (forwardOuterBlockOrder D cert hmst).cost ≤ 6 * augNumBlocks D cert hmst + 8 * (builtOuterQuotient D cert hmst).l + 1 at hc
  omega

theorem reverseOuterBlockOrder_cost :
    (reverseOuterBlockOrder D cert hmst).cost ≤ 150 * (G.m + G.n) := by
  have hc := topoSortDAG_cost_le (builtOuterReverseQuotient D cert hmst) (builtOuterReverseQuotient_isDAG D cert hmst)
  have hk := augNumBlocks_le D cert hmst
  have hl := builtOuterReverseQuotient_l_le D cert hmst
  have ha := outerArcList_length_le D cert hmst
  have hn := G.n_pos
  change (reverseOuterBlockOrder D cert hmst).cost ≤ 6 * augNumBlocks D cert hmst + 8 * (builtOuterReverseQuotient D cert hmst).l + 1 at hc
  omega

set_option maxHeartbeats 0 in
theorem outerForwardSweep_cost
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (seed : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) :
    ((outerForwardBottleneckSystem D cert hmst trees htrees reps hreps).sweep
      (forwardOuterBlockOrder D cert hmst).val seed).cost ≤ 800 * (G.m + G.n) := by
  have hp := (topoSortDAG_correct (builtOuterQuotient D cert hmst) (builtOuterQuotient_isDAG D cert hmst)).1
  have hc := (outerForwardBottleneckSystem D cert hmst trees htrees reps hreps).sweep_cost_all _ hp seed
  have hb := outerBlockBudget_sum D cert hmst
  have he := blockCrossEdges_size D cert hmst false
  have ha := outerArcList_length_le D cert hmst
  change _ ≤ (∑ B : Fin (augNumBlocks D cert hmst), (106 * outerBlockCard D cert hmst B + 6)) +
    8 * ∑ B : Fin (augNumBlocks D cert hmst), (blockCrossEdges D cert hmst false B).length at hc
  unfold forwardOuterBlockOrder
  omega

set_option maxHeartbeats 0 in
theorem outerReverseSweep_cost
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (seed : Fin (reverseMacroFreeWeightedGraph D cert hmst).k → WithTop ℝ) :
    ((outerReverseBottleneckSystem D cert hmst trees htrees reps hreps).sweep
      (reverseOuterBlockOrder D cert hmst).val seed).cost ≤ 800 * (G.m + G.n) := by
  have hp := (topoSortDAG_correct (builtOuterReverseQuotient D cert hmst) (builtOuterReverseQuotient_isDAG D cert hmst)).1
  have hc := (outerReverseBottleneckSystem D cert hmst trees htrees reps hreps).sweep_cost_all _ hp seed
  have hb := outerBlockBudget_sum D cert hmst
  have he := blockCrossEdges_size D cert hmst true
  have ha := outerArcList_length_le D cert hmst
  change _ ≤ (∑ B : Fin (augNumBlocks D cert hmst), (106 * outerBlockCard D cert hmst B + 6)) +
    8 * ∑ B : Fin (augNumBlocks D cert hmst), (blockCrossEdges D cert hmst true B).length at hc
  unfold reverseOuterBlockOrder
  omega
end SSSP.Outer
