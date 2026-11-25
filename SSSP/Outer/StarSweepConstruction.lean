import SSSP.Outer.OuterBottleneckSystemCost
import SSSP.Outer.StarSeedConstruction
import SSSP.Outer.RetainedBlockOrder
import SSSP.Outer.RetainedCrossEdges
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Build the weighted block graph, its order, endpoint offers and execute the
MST closures and cross-block relaxations in that order. -/
noncomputable def buildIncomingStarValues
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) :
    Comp (Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) :=
  Comp.bind (certifiedBlockCrossEdges D cert hmst false) fun es =>
  Comp.bind (buildOuterBlockRepresentatives D cert hmst) fun reps =>
  Comp.bind (retainedForwardBlockOrder D cert hmst) fun order =>
  Comp.bind (buildIncomingStarSeeds D cert hmst) fun seed =>
    (retainedForwardSystem D cert hmst trees htrees reps.val reps.property es).sweep order seed

noncomputable def buildOutgoingStarValues
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) :
    Comp (Fin (reverseMacroFreeWeightedGraph D cert hmst).k → WithTop ℝ) :=
  Comp.bind (certifiedBlockCrossEdges D cert hmst true) fun es =>
  Comp.bind (buildOuterBlockRepresentatives D cert hmst) fun reps =>
  Comp.bind (retainedReverseBlockOrder D cert hmst) fun order =>
  Comp.bind (buildOutgoingStarSeeds D cert hmst) fun seed =>
    (retainedReverseSystem D cert hmst trees htrees reps.val reps.property es).sweep order seed

set_option maxHeartbeats 0 in
theorem buildIncomingStarValues_spec
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) :
    ∀ v lo, lo ≤ (buildIncomingStarValues D cert hmst trees htrees).val v ↔
      ∀ s (p : (macroFreeWeightedGraph D cert hmst).Walk s v),
        lo ≤ carryBottleneck p ((buildIncomingStarSeeds D cert hmst).val s) := by
  simp only [buildIncomingStarValues, Comp.bind_val', retainedForwardBlockOrder_val]
  exact forwardOuterBlockOrder_correct D cert hmst trees htrees _ _ _ (incomingStarSeeds_nonneg D cert hmst)

set_option maxHeartbeats 0 in
theorem buildOutgoingStarValues_spec
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) :
    ∀ v lo, lo ≤ (buildOutgoingStarValues D cert hmst trees htrees).val v ↔
      ∀ s (p : (reverseMacroFreeWeightedGraph D cert hmst).Walk s v),
        lo ≤ carryBottleneck p ((buildOutgoingStarSeeds D cert hmst).val s) := by
  simp only [buildOutgoingStarValues, Comp.bind_val', retainedReverseBlockOrder_val]
  exact reverseOuterBlockOrder_correct D cert hmst trees htrees _ _ _ (outgoingStarSeeds_nonneg D cert hmst)

set_option maxHeartbeats 0 in
theorem buildOuterBlockRepresentatives_cost :
    (buildOuterBlockRepresentatives D cert hmst).cost ≤ 18 * G.n := by
  have hc := buildBlockRepresentatives_cost (outerBlockOfIndex D cert hmst) (outerBlockOfIndex_surjective D cert hmst)
  have hk := augNumBlocks_le D cert hmst
  have hn := card_augState_le D cert hmst
  change (buildOuterBlockRepresentatives D cert hmst).cost = augNumBlocks D cert hmst + 2 * Fintype.card (AugState D cert hmst) at hc
  omega

set_option maxHeartbeats 0 in
theorem buildIncomingStarValues_cost
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) :
    (buildIncomingStarValues D cert hmst trees htrees).cost ≤ 2000 * (G.m + G.n) := by
  have hg := buildMacroFreeWeightedGraph_cost D cert hmst
  have hq := buildOuterQuotient_cost D cert hmst false
  have hk := augNumBlocks_le D cert hmst
  have ha := outerArcList_length_le D cert hmst
  have hc := buildBlockCrossEdges_cost D cert hmst false
  have hr := buildOuterBlockRepresentatives_cost D cert hmst
  have ho := forwardOuterBlockOrder_cost D cert hmst
  have hs := buildIncomingStarSeeds_cost D cert hmst
  have hw := outerForwardSweep_cost D cert hmst trees htrees
    (buildOuterBlockRepresentatives D cert hmst).val.val (buildOuterBlockRepresentatives D cert hmst).val.property
    (buildIncomingStarSeeds D cert hmst).val
  simp only [buildIncomingStarValues, Comp.bind_cost', Comp.bind_val', retainedForwardBlockOrder_cost, retainedForwardBlockOrder_val, retainedForwardSystem_eq]
  change (buildBlockCrossEdges D cert hmst false).cost +
    ((buildOuterBlockRepresentatives D cert hmst).cost +
    ((buildOuterQuotient D cert hmst false).cost + (forwardOuterBlockOrder D cert hmst).cost +
    ((buildIncomingStarSeeds D cert hmst).cost +
    ((outerForwardBottleneckSystem D cert hmst trees htrees
      (buildOuterBlockRepresentatives D cert hmst).val.val
      (buildOuterBlockRepresentatives D cert hmst).val.property).sweep
      (forwardOuterBlockOrder D cert hmst).val (buildIncomingStarSeeds D cert hmst).val).cost))) ≤ _
  omega

set_option maxHeartbeats 0 in
theorem buildOutgoingStarValues_cost
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) :
    (buildOutgoingStarValues D cert hmst trees htrees).cost ≤ 2000 * (G.m + G.n) := by
  have hg := buildReverseMacroFreeWeightedGraph_cost D cert hmst
  have hq := buildOuterQuotient_cost D cert hmst true
  have hk := augNumBlocks_le D cert hmst
  have ha := outerArcList_length_le D cert hmst
  have hc := buildBlockCrossEdges_cost D cert hmst true
  have hr := buildOuterBlockRepresentatives_cost D cert hmst
  have ho := reverseOuterBlockOrder_cost D cert hmst
  have hs := buildOutgoingStarSeeds_cost D cert hmst
  have hw := outerReverseSweep_cost D cert hmst trees htrees
    (buildOuterBlockRepresentatives D cert hmst).val.val (buildOuterBlockRepresentatives D cert hmst).val.property
    (buildOutgoingStarSeeds D cert hmst).val
  simp only [buildOutgoingStarValues, Comp.bind_cost', Comp.bind_val', retainedReverseBlockOrder_cost, retainedReverseBlockOrder_val, retainedReverseSystem_eq]
  change (buildBlockCrossEdges D cert hmst true).cost +
    ((buildOuterBlockRepresentatives D cert hmst).cost +
    ((buildOuterQuotient D cert hmst true).cost + (reverseOuterBlockOrder D cert hmst).cost +
    ((buildOutgoingStarSeeds D cert hmst).cost +
    ((outerReverseBottleneckSystem D cert hmst trees htrees
      (buildOuterBlockRepresentatives D cert hmst).val.val
      (buildOuterBlockRepresentatives D cert hmst).val.property).sweep
      (reverseOuterBlockOrder D cert hmst).val (buildOutgoingStarSeeds D cert hmst).val).cost))) ≤ _
  omega

end SSSP.Outer
