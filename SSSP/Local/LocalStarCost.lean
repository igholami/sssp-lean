import SSSP.Local.LocalStarConstruction

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n)
  (block : StateVertex P → Fin P.numBlocks) (hblock : ∀ z, block z = P.blockOf z)
  (arcs : List (RadialArcRecord P))
  (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
  (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)

set_option maxHeartbeats 1000000 in
 theorem buildLocalIncomingStarValues_cost :
    (buildLocalIncomingStarValues P index block hblock arcs harcs trees htrees).cost ≤
      109*n + 12*P.numBlocks + 44*arcs.length + 28*G.m + 2 := by
  let graph := radialMacroFreeGraph P index arcs
  let Q := (buildLocalQuotient P block arcs false).val
  let order := topoSortDAG Q (buildLocalQuotient_isDAG P block hblock arcs harcs)
  let seed := buildLocalIncomingStarSeeds P index
  let blocks := radialStoredEmbeddedTreeBlock P index arcs harcs block hblock trees htrees
  have hg := buildRadialMacroFreeGraph_cost P index arcs
  have hq := buildLocalQuotient_cost P block arcs false
  have ho := topoSortDAG_cost_le Q (buildLocalQuotient_isDAG P block hblock arcs harcs)
  have hs := buildLocalIncomingStarSeeds_cost P index
  change seed.cost ≤ n+28*G.m+1 at hs
  have hperm := (topoSortDAG_correct Q (buildLocalQuotient_isDAG P block hblock arcs harcs)).1
  have hw := runTreeBlockSweep_cost graph (fun i => block (index.symm i)) blocks order.val hperm seed.val
  have hgl : graph.l ≤ arcs.length := by
    change (filterRadialMacroFreeArcs arcs).val.length ≤ _
    rw [filterRadialMacroFreeArcs_val]
    exact List.length_filter_le _ _
  have hql : Q.l ≤ arcs.length := by
    change (filterLocalQuotientArcs P block arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  change order.cost ≤ 6*P.numBlocks+8*Q.l+1 at ho
  change (runTreeBlockSweep graph (fun i => block (index.symm i)) blocks order.val seed.val).cost ≤
    107*n+5*P.numBlocks+19*graph.l at hw
  simp only [buildLocalIncomingStarValues, Comp.cost, List.length_append]
  change (buildRadialMacroFreeGraph P index arcs).cost +
    (buildLocalQuotient P block arcs false).cost + order.cost + seed.cost +
    (runTreeBlockSweep graph (fun i => block (index.symm i)) blocks order.val seed.val).cost ≤ _
  omega

set_option maxHeartbeats 1000000 in
 theorem buildLocalOutgoingStarValues_cost :
    (buildLocalOutgoingStarValues P index block hblock arcs harcs trees htrees).cost ≤
      122*n + 12*P.numBlocks + 44*arcs.length + G.n + 28*G.m + 3 := by
  let graph := radialReverseMacroFreeGraph P index arcs
  let Q := (buildLocalQuotient P block arcs true).val
  let order := topoSortDAG Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs)
  let seed := buildLocalOutgoingStarSeeds P index
  let blocks := radialStoredReverseEmbeddedTreeBlock P index arcs harcs block hblock trees htrees
  have hg := buildRadialReverseMacroFreeGraph_cost P index arcs
  have hq := buildLocalQuotient_cost P block arcs true
  have ho := topoSortDAG_cost_le Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs)
  have hs := buildLocalOutgoingStarSeeds_cost P index
  change seed.cost ≤ G.n+28*G.m+14*n+2 at hs
  have hperm := (topoSortDAG_correct Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs)).1
  have hw := runTreeBlockSweep_cost graph (fun i => block (index.symm i)) blocks order.val hperm seed.val
  have hgl : graph.l ≤ arcs.length := by
    change (filterRadialMacroFreeArcs arcs).val.length ≤ _
    rw [filterRadialMacroFreeArcs_val]
    exact List.length_filter_le _ _
  have hql : Q.l ≤ arcs.length := by
    change (filterLocalQuotientArcs P block arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  change order.cost ≤ 6*P.numBlocks+8*Q.l+1 at ho
  change (runTreeBlockSweep graph (fun i => block (index.symm i)) blocks order.val seed.val).cost ≤
    107*n+5*P.numBlocks+19*graph.l at hw
  simp only [buildLocalOutgoingStarValues, Comp.cost, List.length_append]
  change (buildRadialReverseMacroFreeGraph P index arcs).cost +
    (buildLocalQuotient P block arcs true).cost + order.cost + seed.cost +
    (runTreeBlockSweep graph (fun i => block (index.symm i)) blocks order.val seed.val).cost ≤ _
  omega

end SSSP.Local
