import SSSP.Local.RuntimeStarConstruction

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (arcs : List (RadialArcRecord P))
  (harcs : ∀x y k,(x,y,k)∈arcs ↔ P.HasArc x y k)
  (forwardBlocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialMacroFreeGraph P index arcs)
    (fun v=>partition.stateBlock v=B))
  (reverseBlocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialReverseMacroFreeGraph P index arcs)
    (fun v=>partition.stateBlock v=B))
local notation "block" => (fun z : StateVertex P=>partition.stateBlock (index z))

set_option maxHeartbeats 1000000 in
 theorem buildRuntimeIncomingStarValues_cost :
    (buildRuntimeIncomingStarValues P index partition arcs harcs forwardBlocks).cost ≤
      109*n + 12*partition.size + 44*arcs.length + 28*G.m + 2 := by
  let graph := radialMacroFreeGraph P index arcs
  let Q := (buildRuntimeQuotient P index partition arcs).val
  let order := topoSortDAG Q (runtimeQuotient_isDAG P index partition arcs harcs)
  let seed := buildLocalIncomingStarSeeds P index
  let blocks := forwardBlocks
  have hg := buildRadialMacroFreeGraph_cost P index arcs
  have hq := buildRuntimeQuotient_cost P index partition arcs
  have ho := topoSortDAG_cost_le Q (runtimeQuotient_isDAG P index partition arcs harcs)
  have hs := buildLocalIncomingStarSeeds_cost P index
  change seed.cost ≤ n+28*G.m+1 at hs
  have hperm := (topoSortDAG_correct Q (runtimeQuotient_isDAG P index partition arcs harcs)).1
  have hw := runTreeBlockSweep_cost graph partition.stateBlock blocks order.val hperm seed.val
  have hgl : graph.l ≤ arcs.length := by
    change (filterRadialMacroFreeArcs arcs).val.length ≤ _
    rw [filterRadialMacroFreeArcs_val]
    exact List.length_filter_le _ _
  have hql : Q.l ≤ arcs.length := by
    change (filterLocalQuotientArcs P block arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  change order.cost ≤ 6*partition.size+8*Q.l+1 at ho
  change (runTreeBlockSweep graph partition.stateBlock blocks order.val seed.val).cost ≤
    107*n+5*partition.size+19*graph.l at hw
  simp only [buildRuntimeIncomingStarValues, Comp.cost, List.length_append]
  change (buildRadialMacroFreeGraph P index arcs).cost +
    (buildRuntimeQuotient P index partition arcs).cost + order.cost + seed.cost +
    (runTreeBlockSweep graph partition.stateBlock blocks order.val seed.val).cost ≤ _
  omega

set_option maxHeartbeats 1000000 in
 theorem buildRuntimeOutgoingStarValues_cost :
    (buildRuntimeOutgoingStarValues P index partition arcs harcs reverseBlocks).cost ≤
      122*n + 12*partition.size + 44*arcs.length + G.n + 28*G.m + 3 := by
  let graph := radialReverseMacroFreeGraph P index arcs
  let Q := (buildRuntimeReverseQuotient P index partition arcs).val
  let order := topoSortDAG Q (runtimeReverseQuotient_isDAG P index partition arcs harcs)
  let seed := buildLocalOutgoingStarSeeds P index
  let blocks := reverseBlocks
  have hg := buildRadialReverseMacroFreeGraph_cost P index arcs
  have hq := buildRuntimeReverseQuotient_cost P index partition arcs
  have ho := topoSortDAG_cost_le Q (runtimeReverseQuotient_isDAG P index partition arcs harcs)
  have hs := buildLocalOutgoingStarSeeds_cost P index
  change seed.cost ≤ G.n+28*G.m+14*n+2 at hs
  have hperm := (topoSortDAG_correct Q (runtimeReverseQuotient_isDAG P index partition arcs harcs)).1
  have hw := runTreeBlockSweep_cost graph partition.stateBlock blocks order.val hperm seed.val
  have hgl : graph.l ≤ arcs.length := by
    change (filterRadialMacroFreeArcs arcs).val.length ≤ _
    rw [filterRadialMacroFreeArcs_val]
    exact List.length_filter_le _ _
  have hql : Q.l ≤ arcs.length := by
    change (filterLocalQuotientArcs P block arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  change order.cost ≤ 6*partition.size+8*Q.l+1 at ho
  change (runTreeBlockSweep graph partition.stateBlock blocks order.val seed.val).cost ≤
    107*n+5*partition.size+19*graph.l at hw
  simp only [buildRuntimeOutgoingStarValues, Comp.cost, List.length_append]
  change (buildRadialReverseMacroFreeGraph P index arcs).cost +
    (buildRuntimeReverseQuotient P index partition arcs).cost + order.cost + seed.cost +
    (runTreeBlockSweep graph partition.stateBlock blocks order.val seed.val).cost ≤ _
  omega

end SSSP.Local
