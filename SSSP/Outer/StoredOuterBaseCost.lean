import SSSP.Outer.StoredOuterBaseValues

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (network : StoredAugmentedNetwork data) (partition : StoredAugmentedBlockPartition data)
  (input : StoredOuterSeedInput D cert hmst)

theorem buildStoredOuterIncomingValues_cost :
    (buildStoredOuterIncomingValues network partition input).cost ≤
      9 * partition.size + 31 * network.arcs.size + 28 * (outerPrunedGraph D cert hmst).m + 2 := by
  let P := outerRadialParams D cert hmst
  let block := fun v => partition.stateBlock (data.index (.ord (P.inNativeState v)))
  let seed := buildMacroSeeds input.macroFlag input.source input.target block input.weight
  let graph := buildStoredAugmentedQuotientGraph network partition
  have hs := buildMacroSeeds_cost input.macroFlag input.source input.target block input.weight
  have hm := input.m_eq
  have hg := buildStoredAugmentedQuotientGraph_cost network partition
  have hl := storedAugmentedQuotientGraph_arcs_le network partition
  change graph.val.l ≤ network.arcs.size at hl
  have hp := propagateDAGMin_cost graph.val (storedAugmentedQuotientGraph_isDAG network partition) seed.val
  change seed.cost ≤ _ at hs
  change graph.cost ≤ _ at hg
  change _ ≤ 7 * partition.size + 12 * graph.val.l + 1 at hp
  unfold buildStoredOuterIncomingValues
  simp only [Comp.cost, List.length_append]
  change graph.cost + seed.cost +
    (propagateDAGMin graph.val (storedAugmentedQuotientGraph_isDAG network partition) seed.val).cost ≤ _
  omega

theorem buildStoredOuterOutgoingSeeds_cost :
    (buildStoredOuterOutgoingSeeds partition input).cost ≤
      G.n + 28 * (outerPrunedGraph D cert hmst).m + partition.size + 13 * data.size+2 := by
  have hs0 := buildMacroSeeds_cost input.macroFlag input.source input.target (fun x => x) input.weight
  have hs : (buildMacroSeeds input.macroFlag input.source input.target (fun x => x) input.weight).cost ≤
      G.n + 28 * (outerPrunedGraph D cert hmst).m+1 := by
    calc _ ≤ (outerPrunedGraph D cert hmst).n + 28 * input.m+1 := hs0
         _ = G.n + 28 * (outerPrunedGraph D cert hmst).m+1 := by rw [input.m_eq]; rfl
  unfold buildStoredOuterOutgoingSeeds
  rw [Comp.bind_cost']
  have hi := buildIndexedSeeds_cost partition.stateBlock
    (fun i => match data.index.symm i with
      | .ord y => (buildMacroSeeds input.macroFlag input.source input.target (fun x => x) input.weight).val
          ((outerRadialParams D cert hmst).statePhys y)
      | .treeIn _ => ⊤
      | .treeOut _ => ⊤)
  exact (Nat.add_le_add hs hi).trans (by omega)

theorem buildStoredOuterOutgoingValues_cost :
    (buildStoredOuterOutgoingValues network partition input).cost ≤
      9 * partition.size + 31 * network.arcs.size + 28 * (outerPrunedGraph D cert hmst).m +
        G.n + 13 * data.size + 3 := by
  let seed := buildStoredOuterOutgoingSeeds partition input
  let graph := buildStoredAugmentedReverseQuotientGraph network partition
  have hs := buildStoredOuterOutgoingSeeds_cost partition input
  have hg := buildStoredAugmentedReverseQuotientGraph_cost network partition
  have hl := storedAugmentedReverseQuotientGraph_arcs_le network partition
  change graph.val.l ≤ network.arcs.size at hl
  have hp := propagateDAGMin_cost graph.val (storedAugmentedReverseQuotientGraph_isDAG network partition) seed.val
  change seed.cost ≤ _ at hs
  change graph.cost ≤ _ at hg
  change _ ≤ 7 * partition.size + 12 * graph.val.l + 1 at hp
  unfold buildStoredOuterOutgoingValues
  simp only [Comp.cost, List.length_append]
  change graph.cost + seed.cost +
    (propagateDAGMin graph.val (storedAugmentedReverseQuotientGraph_isDAG network partition) seed.val).cost ≤ _
  omega

theorem buildStoredOuterBaseValues_cost :
    ((buildStoredOuterBaseValues network input).cost : ℝ) ≤
      181 * (network.arcs.size : ℝ) + 51 * (data.size : ℝ) +
        56 * ((outerPrunedGraph D cert hmst).m : ℝ) + (G.n : ℝ) +
        110 * (data.size : ℝ) * tau data.size + 5 := by
  let partition := buildStoredAugmentedBlockPartition network
  let incoming := buildStoredOuterIncomingValues network partition.val input
  let outgoing := buildStoredOuterOutgoingValues network partition.val input
  let maxima := buildCertifiedMaxTable
    (fun i : Fin data.size => incoming.val (partition.val.stateBlock i))
    (fun i => outgoing.val (partition.val.stateBlock i))
  have hb := buildStoredAugmentedBlockPartition_cost network
  have hi := buildStoredOuterIncomingValues_cost network partition.val input
  have ho := buildStoredOuterOutgoingValues_cost network partition.val input
  have hx : maxima.cost = 7 * data.size := buildCertifiedMaxTable_cost _ _
  have hs := partition.val.size_le
  have hiR : (incoming.cost : ℝ) ≤ 9 * (partition.val.size : ℝ) +
      31 * (network.arcs.size : ℝ) + 28 * ((outerPrunedGraph D cert hmst).m : ℝ) + 2 := by
    exact_mod_cast hi
  have hoR : (outgoing.cost : ℝ) ≤ 9 * (partition.val.size : ℝ) +
      31 * (network.arcs.size : ℝ) + 28 * ((outerPrunedGraph D cert hmst).m : ℝ) +
        (G.n : ℝ) + 13 * (data.size : ℝ) + 3 := by
    exact_mod_cast ho
  have hsR : (partition.val.size : ℝ) ≤ data.size := by exact_mod_cast hs
  have hxR : (maxima.cost : ℝ) = 7 * (data.size : ℝ) := by exact_mod_cast hx
  change (partition.cost : ℝ) ≤ _ at hb
  have hcost : (buildStoredOuterBaseValues network input).cost =
      partition.cost + (incoming.cost + (outgoing.cost + maxima.cost)) := by
    unfold buildStoredOuterBaseValues
    rw [Comp.bind_cost']
    simp only [Comp.cost, List.length_append]
    simp only [partition, incoming, outgoing, maxima, Nat.add_assoc]
  rw [hcost]
  push_cast at hb hiR hoR hsR hxR ⊢
  linarith

end SSSP.Outer
