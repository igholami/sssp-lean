import SSSP.Outer.StoredNumericWeightedRows
import SSSP.Outer.StoredOuterStarSeedSemantics
import SSSP.Outer.NumericBlockSweep
import SSSP.Outer.StoredAugmentedQuotientGraph

/-! Execute the incoming star sweep on returned numeric graph, block, seed,
and MST arrays. Semantic quotient numbering occurs only in erased proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (radial : StoredOuterRadialGraph data) (input : StoredOuterSeedInput D cert hmst)
  (partition : StoredAugmentedBlockPartition data)
  (trees : ∀B,EmbeddedBlockTree (storedMacroFreeWeightedGraph radial.state.network)
    (fun v =>partition.stateBlock v=B))

noncomputable def buildStoredIncomingStarSweep : Comp (Fin data.size → WithTop ℝ) :=
  let graph := buildStoredAugmentedQuotientGraph radial.state.network partition
  let rows := buildStoredNumericWeightedRows radial.state.network false
  let seed := buildStoredIncomingStarSeeds radial input
  let sweep := buildNumericBlockSweep (G := storedMacroFreeWeightedGraph radial.state.network) graph.val (storedAugmentedQuotientGraph_isDAG radial.state.network partition)
    partition.stateBlock rows.val (storedNumericWeightedRows_forward_mem radial.state.network) trees seed.val
  ⟨sweep.val,graph.trace++rows.trace++seed.trace++sweep.trace⟩

theorem storedForwardCross_adj (u v : Fin data.size) (w : ℝ)
    (he : (v,w)∈(storedMacroFreeWeightedGraph radial.state.network).adj u)
    (hne : partition.stateBlock u≠partition.stateBlock v) :
    partition.stateBlock v∈(storedAugmentedQuotientGraph radial.state.network partition).adj
      (partition.stateBlock u) := by
  obtain ⟨e,hs,ht,hm,hw⟩ := (buildStoredMacroFreeWeightedGraph_mem radial.state.network u v w).mp he
  exact (storedAugmentedQuotientGraph_adj radial.state.network partition _ _).mpr
    ⟨hne,e,hm,congrArg partition.stateBlock hs,congrArg partition.stateBlock ht⟩

theorem buildStoredIncomingStarSweep_path_spec :
    ∀v lo,lo≤(buildStoredIncomingStarSweep radial input partition trees).val v ↔
      ∀s (p : (storedMacroFreeWeightedGraph radial.state.network).Walk s v),
        lo≤carryBottleneck p ((buildStoredIncomingStarSeeds radial input).val s) := by
  exact buildNumericBlockSweep_correct (G := storedMacroFreeWeightedGraph radial.state.network)
    (storedAugmentedQuotientGraph radial.state.network partition)
    (storedAugmentedQuotientGraph_isDAG radial.state.network partition)
    partition.stateBlock (buildStoredNumericWeightedRows radial.state.network false).val
    (storedNumericWeightedRows_forward_mem radial.state.network) trees
    (storedForwardCross_adj radial partition) (buildStoredIncomingStarSeeds radial input).val
    (storedIncomingStarSeeds_nonneg radial input)

 theorem buildStoredIncomingStarSweep_cost :
    let graph := buildStoredAugmentedQuotientGraph radial.state.network partition
    (buildStoredIncomingStarSweep radial input partition trees).cost ≤
      graph.cost+13*radial.state.network.arcs.size+data.size+28*input.m+
      11*partition.size+8*graph.val.l+23*radial.state.network.arcs.size+2+
      106*(∑B : Fin partition.size,(trees B).graph.n) := by
  let graph := buildStoredAugmentedQuotientGraph radial.state.network partition
  let rows := buildStoredNumericWeightedRows radial.state.network false
  let seed := buildStoredIncomingStarSeeds radial input
  have hr := buildStoredNumericWeightedRows_cost radial.state.network false
  have hl := buildStoredNumericWeightedRows_length radial.state.network false
  have hs := buildStoredIncomingStarSeeds_cost radial input
  have hw := buildNumericBlockSweep_cost (G := storedMacroFreeWeightedGraph radial.state.network) graph.val (storedAugmentedQuotientGraph_isDAG radial.state.network partition)
    partition.stateBlock rows.val (storedNumericWeightedRows_forward_mem radial.state.network) trees seed.val
  change rows.cost≤_ at hr
  change rows.val.length≤_ at hl
  change seed.cost≤_ at hs
  change (buildNumericBlockSweep _ _ _ _ _ _ _).cost ≤11*partition.size+8*graph.val.l+
    23*rows.val.length+1+106*(∑B : Fin partition.size,(trees B).graph.n) at hw
  unfold buildStoredIncomingStarSweep
  simp only [Comp.cost,List.length_append]
  change graph.cost+rows.cost+seed.cost+_ ≤ _
  dsimp only [graph,rows,seed] at hr hl hs hw ⊢
  simp only [Comp.cost] at hr hs hw ⊢
  omega
end SSSP.Outer
