import SSSP.Outer.StoredNumericStarValues
import SSSP.Outer.StoredActualBlockTrees
import SSSP.Outer.StoredAugmentedBlockCost
import SSSP.Outer.PreparedOuterBaseValues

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

 theorem storedNumericStarValues_cost_le (radial : StoredOuterRadialGraph data)
    (input : StoredOuterSeedInput D cert hmst) (partition : StoredAugmentedBlockPartition data)
    (trees : ∀B,EmbeddedBlockTree (storedMacroFreeWeightedGraph radial.state.network)
      (fun v =>partition.stateBlock v=B))
    (sizeBound : (∑B : Fin partition.size,(trees B).graph.n)≤data.size) :
    (buildStoredNumericStarValues radial input partition trees).cost≤
      126*radial.state.network.arcs.size+251*data.size+56*input.m+G.n+4 := by
  have hi := buildStoredIncomingStarSweep_cost radial input partition trees
  have ho := buildStoredOutgoingStarSweep_cost radial input partition
    (fun B =>storedReverseEmbeddedBlockTree radial.state.network (trees B))
  have hqi := buildStoredAugmentedQuotientGraph_cost radial.state.network partition
  have hqo := buildStoredAugmentedReverseQuotientGraph_cost radial.state.network partition
  have hli := storedAugmentedQuotientGraph_arcs_le radial.state.network partition
  have hlo := storedAugmentedReverseQuotientGraph_arcs_le radial.state.network partition
  change (buildStoredAugmentedQuotientGraph radial.state.network partition).val.l≤radial.state.network.arcs.size at hli
  change (buildStoredAugmentedReverseQuotientGraph radial.state.network partition).val.l≤radial.state.network.arcs.size at hlo
  have hk := partition.size_le
  change (buildStoredIncomingStarSweep radial input partition trees).cost≤_ at hi
  change (buildStoredOutgoingStarSweep radial input partition
    (fun B =>storedReverseEmbeddedBlockTree radial.state.network (trees B))).cost≤_ at ho
  have hr : (∑B : Fin partition.size,
      (storedReverseEmbeddedBlockTree radial.state.network (trees B)).graph.n)=
        ∑B : Fin partition.size,(trees B).graph.n := rfl
  rw [hr] at ho
  rw [buildStoredNumericStarValues_cost]
  omega

structure PreparedNumericOuterStars {tables : AuxEdgeTables D cert}
    (prep : StoredOuterGraphPreparation D cert hmst tables) where
  blocks : StoredAugmentedBlockPartition prep.special
  source : StoredActualBlockInput prep.radial.state blocks
  trees : ∀B,StoredActualBlockTree source B
  values : StoredNumericStarValues prep.special

noncomputable def buildPreparedNumericOuterStars {tables : AuxEdgeTables D cert}
    (prep : StoredOuterGraphPreparation D cert hmst tables) : Comp (PreparedNumericOuterStars prep) :=
  Comp.bind (buildStoredAugmentedBlockPartition prep.radial.state.network) fun blocks =>
  Comp.bind (buildStoredActualBlockInput prep.radial.state blocks) fun source =>
  Comp.bind (buildStoredActualBlockTrees source) fun trees =>
  Comp.bind (buildStoredNumericStarValues prep.radial (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences)
    blocks (fun B =>(trees B).embedded)) fun values =>
  Comp.pure ⟨blocks,source,trees,values⟩

 theorem buildPreparedNumericOuterStars_cost {tables : AuxEdgeTables D cert}
    (prep : StoredOuterGraphPreparation D cert hmst tables) :
    ((buildPreparedNumericOuterStars prep).cost : ℝ)≤
      2400*((prep.radial.state.network.arcs.size : ℝ)+(prep.special.size : ℝ)*tau prep.special.size)+
      56*(storedOuterSeedInput (hmst:=hmst) prep.edges.incidences).m+G.n+4 := by
  let blocks := (buildStoredAugmentedBlockPartition prep.radial.state.network).val
  let source := (buildStoredActualBlockInput prep.radial.state blocks).val
  let trees := (buildStoredActualBlockTrees source).val
  have hb := buildStoredAugmentedBlockPartition_cost prep.radial.state.network
  have hi := buildStoredActualBlockInput_cost prep.radial.state blocks
  have ht := buildStoredActualBlockTrees_cost source
  have hs := storedNumericStarValues_cost_le prep.radial (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences)
    blocks (fun B =>(trees B).embedded) (storedActualBlockTrees_vertices_sum_le source trees)
  have hiR : ((buildStoredActualBlockInput prep.radial.state blocks).cost : ℝ)≤
      14*prep.special.size+19*prep.radial.state.network.arcs.size := by exact_mod_cast hi
  have hsR : ((buildStoredNumericStarValues prep.radial (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences)
      blocks (fun B =>(trees B).embedded)).cost : ℝ)≤
      126*prep.radial.state.network.arcs.size+251*prep.special.size+
      56*(storedOuterSeedInput (hmst:=hmst) prep.edges.incidences).m+G.n+4 := by exact_mod_cast hs
  have hnt := mul_le_mul_of_nonneg_left (tau_ge_two prep.special.size)
    (Nat.cast_nonneg prep.special.size : (0:ℝ)≤_)
  have hm0 : (0:ℝ)≤prep.radial.state.network.arcs.size := Nat.cast_nonneg _
  unfold buildPreparedNumericOuterStars
  simp only [Comp.bind_cost',Comp.pure_cost,Nat.add_zero,Nat.cast_add]
  change ((buildStoredAugmentedBlockPartition prep.radial.state.network).cost : ℝ)+
    (((buildStoredActualBlockInput prep.radial.state blocks).cost : ℝ)+
    (((buildStoredActualBlockTrees source).cost : ℝ)+
      ((buildStoredNumericStarValues prep.radial (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences)
        blocks (fun B =>(trees B).embedded)).cost : ℝ)))≤_
  change ((buildStoredActualBlockTrees source).cost : ℝ)≤
    2120*((prep.radial.state.network.arcs.size : ℝ)+(prep.special.size : ℝ)*tau prep.special.size) at ht
  have hN : (prep.special.size : ℝ)=(prep.ordinary.packing.arrays.inverse.size : ℝ)+
      ((prep.special.special.inverse.size : ℝ)+(prep.special.special.inverse.size : ℝ)) := by
    simp only [StoredAugmentedStatePacking.size,Nat.cast_add]
  rw [hN] at hb hiR hsR hnt ht
  nlinarith

 theorem buildPreparedNumericOuterStars_cost_physical {tables : AuxEdgeTables D cert}
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v) :
    ((buildPreparedNumericOuterStars
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val).cost : ℝ)≤
      40000*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  let prep := (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val
  have h := buildPreparedNumericOuterStars_cost prep
  have hn := prep.special.size_le
  have hm := buildStoredOuterGraphPreparation_network_size (hmst:=hmst) (tables:=tables) tree coordinate hc
  have hnR : (prep.special.size : ℝ)≤6*(G.n : ℝ) := by exact_mod_cast hn
  have hmR : (prep.radial.state.network.arcs.size : ℝ)≤8*(G.m : ℝ)+9*(G.n : ℝ) := by exact_mod_cast hm
  have ht : tau prep.special.size≤2*tau G.n := (tau_mono hn).trans (tau_six_mul_le G.n)
  have hprod : (prep.special.size : ℝ)*tau prep.special.size≤12*(G.n : ℝ)*tau G.n := by
    have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg prep.special.size : (0:ℝ)≤_)
    have h2 := mul_le_mul_of_nonneg_right hnR (mul_nonneg (by norm_num : (0:ℝ)≤2) (tau_pos G.n).le)
    nlinarith
  have hseed : (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences).m≤G.m := by
    rw [(storedOuterSeedInput (hmst:=hmst) prep.edges.incidences).m_eq]
    exact outerPrunedGraph_m_le D cert hmst
  have hseedR : ((storedOuterSeedInput (hmst:=hmst) prep.edges.incidences).m : ℝ)≤(G.m : ℝ) := by exact_mod_cast hseed
  have hτ := tau_ge_two G.n
  have hn1 : (1:ℝ)≤(G.n : ℝ) := by exact_mod_cast G.n_pos
  have hm0 : (0:ℝ)≤G.m := Nat.cast_nonneg _
  change ((buildPreparedNumericOuterStars prep).cost : ℝ)≤_
  nlinarith
end SSSP.Outer
