import SSSP.Outer.StoredActualBlockEmbedding
import SSSP.Local.StoredPartitionAtomCounts

/-! Actual numeric block MST selections and traversed, weighted rooted trees.
No canonical block multigraph or semantic edge enumeration is executed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  {state : StoredAugmentedStateGraph data} {blocks : StoredAugmentedBlockPartition data}
  (source : StoredActualBlockInput state blocks)

structure StoredActualBlockTree (B : Fin blocks.size) where
  data : source.input.StoredPartGraph B
  selection : MSTSelection data.graph (source.connected data) (source.nonempty data)
  root : Fin data.graph.n
  rooted : RootedWeightedTree selection.tree root

namespace StoredActualBlockTree
variable {source} {B : Fin blocks.size} (out : StoredActualBlockTree source B)
noncomputable def embedded : EmbeddedBlockTree (storedMacroFreeWeightedGraph state.network)
    (fun v => blocks.stateBlock v=B) :=
  source.embedded out.data out.selection.tree
    (out.selection.tree_eq.symm ▸ buildMST_isMST out.data.graph (source.connected out.data) (source.nonempty out.data))
    out.root out.rooted
end StoredActualBlockTree

noncomputable def buildStoredActualBlockTree (B : Fin blocks.size) : Comp (StoredActualBlockTree source B) := by
  let graph := source.input.buildPartGraph B
  let selection := buildMSTSelection graph.val.graph (source.connected graph.val) (source.nonempty graph.val)
  let root := Comp.emit .arrayWrite (⟨0,source.nonempty graph.val⟩ : Fin graph.val.graph.n)
  let rooted := buildStoredRootedWeightedTree selection.val.tree root.val
    selection.val.selected selection.val.selected_nodup selection.val.selected_spec
  exact {
    val := ⟨graph.val,selection.val,root.val,rooted.val⟩
    trace := graph.trace++selection.trace++root.trace++rooted.trace }

 theorem buildStoredActualBlockTree_cost (B : Fin blocks.size) :
    ((buildStoredActualBlockTree source B).cost : ℝ)≤
      2110*(((source.input.arcs B).length : ℝ)+
        (source.input.packing.inverse B).size*tau (source.input.packing.inverse B).size) := by
  let graph := source.input.buildPartGraph B
  let selection := buildMSTSelection graph.val.graph (source.connected graph.val) (source.nonempty graph.val)
  let root := Comp.emit .arrayWrite (⟨0,source.nonempty graph.val⟩ : Fin graph.val.graph.n)
  let rooted := buildStoredRootedWeightedTree selection.val.tree root.val
    selection.val.selected selection.val.selected_nodup selection.val.selected_spec
  have hg := source.input.buildPartGraph_cost B
  have hs := buildMSTSelection_cost graph.val.graph (source.connected graph.val) (source.nonempty graph.val)
  have hr := buildStoredRootedWeightedTree_cost selection.val.tree root.val
    selection.val.selected selection.val.selected_nodup selection.val.selected_spec
  have hn := graph.val.n_eq
  have hm := graph.val.m_eq
  have hc : (buildStoredActualBlockTree source B).cost=graph.cost+selection.cost+1+rooted.cost := by
    simp only [buildStoredActualBlockTree,Comp.cost,List.length_append]
    rfl
  have hgR : (graph.cost : ℝ)≤6*(source.input.packing.inverse B).size+22*(source.input.arcs B).length := by exact_mod_cast hg
  have hrR : (rooted.cost : ℝ)≤78*graph.val.graph.n+3 := by exact_mod_cast hr
  have hp : (1:ℝ)≤(source.input.packing.inverse B).size := by exact_mod_cast (hn ▸ source.nonempty graph.val)
  have ht := mul_le_mul_of_nonneg_left (tau_ge_two (source.input.packing.inverse B).size)
    (Nat.cast_nonneg (source.input.packing.inverse B).size : (0:ℝ)≤_)
  rw [hc]
  push_cast
  change (selection.cost : ℝ)≤_ at hs
  rw [hn,hm] at hs
  conv at hrR => rhs; rw [hn]
  have hm0 : (0:ℝ)≤(source.input.arcs B).length := Nat.cast_nonneg _
  nlinarith

noncomputable def buildStoredActualBlockTrees : Comp (∀B,StoredActualBlockTree source B) :=
  buildDependentTable (buildStoredActualBlockTree source)

 theorem buildStoredActualBlockTrees_cost :
    ((buildStoredActualBlockTrees source).cost : ℝ)≤
      2120*((state.graph.M : ℝ)+(state.graph.N : ℝ)*tau state.graph.N) := by
  have hn := source.input.vertexCount_sum_le
  have hm := source.input.arcCount_sum_le source.arcs_nodup
  have hk := source.input.partCount_le
  have hpart : ∀B : Fin blocks.size,(source.input.packing.inverse B).size≤state.graph.N := fun B =>
    (Finset.single_le_sum (fun q _ => Nat.zero_le (source.input.packing.inverse q).size) (Finset.mem_univ B)).trans hn
  have hs : (∑B : Fin blocks.size,(((source.input.arcs B).length : ℝ)+
      (source.input.packing.inverse B).size*tau (source.input.packing.inverse B).size))≤
      (state.graph.M : ℝ)+(state.graph.N : ℝ)*tau state.graph.N := by
    calc
      _ ≤ ∑B : Fin blocks.size,(((source.input.arcs B).length : ℝ)+(source.input.packing.inverse B).size*tau state.graph.N) := by
        apply Finset.sum_le_sum
        intro B _
        have hh := mul_le_mul_of_nonneg_left (tau_mono (hpart B))
          (Nat.cast_nonneg (source.input.packing.inverse B).size : (0:ℝ)≤_)
        linarith
      _ = (∑B : Fin blocks.size,((source.input.arcs B).length : ℝ))+
          (∑B : Fin blocks.size,((source.input.packing.inverse B).size : ℝ))*tau state.graph.N := by
        rw [Finset.sum_add_distrib,←Finset.sum_mul]
      _ ≤ _ := by
        have hnR : (∑B : Fin blocks.size,((source.input.packing.inverse B).size : ℝ))≤(state.graph.N : ℝ) := by exact_mod_cast hn
        have hmR : (∑B : Fin blocks.size,((source.input.arcs B).length : ℝ))≤(state.graph.M : ℝ) := by exact_mod_cast hm
        have hh := mul_le_mul_of_nonneg_right hnR (tau_pos state.graph.N).le
        linarith
  have hc : ((buildStoredActualBlockTrees source).cost : ℝ)=
      2*blocks.size+∑B : Fin blocks.size,((buildStoredActualBlockTree source B).cost : ℝ) := by
    rw [buildStoredActualBlockTrees,buildDependentTable_cost]
    simp only [←List.ofFn_eq_map,List.sum_ofFn]
    push_cast
    rfl
  have hb : (∑B : Fin blocks.size,((buildStoredActualBlockTree source B).cost : ℝ))≤
      2110*(∑B : Fin blocks.size,(((source.input.arcs B).length : ℝ)+
        (source.input.packing.inverse B).size*tau (source.input.packing.inverse B).size)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun B _ => buildStoredActualBlockTree_cost source B)
  have hkR : (blocks.size : ℝ)≤(state.graph.N : ℝ) := by exact_mod_cast hk
  have ht := mul_le_mul_of_nonneg_left (tau_ge_two state.graph.N)
    (Nat.cast_nonneg state.graph.N : (0:ℝ)≤_)
  have hm0 : (0:ℝ)≤state.graph.M := Nat.cast_nonneg _
  rw [hc]
  nlinarith

 theorem storedActualBlockTrees_vertices_sum_le (trees : ∀B,StoredActualBlockTree source B) :
    (∑B : Fin blocks.size,(trees B).embedded.graph.n)≤state.graph.N := by
  change (∑B : Fin blocks.size,(trees B).data.graph.n)≤state.graph.N
  simp_rw [PartitionAtomInput.StoredPartGraph.n_eq]
  exact source.input.vertexCount_sum_le

 theorem storedActualBlockTrees_closeBudget_sum_le (trees : ∀B,StoredActualBlockTree source B) :
    (∑B : Fin blocks.size,(106*(trees B).embedded.graph.n+4))≤110*state.graph.N := by
  have hn := storedActualBlockTrees_vertices_sum_le source trees
  have hk := source.input.partCount_le
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

end SSSP.Outer
