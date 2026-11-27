import SSSP.Local.RuntimePreparationDimensions
import SSSP.Local.ComputedRuntimeThresholds
import SSSP.Local.RuntimeRadialPreparationCost
import SSSP.Local.RuntimeSelectedTreeBlockCost

/-! Aggregate cost of actual state packing, arc enumeration, block graphs,
selected MST/root caches, and the six threshold arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] computePreparedRuntimeThresholds prepareRuntimeRadialGraph
  prepareRuntimeTreeBlockInputs buildRuntimeSelectedTreeBlockTable computeRuntimeThresholdBundle
variable {G : PosGraph} (P : RadialParams G)

theorem computePreparedRuntimeThresholds_cost (tables : StoredRadialTables P) :
    ((computePreparedRuntimeThresholds P tables).cost : ℝ) ≤
      40000*((G.m : ℝ)+(G.n : ℝ)*tau (4*G.n)) := by
  let prepared := prepareRuntimeRadialGraph P tables
  let N := prepared.val.packing.arrays.inverse.size
  let B := prepared.val.partition.size
  let E := prepared.val.arcs.length
  let inputs := prepareRuntimeTreeBlockInputs P prepared.val.packing.index prepared.val.partition
    prepared.val.arcs prepared.val.arcs_complete
  let treeTable := buildRuntimeSelectedTreeBlockTable P prepared.val.packing.index prepared.val.partition
    prepared.val.arcs inputs.val
  let bundle := computeRuntimeThresholdBundle P prepared.val.packing.index prepared.val.partition
    prepared.val.physical prepared.val.physical_eq prepared.val.arcs prepared.val.arcs_complete inputs
  have hp := prepareRuntimeRadialGraph_cost P tables
  change (prepared.cost : ℝ)≤ _ at hp
  have hi := prepareRuntimeTreeBlockInputs_cost P prepared.val.packing.index prepared.val.partition
    prepared.val.arcs prepared.val.arcs_complete
  have hiR : (inputs.cost : ℝ)≤8*(N : ℝ)+9*(B : ℝ)+27*(E : ℝ) := by exact_mod_cast hi
  have ht := buildPreparedRuntimeSelectedTreeBlockTable_cost P prepared.val.packing.index prepared.val.partition
    prepared.val.arcs prepared.val.arcs_complete
  change (treeTable.cost : ℝ)≤2*(B : ℝ)+2110*((E : ℝ)+(N : ℝ)*tau N) at ht
  have hc := computeRuntimeThresholdBundle_cost P prepared.val.packing.index prepared.val.partition
    prepared.val.physical prepared.val.physical_eq prepared.val.arcs prepared.val.arcs_complete inputs
  have hcR : (bundle.cost : ℝ)≤(inputs.cost : ℝ)+(treeTable.cost : ℝ)+
      ((270*N+42*B+130*E+2*G.n+112*G.m+10 : ℕ) : ℝ) := by exact_mod_cast hc
  have hn : N≤4*G.n := prepared.val.packed_size_le
  have hb : B≤N := prepared.val.blocks_le_packed
  have he : E≤8*G.m+2*G.n := by
    simpa only [E,prepared,prepareRuntimeRadialGraph] using enumerateStoredStateArcs_length_tight P tables
  have hnR : (N : ℝ)≤4*(G.n : ℝ) := by exact_mod_cast hn
  have hbR : (B : ℝ)≤(N : ℝ) := by exact_mod_cast hb
  have heR : (E : ℝ)≤8*(G.m : ℝ)+2*(G.n : ℝ) := by exact_mod_cast he
  have hNT : (N : ℝ)*tau N≤4*(G.n : ℝ)*tau (4*G.n) := by
    exact (mul_le_mul_of_nonneg_left (tau_mono hn) (Nat.cast_nonneg N)).trans
      (mul_le_mul_of_nonneg_right hnR (tau_pos _).le)
  have hGn : (1 : ℝ)≤ G.n := by exact_mod_cast G.n_pos
  have hTau := mul_le_mul_of_nonneg_left (tau_ge_two (4*G.n)) (Nat.cast_nonneg G.n : (0 : ℝ)≤ _)
  unfold computePreparedRuntimeThresholds
  simp only [Comp.cost,List.length_append,Nat.cast_add]
  change (prepared.cost : ℝ)+(bundle.cost : ℝ)≤ _
  push_cast at hcR
  nlinarith [(Nat.cast_nonneg G.m : (0 : ℝ)≤ _)]
end SSSP.Local
