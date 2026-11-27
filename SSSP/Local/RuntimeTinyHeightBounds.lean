import SSSP.Local.RuntimeTinyThresholdConnectivity
import SSSP.Local.RuntimeGlobalTerminalMap
import SSSP.Primitives.TerminalPrunedNodeWitness

/-! Every actual tiny node lies below its block cutoff. Bounds are derived
from retained-edge paths and actual terminal-pair LCA witnesses. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}

 theorem runtimeCutoff_nonnegative (B : Fin computed.prepared.partition.size) :
    0≤(prelude.cutoffs.2 B).value := by
  cases hc : (prelude.cutoffs.2 B).classID with
  | none =>
    rw [(prelude.cutoffs.2 B).unaligned hc,(p.scales B).property]
    exact blockScale_nonneg G T data.decomp _
  | some i =>
    rw [((prelude.cutoffs.2 B).aligned i hc).1]
    exact (p.grid.grid.base_pos i).le

 theorem runtimeCutoff_positive (B : Fin computed.prepared.partition.size)
    (hns : 2≤(computed.trees B).block.graph.n) : 0<(prelude.cutoffs.2 B).value := by
  cases hc : (prelude.cutoffs.2 B).classID with
  | none =>
    rw [(prelude.cutoffs.2 B).unaligned hc]
    exact storedRuntimeBlockScale_pos p B hns
  | some i =>
    rw [((prelude.cutoffs.2 B).aligned i hc).1]
    exact p.grid.grid.base_pos i

namespace RuntimeTinyJoinForest
variable (out : RuntimeTinyJoinForest p prelude) (representative : RuntimeTinyRepresentativeArray p prelude)

 theorem terminal_height_zero (s : Fin computed.prepared.packing.arrays.inverse.size) :
    out.result.height (out.result.terminalLeaf s)=0 := by
  rw [out.result.height_eq,out.result.packing.embed_terminalLeaf]
  exact out.raw.leaf_height_zero s

include representative in
 theorem sameRepresentative_bottleneck_lt (W : ℝ) (hW : 0<W)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hcut : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock u)).value≤W)
    (he : representative.val u=representative.val v) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(W : WithTop ℝ) := by
  let B := computed.prepared.partition.stateBlock u
  have hvB : computed.prepared.partition.stateBlock v=B := by
    have hu := runtimeTinyRepresentative_block p prelude representative u
    have hv := runtimeTinyRepresentative_block p prelude representative v
    rw [he] at hu
    exact hv.symm.trans hu
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp rfl
  obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hvB
  have hrep : (prelude.components B).components.representative i=(prelude.components B).components.representative j := by
    apply (computed.trees B).block.injective
    rw [←representative.property,←representative.property,hi,hj]
    exact he
  apply (out.strict_threshold representative u v W hW).mpr
  have hc := out.source.representative_strict B W hcut i j hrep
  simpa only [hi,hj] using hc

include representative in
 theorem height_le_cutoff (r : Fin out.result.size)
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : out.result.forest.IsAncestor r (out.result.terminalLeaf s)) :
    out.result.height r≤(prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).value := by
  let B := computed.prepared.partition.stateBlock s
  have hnonneg : 0≤(prelude.cutoffs.2 B).value := runtimeCutoff_nonnegative B
  apply out.result.height_le_of_terminal_bottlenecks r (prelude.cutoffs.2 B).value
  · intro v
    rw [out.terminal_height_zero v]
    exact hnonneg
  · intro u v hu hv
    have hus : representative.val u=representative.val s := (out.root_iff representative u s).mp
      ((out.result.forest.sameComponent_iff_exists_common _ _).mpr ⟨r,hu,hs⟩)
    have huv : representative.val u=representative.val v := (out.root_iff representative u v).mp
      ((out.result.forest.sameComponent_iff_exists_common _ _).mpr ⟨r,hu,hv⟩)
    have huB : computed.prepared.partition.stateBlock u=B := by
      have hu' := runtimeTinyRepresentative_block p prelude representative u
      have hs' := runtimeTinyRepresentative_block p prelude representative s
      rw [hus] at hu'
      exact hu'.symm.trans hs'
    have hvB : computed.prepared.partition.stateBlock v=B := by
      have hu' := runtimeTinyRepresentative_block p prelude representative u
      have hv' := runtimeTinyRepresentative_block p prelude representative v
      rw [huv] at hu'
      exact hv'.symm.trans (hu'.trans huB)
    by_cases hns : 2≤(computed.trees B).block.graph.n
    · exact (out.sameRepresentative_bottleneck_lt representative (prelude.cutoffs.2 B).value
        (runtimeCutoff_positive B hns) u v (by rw [huB]) huv).le
    · obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp huB
      obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hvB
      have hij : i=j := Fin.ext (by have hh:=i.isLt;have hh':=j.isLt;omega)
      have he : u=v := hi.symm.trans ((congrArg (computed.trees B).block.embed hij).trans hj)
      rw [he]
      simp only [forestBottleneckValue,out.result.forest.lca_self,out.terminal_height_zero]
      exact WithTop.coe_le_coe.mpr hnonneg

end RuntimeTinyJoinForest
end SSSP.Local
