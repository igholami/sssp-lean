import SSSP.Local.RuntimeTinyMiddleHeightOrder
import SSSP.Local.RuntimeTinyMiddleBottleneck
import SSSP.Local.RuntimeTinyMiddleConnectivity
import SSSP.Local.RuntimeMiddleHeightUpperBound
import SSSP.Primitives.TerminalPrunedHeightStrictBound

/-! Actual combined inner roots lie below their global activation levels. -/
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
    {hlarge : 2*(L G.n)^4<G.n} {representative : RuntimeTinyRepresentativeArray p prelude}
    {tiny : RuntimeTinyJoinForest p prelude} {middle : RuntimeMiddleJoinForest p prelude hlarge representative}
namespace RuntimeTinyMiddleExpansion
variable (out : RuntimeTinyMiddleExpansion tiny middle)

 theorem descendant_block (presence : RuntimeMiddleGridPresence prelude)
    (r : Fin out.expansion.result.size)
    (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : out.expansion.result.forest.IsAncestor r (out.expansion.result.terminalLeaf s))
    (ht : out.expansion.result.forest.IsAncestor r (out.expansion.result.terminalLeaf t)) :
    computed.prepared.partition.stateBlock t=computed.prepared.partition.stateBlock s := by
  have he := (out.root_iff presence t s).mp
    ((out.expansion.result.forest.sameComponent_iff_exists_common _ _).mpr ⟨r,ht,hs⟩)
  have ht' := runtimeGlobalTerminalSpec_block p prelude representative t
  have hs' := runtimeGlobalTerminalSpec_block p prelude representative s
  rw [he] at ht'
  exact ht'.symm.trans hs'

 theorem height_le_aligned_cutoff (presence : RuntimeMiddleGridPresence prelude)
    (r : Fin out.expansion.result.size) (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : out.expansion.result.forest.IsAncestor r (out.expansion.result.terminalLeaf s))
    (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).classID=some i) :
    out.expansion.result.height r≤(prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).value := by
  let B := computed.prepared.partition.stateBlock s
  have hpositive : 0<(prelude.cutoffs.2 B).value := by
    rw [((prelude.cutoffs.2 B).aligned i hclass).1]
    exact p.grid.grid.base_pos i
  apply out.expansion.result.height_le_of_terminal_bottlenecks r (prelude.cutoffs.2 B).value
  · intro t
    rw [out.terminal_height_zero t]
    exact hpositive.le
  · intro u v hu hv
    have huB := out.descendant_block presence r s u hs hu
    have hvB := out.descendant_block presence r s v hs hv
    have hG := (out.root_iff presence u v).mp
      ((out.expansion.result.forest.sameComponent_iff_exists_common _ _).mpr ⟨r,hu,hv⟩)
    rw [runtimeGlobalTerminalSpec_aligned p prelude representative B i hclass u huB,
      runtimeGlobalTerminalSpec_aligned p prelude representative B i hclass v hvB] at hG
    rw [out.bottleneck_tiny u v hG]
    exact (tiny.sameRepresentative_bottleneck_lt representative (prelude.cutoffs.2 B).value hpositive u v
      (by rw [huB]) hG).le

 theorem height_le_unaligned_halfName (presence : RuntimeMiddleGridPresence prelude) (hmst : T.IsMST)
    (r : Fin out.expansion.result.size) (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : out.expansion.result.forest.IsAncestor r (out.expansion.result.terminalLeaf s))
    (unaligned : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ)
    (hname : p.blockNames (computed.prepared.partition.stateBlock s)=some (record,name,key)) :
    out.expansion.result.height r≤key/2 := by
  let B := computed.prepared.partition.stateBlock s
  have hn : (nameRuntimeAttachment p.index p.attachments.names B).val=some (record,name,key) := by
    rw [←p.blockNames_eq];exact hname
  have hp := (namedRuntimeAttachment_bounds G T data.decomp hmst hlarge p.index computed.prepared
    p.base p.attachments B record name key hn).1
  apply out.expansion.result.height_le_of_terminal_bottlenecks r (key/2)
  · intro t
    rw [out.terminal_height_zero t]
    positivity
  · intro u v hu hv
    have huB := out.descendant_block presence r s u hs hu
    have hvB := out.descendant_block presence r s v hs hv
    by_cases hns : 2≤(computed.trees B).block.graph.n
    · by_cases he : representative.val u=representative.val v
      · rw [out.bottleneck_tiny u v he]
        have hcut := tiny.sameRepresentative_bottleneck_lt representative (prelude.cutoffs.2 B).value
          (runtimeCutoff_positive B hns) u v (by rw [huB]) he
        have hscl := runtimeUnaligned_scale_lt_halfName p prelude hmst hlarge B hns unaligned record name key hname
        have hbelow : (prelude.cutoffs.2 B).value<key/2 := ((prelude.cutoffs.2 B).unaligned unaligned).trans_lt hscl
        exact hcut.le.trans (WithTop.coe_le_coe.mpr hbelow.le)
      · rw [out.bottleneck_middle u v he]
        exact (middle.same_block_bottleneck_lt_halfName presence hmst B hns unaligned record name key hname u v huB hvB).le
    · obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp huB
      obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hvB
      have hij : i=j := Fin.ext (by have hh:=i.isLt;have hh':=j.isLt;omega)
      have he : u=v := hi.symm.trans ((congrArg (computed.trees B).block.embed hij).trans hj)
      rw [he]
      simp only [forestBottleneckValue,out.expansion.result.forest.lca_self,out.terminal_height_zero]
      exact WithTop.coe_le_coe.mpr (by positivity)

 theorem height_lt_aligned_cutoff (presence : RuntimeMiddleGridPresence prelude)
    (r : Fin out.expansion.result.size) (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : out.expansion.result.forest.IsAncestor r (out.expansion.result.terminalLeaf s))
    (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).classID=some i) :
    out.expansion.result.height r<(prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).value := by
  let B := computed.prepared.partition.stateBlock s
  have hpositive : 0<(prelude.cutoffs.2 B).value := by
    rw [((prelude.cutoffs.2 B).aligned i hclass).1]
    exact p.grid.grid.base_pos i
  apply out.expansion.result.height_lt_of_terminal_bottlenecks r (prelude.cutoffs.2 B).value
  · intro t
    rw [out.terminal_height_zero t]
    exact hpositive
  · intro u v hu hv
    have huB := out.descendant_block presence r s u hs hu
    have hvB := out.descendant_block presence r s v hs hv
    have hG := (out.root_iff presence u v).mp
      ((out.expansion.result.forest.sameComponent_iff_exists_common _ _).mpr ⟨r,hu,hv⟩)
    rw [runtimeGlobalTerminalSpec_aligned p prelude representative B i hclass u huB,
      runtimeGlobalTerminalSpec_aligned p prelude representative B i hclass v hvB] at hG
    rw [out.bottleneck_tiny u v hG]
    exact (tiny.sameRepresentative_bottleneck_lt representative (prelude.cutoffs.2 B).value hpositive u v
      (by rw [huB]) hG)


 theorem height_lt_unaligned_halfName (presence : RuntimeMiddleGridPresence prelude) (hmst : T.IsMST)
    (r : Fin out.expansion.result.size) (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : out.expansion.result.forest.IsAncestor r (out.expansion.result.terminalLeaf s))
    (unaligned : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ)
    (hname : p.blockNames (computed.prepared.partition.stateBlock s)=some (record,name,key)) :
    out.expansion.result.height r<key/2 := by
  let B := computed.prepared.partition.stateBlock s
  have hn : (nameRuntimeAttachment p.index p.attachments.names B).val=some (record,name,key) := by
    rw [←p.blockNames_eq];exact hname
  have hp := (namedRuntimeAttachment_bounds G T data.decomp hmst hlarge p.index computed.prepared
    p.base p.attachments B record name key hn).1
  apply out.expansion.result.height_lt_of_terminal_bottlenecks r (key/2)
  · intro t
    rw [out.terminal_height_zero t]
    positivity
  · intro u v hu hv
    have huB := out.descendant_block presence r s u hs hu
    have hvB := out.descendant_block presence r s v hs hv
    by_cases hns : 2≤(computed.trees B).block.graph.n
    · by_cases he : representative.val u=representative.val v
      · rw [out.bottleneck_tiny u v he]
        have hcut := tiny.sameRepresentative_bottleneck_lt representative (prelude.cutoffs.2 B).value
          (runtimeCutoff_positive B hns) u v (by rw [huB]) he
        have hscl := runtimeUnaligned_scale_lt_halfName p prelude hmst hlarge B hns unaligned record name key hname
        have hbelow : (prelude.cutoffs.2 B).value<key/2 := ((prelude.cutoffs.2 B).unaligned unaligned).trans_lt hscl
        exact hcut.trans (WithTop.coe_lt_coe.mpr hbelow)
      · rw [out.bottleneck_middle u v he]
        exact (middle.same_block_bottleneck_lt_halfName presence hmst B hns unaligned record name key hname u v huB hvB)
    · obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp huB
      obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hvB
      have hij : i=j := Fin.ext (by have hh:=i.isLt;have hh':=j.isLt;omega)
      have he : u=v := hi.symm.trans ((congrArg (computed.trees B).block.embed hij).trans hj)
      rw [he]
      simp only [forestBottleneckValue,out.expansion.result.forest.lca_self,out.terminal_height_zero]
      exact WithTop.coe_lt_coe.mpr (by positivity)

end RuntimeTinyMiddleExpansion
end SSSP.Local
