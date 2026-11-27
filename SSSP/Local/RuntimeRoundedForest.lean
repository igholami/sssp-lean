import SSSP.Local.RuntimeClassFlattening
import SSSP.Local.FlattenedForestThresholds

/-! Actual local forest with returned rounded heights, after equal-class
suppression and before terminal/branch pruning and dense packing. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

namespace RuntimeLocalGridAssembly
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimeLocalGridAssembly G T D pivots hn hp)

 theorem heights_nonnegative : ∀u,0≤output.gridded.source.merges.height u := by
  apply output.gridded.source.height_nonnegative
  rw [output.source_eq]
  intro r hr
  exact le_of_lt (output.source.records_positive r hr)

 theorem terminal_scc (W : ℝ) (hW : 0≤W)
    (s t : Fin output.source.computed.prepared.packing.arrays.inverse.size) :
    forestBottleneckValue output.gridded.source.forest output.gridded.source.merges.height output.terminal s t≤(W:WithTop ℝ) ↔
      DirThresholdSCC G T D (fun w=>w≤W)
        (output.source.computed.prepared.packing.index.symm s) (output.source.computed.prepared.packing.index.symm t) := by
  exact output.scc W hW _ _
end RuntimeLocalGridAssembly

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (pivots : List (Fin G.n)) (hn : pivots.Nodup) (hp : ∀v,v∈pivots ↔ v∈D.A)

structure RuntimeRoundedForest where
  source : RuntimeClassFlattening G T D pivots hn hp
  height : Fin ((source.source.source.computed.prepared.packing.arrays.inverse.size+
    source.source.source.joinPacking.pivotArrays.inverse.size)+
      (sortLocalJoinRecords source.source.gridded.source.records).val.length)→ℝ
  height_eq : ∀u,height u=roundedForestHeight source.source.gridded source.source.heights_nonnegative u

noncomputable def buildRuntimeRoundedForest (hmst : T.IsMST)
    (tables : StoredRadialTables (localRadialParams G T D))
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges) :
    Comp (RuntimeRoundedForest G T D pivots hn hp) :=
  Comp.bind (flattenRuntimeLocalClasses G T D pivots hn hp hmst tables cuts hc) fun source=>
  Comp.bind (buildRoundedForestHeights source.source.gridded source.source.heights_nonnegative) fun height=>
    Comp.pure ⟨source,height.val,height.property⟩

namespace RuntimeRoundedForest
variable {G T D pivots hn hp} (output : RuntimeRoundedForest G T D pivots hn hp)

 theorem threshold_forward (W : ℝ) (hW : 0≤W)
    (s t : Fin output.source.source.source.computed.prepared.packing.arrays.inverse.size)
    (h : DirThresholdSCC G T D (fun w=>w≤W)
      (output.source.source.source.computed.prepared.packing.index.symm s)
      (output.source.source.source.computed.prepared.packing.index.symm t)) :
    forestBottleneckValue output.source.flattened.rewired.forest output.height output.source.source.terminal s t≤(W:WithTop ℝ) := by
  have hh : output.height=roundedForestHeight output.source.source.gridded output.source.source.heights_nonnegative :=
    funext output.height_eq
  rw [hh]
  exact flattenedForestThreshold_forward _ _ _ output.source.flattened s t W
    ((output.source.source.terminal_scc W hW s t).mpr h)

 theorem threshold_backward (W : ℝ) (hW : 0≤W)
    (s t : Fin output.source.source.source.computed.prepared.packing.arrays.inverse.size)
    (h : forestBottleneckValue output.source.flattened.rewired.forest output.height output.source.source.terminal s t≤(W:WithTop ℝ)) :
    DirThresholdSCC G T D (fun w=>w≤2*W)
      (output.source.source.source.computed.prepared.packing.index.symm s)
      (output.source.source.source.computed.prepared.packing.index.symm t) := by
  have hh : output.height=roundedForestHeight output.source.source.gridded output.source.source.heights_nonnegative :=
    funext output.height_eq
  rw [hh] at h
  exact (output.source.source.terminal_scc (2*W) (by linarith) s t).mp
    (flattenedForestThreshold_backward _ _ _ output.source.flattened s t W h)
end RuntimeRoundedForest
end SSSP.Local
