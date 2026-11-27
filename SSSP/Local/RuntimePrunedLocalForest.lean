import SSSP.Local.RuntimeRadialForestConstruction
import SSSP.Primitives.TerminalPrunedBottleneck

/-! Full computed radial local forest: input arrays, state/arc/component tables,
MST sweeps, real merge events, grid classification, equal-class suppression,
terminal/branch pruning, dense parent/depth/height arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (pivots : List (Fin G.n)) (hn : pivots.Nodup) (hp : ∀v,v∈pivots ↔ v∈D.A)

structure RuntimePrunedLocalForest where
  source : RuntimeRoundedForest G T D pivots hn hp
  result : TerminalForestPruning.TerminalPrunedForest source.source.flattened.rewired.forest
    source.source.source.terminal source.height

noncomputable def computeRuntimePrunedLocalForest (hmst : T.IsMST)
    (input : Comp (StoredRadialCoordinateInput (localRadialParams G T D)))
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges) :
    Comp (RuntimePrunedLocalForest G T D pivots hn hp) :=
  Comp.bind (computeRuntimeRadialForest G T D pivots hn hp hmst input cuts hc) fun source=>
  Comp.bind (TerminalForestPruning.buildTerminalPrunedForest source.source.flattened.rewired.forest
    source.source.source.terminal source.height) fun result=>Comp.pure ⟨source,result⟩

namespace RuntimePrunedLocalForest
variable {G T D pivots hn hp} (output : RuntimePrunedLocalForest G T D pivots hn hp)

 theorem threshold_forward (W : ℝ) (hW : 0≤W)
    (s t : Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size)
    (h : DirThresholdSCC G T D (fun w=>w≤W)
      (output.source.source.source.source.computed.prepared.packing.index.symm s)
      (output.source.source.source.source.computed.prepared.packing.index.symm t)) :
    forestBottleneckValue output.result.forest output.result.height output.result.terminalLeaf s t≤(W:WithTop ℝ) := by
  rw [output.result.bottleneck]
  exact output.source.threshold_forward W hW s t h

 theorem threshold_backward (W : ℝ) (hW : 0≤W)
    (s t : Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size)
    (h : forestBottleneckValue output.result.forest output.result.height output.result.terminalLeaf s t≤(W:WithTop ℝ)) :
    DirThresholdSCC G T D (fun w=>w≤2*W)
      (output.source.source.source.source.computed.prepared.packing.index.symm s)
      (output.source.source.source.source.computed.prepared.packing.index.symm t) := by
  rw [output.result.bottleneck] at h
  exact output.source.threshold_backward W hW s t h
end RuntimePrunedLocalForest
end SSSP.Local
