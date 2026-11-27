import SSSP.Local.RuntimeTinyJoinEventCost
import SSSP.Local.SortedRecordedJoinForest
import SSSP.Primitives.ForestHeightFlattening
import SSSP.Primitives.TerminalPrunedBottleneck
import SSSP.Primitives.TerminalForestPruningWitnesses

/-! One reconstruction pass consumes all tiny-component chunks. It does not
sort the concatenation: each component was already sorted in its own bucket.
Equal-height suppression and terminal pruning retain only useful branch nodes.
The grouped threshold certificate is proved separately from this implementation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

structure RuntimeTinyJoinForest (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) where
  source : RuntimeTinyJoinEvents p prelude
  raw : SortedRecordForestData source.records
  flattened : HeightFlattenedForest raw.forest (enumeratedKruskalLeaf source.records) raw.merges.height
  result : TerminalForestPruning.TerminalPrunedForest flattened.rewired.forest
    (enumeratedKruskalLeaf source.records) raw.merges.height

noncomputable def buildRuntimeTinyJoinForest (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) : Comp (RuntimeTinyJoinForest p prelude) :=
  Comp.bind (buildRuntimeTinyJoinEvents p prelude) fun source =>
  Comp.bind (buildSortedRecordForestData source.records) fun raw =>
  Comp.bind (flattenForestHeights raw.forest (enumeratedKruskalLeaf source.records) raw.merges.height) fun flat =>
  Comp.bind (TerminalForestPruning.buildTerminalPrunedForest flat.rewired.forest
    (enumeratedKruskalLeaf source.records) raw.merges.height) fun pruned =>
    Comp.pure ⟨source,raw,flat,pruned⟩

 theorem buildRuntimeTinyJoinForest_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (prelude : StoredLocalTypeIData p)
    (hn : 1≤computed.prepared.packing.arrays.inverse.size) :
    (buildRuntimeTinyJoinForest p prelude).cost≤3*computed.prepared.partition.size+
      (514+6*Nat.clog 2 (localB G.n+2))*computed.prepared.packing.arrays.inverse.size+
      3*computed.prepared.packing.arrays.inverse.size*ufB1 computed.prepared.packing.arrays.inverse.size+2 := by
  let source := buildRuntimeTinyJoinEvents p prelude
  let raw := buildSortedRecordForestData source.val.records
  let flat := flattenForestHeights raw.val.forest (enumeratedKruskalLeaf source.val.records) raw.val.merges.height
  let pruned := TerminalForestPruning.buildTerminalPrunedForest flat.val.rewired.forest
    (enumeratedKruskalLeaf source.val.records) raw.val.merges.height
  have hs := buildRuntimeTinyJoinEvents_cost p hmst prelude
  have he := source.val.records_length_le
  have hr := buildSortedRecordForestData_cost source.val.records hn
  have hf := flattenForestHeights_cost raw.val.forest (enumeratedKruskalLeaf source.val.records) raw.val.merges.height
  have hp := TerminalForestPruning.buildTerminalPrunedForest_cost flat.val.rewired.forest
    (enumeratedKruskalLeaf source.val.records) raw.val.merges.height
  change source.cost≤_ at hs
  change raw.cost≤_ at hr
  change flat.cost≤_ at hf
  change pruned.cost≤_ at hp
  simp only [buildRuntimeTinyJoinForest,Comp.bind_cost',Comp.pure_cost]
  change source.cost+(raw.cost+(flat.cost+(pruned.cost+0)))≤_
  nlinarith

 theorem RuntimeTinyJoinForest.bottleneck
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    (out : RuntimeTinyJoinForest p prelude)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v=
      forestBottleneckValue out.raw.forest out.raw.merges.height (enumeratedKruskalLeaf out.source.records) u v := by
  rw [out.result.bottleneck,out.flattened.bottleneck]

 theorem RuntimeTinyJoinForest.terminal_descendant
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    (out : RuntimeTinyJoinForest p prelude) (u : Fin out.result.size) :
    ∃v,out.result.forest.IsAncestor u (out.result.terminalLeaf v) :=
  out.result.terminal_descendant u

 theorem RuntimeTinyJoinForest.terminal_injective
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    (out : RuntimeTinyJoinForest p prelude) : Function.Injective out.result.terminalLeaf :=
  out.result.terminalLeaf_injective (enumeratedKruskalLeaf_injective _)

end SSSP.Local
