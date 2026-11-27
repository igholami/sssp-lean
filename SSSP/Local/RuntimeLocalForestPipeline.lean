import SSSP.Local.RuntimeLocalGlobalExpansion
import SSSP.Local.RuntimeSeparateLowerBound
import SSSP.Local.RuntimeGlobalAlignedParentHeight

/-! Complete retained-input numeric local forest construction. Owner/radial
preparation, tiny and middle forests, pivot packing, the global class forest,
and the final graft all execute inside the returned computation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

structure RuntimeLocalForestPipeline (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hlarge : 2*(L G.n)^4<G.n) where
  source : RuntimeLocalInnerPipeline G T hlarge
  pivots : PackedVertexData source.source.source.radial.owners.pivotVertices
  global : RuntimeGlobalJoinForest source.source.source.supportData pivots
  joined : RuntimeLocalGlobalExpansion source.inner pivots global
  lowerBound : RuntimeSeparateLowerBound source.source.localData
  cuts_complete : ∀e,e∈source.source.source.radial.owners.assignment.cutList ↔
    e∈source.source.source.radial.owners.decomp.cutEdges
  originals : global.events.map ClassifiedJoinRecord.original=
    runtimeGlobalJoinOriginals source.source.source.supportData source.source.localData pivots
      source.source.source.radial.owners.assignment.cutList
      (runtimeGlobalTerminalSpec source.source.source.supportData source.source.localData source.inner.representative)

 theorem buildRuntimeLocalInnerPipeline_cutList (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) (e : Fin (reducedGraph G T).m) :
    e∈(buildRuntimeLocalInnerPipeline G T hmst hlarge).val.source.source.radial.owners.assignment.cutList ↔
      e∈(buildRuntimeLocalInnerPipeline G T hmst hlarge).val.source.source.radial.owners.decomp.cutEdges := Iff.rfl

noncomputable def buildRuntimeLocalForestPipeline (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) : Comp (RuntimeLocalForestPipeline G T hlarge) := by
  let source := buildRuntimeLocalInnerPipeline G T hmst hlarge
  let owners := source.val.source.source.radial.owners
  let pivots := buildRuntimeJoinPivots owners
  have hcuts : ∀e∈owners.assignment.cutList,e∈owners.decomp.cutEdges := by
    intro e he
    exact (buildRuntimeLocalInnerPipeline_cutList G T hmst hlarge e).mp he
  let global := buildRuntimeGlobalJoinForest source.val.source.source.supportData source.val.source.localData
    pivots.val owners.assignment.cutList hcuts hmst hlarge source.val.inner.global.val
  let joined := buildRuntimeLocalGlobalExpansion source.val.inner pivots.val global.val
  have hlower : RuntimeSeparateLowerBound source.val.source.localData :=
    buildStoredLocalTypeIPrelude_lowerBound G T hmst hlarge
  have hterminal : source.val.inner.global.val=
      runtimeGlobalTerminalSpec source.val.source.source.supportData source.val.source.localData
        source.val.inner.representative := funext source.val.inner.global.property
  have horiginals : global.val.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals source.val.source.source.supportData source.val.source.localData pivots.val
        owners.assignment.cutList (runtimeGlobalTerminalSpec source.val.source.source.supportData
          source.val.source.localData source.val.inner.representative) := by
    rw [show global.val.events.map ClassifiedJoinRecord.original=_ from buildRuntimeGlobalJoinForest_originals
      source.val.source.source.supportData source.val.source.localData pivots.val hmst hlarge
        owners.assignment.cutList hcuts source.val.inner.global.val,hterminal]
  exact ⟨⟨source.val,pivots.val,global.val,joined.val,hlower,
      (fun e =>buildRuntimeLocalInnerPipeline_cutList G T hmst hlarge e),horiginals⟩,
    source.trace++pivots.trace++global.trace++joined.trace⟩

end SSSP.Local
