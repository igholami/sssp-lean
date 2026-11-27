import SSSP.Local.RuntimeGlobalJoinEvents
import SSSP.Local.RuntimeAlignedJoinOriginals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
  (packing : PackedVertexData data.pivotVertices)

noncomputable def runtimeGlobalJoinOriginals (cuts : List (Fin (reducedGraph G T).m))
    (terminal : Fin computed.prepared.packing.arrays.inverse.size → Fin computed.prepared.packing.arrays.inverse.size) :
    List (WeightedMergeRecord (computed.prepared.packing.arrays.inverse.size+packing.inverse.size)) :=
  let index := runtimeJoinIndex (computed := computed) packing
  let endpoint := runtimeJoinEndpoint (a := packing.inverse.size) terminal
  (((buildThetaJoinRecords G T data.decomp index computed.values.threshold
    ((List.finRange computed.prepared.packing.arrays.inverse.size).map computed.prepared.packing.index.symm)).val++
      cuts.map (corridorJoinRecord G T data.decomp index)).map
      (fun record =>(endpoint record.1,endpoint record.2.1,record.2.2)))++
    (List.finRange computed.prepared.partition.size).flatMap
      (runtimeAlignedBlockOriginals p prelude (fun v =>endpoint (Fin.castAdd packing.inverse.size v)))

 theorem relabelClassifiedEvents_map_originals {grid : DoublingGrid} {n m : ℕ}
    (mapping : Fin n → Fin m) (events : List (ClassifiedJoinRecord grid n)) :
    (relabelClassifiedEvents mapping events).val.map ClassifiedJoinRecord.original=
      (events.map ClassifiedJoinRecord.original).map
        (fun record =>(mapping record.1,mapping record.2.1,record.2.2)) := by
  rw [relabelClassifiedEvents_originals,List.map_map]
  rfl

theorem buildRuntimeGlobalJoinEvents_originals
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (terminal : Fin computed.prepared.packing.arrays.inverse.size → Fin computed.prepared.packing.arrays.inverse.size) :
    (buildRuntimeGlobalJoinEvents p prelude packing cuts hcuts hmst hlarge terminal).val.map
      ClassifiedJoinRecord.original=runtimeGlobalJoinOriginals p prelude packing cuts terminal := by
  have hmap : (buildRuntimeJoinEndpointMap (a := packing.inverse.size) terminal).val=
      runtimeJoinEndpoint (a := packing.inverse.size) terminal := by
    funext v
    exact buildRuntimeJoinEndpointMap_val terminal v
  unfold buildRuntimeGlobalJoinEvents runtimeGlobalJoinOriginals
  simp only [Comp.bind_val',appendClassifiedEvents_val,List.map_append,
    relabelClassifiedEvents_map_originals]
  rw [buildRuntimeAlignedJoinEvents_originals]
  rw [←List.map_append,buildRuntimeThetaJoinClasses_matches_thetaRecords,
    buildRuntimeCorridorJoinClasses_originals,hmap]
  rw [List.map_append]
end SSSP.Local
