import SSSP.Local.RuntimeGlobalJoinEventCost

/-! Sizes of the actual integer-class global forest allocation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed}
    {packing : PackedVertexData data.pivotVertices}

 theorem RuntimeGlobalJoinForest.records_length (global : RuntimeGlobalJoinForest p packing) :
    global.forest.records.length=global.events.length := by
  rw [global.forest_eq]
  change (copyRoundedClassRecords (storedBucketOrder ClassifiedJoinRecord.classID global.events).val).val.length=_
  rw [copyRoundedClassRecords_val,List.length_map]
  exact (storedBucketOrder_perm ClassifiedJoinRecord.classID global.events).length_eq

 theorem buildRuntimeGlobalJoinForest_records_length
    (prelude : StoredLocalTypeIData p) (cuts : List (Fin (reducedGraph G T).m))
    (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n)
    (terminal : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size) :
    (buildRuntimeGlobalJoinForest p prelude packing cuts hcuts hmst hlarge terminal).val.forest.records.length≤
      2*computed.prepared.packing.arrays.inverse.size+cuts.length := by
  rw [RuntimeGlobalJoinForest.records_length]
  change (buildRuntimeGlobalJoinEvents p prelude packing cuts hcuts hmst hlarge terminal).val.length≤_
  exact buildRuntimeGlobalJoinEvents_length p prelude packing cuts hcuts hmst hlarge terminal

end SSSP.Local
