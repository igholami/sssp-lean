import SSSP.Local.RuntimeGlobalJoinRecordSoundness

/-! Every actual global event endpoint is in the retained contraction image. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
    (representative : RuntimeTinyRepresentativeArray p prelude) (packing : PackedVertexData data.pivotVertices)

 theorem runtimeGlobalJoinOriginals_endpoint_preimage (hmst : T.IsMST)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (record : WeightedMergeRecord (computed.prepared.packing.arrays.inverse.size+packing.inverse.size))
    (hr : record∈runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude representative)) :
    (∃a,runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) a=record.1) ∧
      (∃b,runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) b=record.2.1) := by
  have he : strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) (record.2.2+1) record.1 record.2.1 :=
    ⟨record.2.2,hr,by linarith⟩
  obtain ⟨a,b,ha,hb,_,_,_⟩ := runtimeGlobalJoinOriginals_edge_witness p prelude representative packing hmst
    cuts hcuts (record.2.2+1) record.1 record.2.1 he
  exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

end SSSP.Local
