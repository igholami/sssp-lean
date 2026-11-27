import SSSP.Local.RuntimeGlobalJoinPathSoundness
import SSSP.Local.RuntimeGlobalJoinEndpointPreimage

/-! Actual global attachment parents of aligned state fibers cannot precede
the retained cutoff class. -/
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

 theorem runtimeGlobal_alignedParent_ge_cutoff (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (global : RuntimeGlobalJoinForest p packing)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude representative))
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (s : Fin computed.prepared.packing.arrays.inverse.size) (hs : computed.prepared.partition.stateBlock s=B)
    (parent : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size+global.forest.records.length))
    (hp : global.forest.index.forest.parent (global.forest.index.leaf
      (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative s)))=some parent) :
    (prelude.cutoffs.2 B).value≤global.forest.index.height parent := by
  let anchor := Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative s)
  obtain ⟨event,hev,v,hv,hne,hlca⟩ := global.leaf_parent_event anchor parent hp
  have hrecord : event.original∈runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative) := by
    rw [←originals]
    exact List.mem_map.mpr ⟨event,hev,rfl⟩
  have hpre := runtimeGlobalJoinOriginals_endpoint_preimage p prelude representative packing hmst cuts hcuts event.original hrecord
  have hother : ∃other,runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) other=v := by
    rcases hv with hv|hv
    · rw [hv];exact hpre.1
    · rw [hv];exact hpre.2
  obtain ⟨other,hother⟩ := hother
  by_contra hlt
  have hheight : global.forest.index.height parent<p.grid.grid.base i := by
    have hh := lt_of_not_ge hlt
    rwa [((prelude.cutoffs.2 B).aligned i hclass).1] at hh
  have hq : (global.forest.index.query anchor v).val<(p.grid.grid.base i : WithTop ℝ) := by
    rw [KruskalMergeIndex.query_val,hlca]
    exact WithTop.coe_lt_coe.mpr hheight
  rw [global.forest_eq] at hq
  have hpath := (buildClassedJoinForest_strict_boundary global.events i anchor v).mp hq
  rw [originals] at hpath
  have hpath' : Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) (prelude.cutoffs.2 B).value)
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inl (computed.prepared.packing.index.symm s)))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) other) := by
    rw [((prelude.cutoffs.2 B).aligned i hclass).1,hother,runtimeJoinProjection_state,Equiv.apply_symm_apply]
    exact Relation.EqvGen.mono (fun _ _ h =>h) _ _ hpath
  have hn : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inl (computed.prepared.packing.index.symm s))≠
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) other := by
    rw [hother,runtimeJoinProjection_state,Equiv.apply_symm_apply]
    exact Ne.symm hne
  exact runtimeGlobalAligned_no_strict_path p prelude out representative packing hmst hlarge
    cuts hcuts B i hclass s hs other hn hpath'

 theorem buildRuntimeGlobalJoinForest_originals
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (terminal : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size) :
    (buildRuntimeGlobalJoinForest p prelude packing cuts hcuts hmst hlarge terminal).val.events.map
      ClassifiedJoinRecord.original=runtimeGlobalJoinOriginals p prelude packing cuts terminal := by
  change (buildRuntimeGlobalJoinEvents p prelude packing cuts hcuts hmst hlarge terminal).val.map
    ClassifiedJoinRecord.original=_
  exact buildRuntimeGlobalJoinEvents_originals p prelude packing cuts hcuts hmst hlarge terminal

end SSSP.Local
