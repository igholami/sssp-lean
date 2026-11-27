import SSSP.Local.RuntimeGlobalAlignedParentHeight
import SSSP.Local.RuntimeUnalignedActivationBound
import SSSP.Local.ClassedJoinForestArbitraryThreshold

/-! A global first-parent height witnesses activation of its actual state
fiber below twice that height. Unaligned parents therefore exceed half the
retained key; an unaligned parent also proves that a block name exists. -/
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

 theorem runtimeGlobal_parent_activeAt_double (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (global : RuntimeGlobalJoinForest p packing)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude representative))
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (parent : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size+global.forest.records.length))
    (hp : global.forest.index.forest.parent (global.forest.index.leaf
      (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative s)))=some parent)
    (W : ℝ) (hW : 0<W) (hheight : global.forest.index.height parent<W) :
    runtimeActiveState p prelude (2*W) s := by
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
  have hq : (global.forest.index.query anchor v).val<(W : WithTop ℝ) := by
    rw [KruskalMergeIndex.query_val,hlca]
    exact WithTop.coe_lt_coe.mpr hheight
  rw [global.forest_eq] at hq
  have hpath := buildClassedJoinForest_strict_original_sound global.events W hW anchor v hq
  rw [originals] at hpath
  have hpath' : Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) (2*W))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inl (computed.prepared.packing.index.symm s)))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) other) := by
    rw [hother,runtimeJoinProjection_state,Equiv.apply_symm_apply]
    exact hpath
  have hn : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inl (computed.prepared.packing.index.symm s))≠
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) other := by
    rw [hother,runtimeJoinProjection_state,Equiv.apply_symm_apply]
    exact Ne.symm hne
  have ha := (runtimeGlobalJoinOriginals_path_sound_join p prelude out representative packing hmst hlarge _
    (by positivity) cuts hcuts (.inl (computed.prepared.packing.index.symm s)) other hn hpath').1
  simpa only [runtimeJoinActive,Equiv.apply_symm_apply] using ha

 theorem runtimeGlobal_unalignedParent_named (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (global : RuntimeGlobalJoinForest p packing)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude representative))
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (unaligned : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).classID=none)
    (parent : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size+global.forest.records.length))
    (hp : global.forest.index.forest.parent (global.forest.index.leaf
      (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative s)))=some parent) :
    ∃record name key,p.blockNames (computed.prepared.partition.stateBlock s)=some (record,name,key) := by
  let W := max (global.forest.index.height parent) 0+1
  have hW : 0<W := by have hh:=le_max_right (global.forest.index.height parent) 0;dsimp only [W];linarith
  have hh : global.forest.index.height parent<W := by
    have h:=le_max_left (global.forest.index.height parent) 0;dsimp only [W];linarith
  have ha := runtimeGlobal_parent_activeAt_double p prelude out representative packing hmst hlarge
    cuts hcuts global originals s parent hp W hW hh
  rcases ha with ⟨t,th,ht,hth,_⟩|⟨i,hi,_⟩
  · exact runtimeBlockName_present_of_theta p _ t ht th hth
  · rw [unaligned] at hi
    cases hi

 theorem runtimeGlobal_unalignedParent_ge_halfName (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (global : RuntimeGlobalJoinForest p packing)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude representative))
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (unaligned : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ)
    (hname : p.blockNames (computed.prepared.partition.stateBlock s)=some (record,name,key))
    (parent : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size+global.forest.records.length))
    (hp : global.forest.index.forest.parent (global.forest.index.leaf
      (Fin.castAdd packing.inverse.size (runtimeGlobalTerminalSpec p prelude representative s)))=some parent) :
    key/2≤global.forest.index.height parent := by
  have hn : (nameRuntimeAttachment p.index p.attachments.names (computed.prepared.partition.stateBlock s)).val=
      some (record,name,key) := by rw [←p.blockNames_eq];exact hname
  have hpos := (namedRuntimeAttachment_bounds G T data.decomp hmst hlarge p.index computed.prepared p.base p.attachments
    _ record name key hn).1
  by_contra hlt
  have ha := runtimeGlobal_parent_activeAt_double p prelude out representative packing hmst hlarge cuts hcuts
    global originals s parent hp (key/2) (by positivity) (lt_of_not_ge hlt)
  have heq : 2*(key/2)=key := by ring
  rw [heq] at ha
  exact runtimeUnaligned_notActive p prelude hmst hlarge _ unaligned record name key hname s rfl ha

end SSSP.Local
