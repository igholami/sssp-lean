import SSSP.Local.RuntimeMiddleConnectivity
import SSSP.Local.RuntimeUnalignedSeparation
import SSSP.Primitives.GroupedEquivalenceTransport

/-! Actual middle queries within an unaligned block lie below half the
retained attachment name, as do all selected physical block edges. -/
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
namespace RuntimeMiddleJoinForest
variable (out : RuntimeMiddleJoinForest p prelude hlarge representative)

 theorem source_event_mem (event : RuntimeMiddleJoinEvent p prelude) (he : event∈out.source.events) :
    event.rounded∈out.records := by
  rw [out.records_eq]
  exact List.mem_map.mpr ⟨event,out.ordered_perm.mem_iff.mpr he,rfl⟩

 theorem source_unions_stable {a b : Fin computed.prepared.packing.arrays.inverse.size}
    (hab : UFOp.union a b∈out.source.unionOps) :
    computed.prepared.partition.stateBlock a=computed.prepared.partition.stateBlock b := by
  obtain ⟨event,_,he⟩ := List.mem_map.mp hab
  have he' : event.original.2.source=a ∧event.original.2.target=b := by simpa only [UFOp.union.injEq] using he
  rw [←he'.1,←he'.2]
  exact (RuntimeMiddleJoinEvent.source_block p prelude event).trans
    (RuntimeMiddleJoinEvent.target_block p prelude event).symm

 theorem block_bottleneck_lt_halfName (presence : RuntimeMiddleGridPresence prelude) (hmst : T.IsMST)
    (B : Fin computed.prepared.partition.size) (hns : 2≤(computed.trees B).block.graph.n)
    (unaligned : (prelude.cutoffs.2 B).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (u v : Fin (computed.trees B).block.graph.n) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf
      ((computed.trees B).block.embed u) ((computed.trees B).block.embed v)<((key/2 : ℝ) : WithTop ℝ) := by
  have hp := (p.block_name_bounds hmst hlarge B record name key hname hns).1
  apply (out.strict_threshold _ _ (key/2) (by positivity)).mpr
  have path := out.source.block_connected (representative := representative) presence B unaligned u v
  apply eqvGen_transport_group computed.prepared.partition.stateBlock B
    (fun _ _ hab =>out.source_unions_stable hab) ?_ path ?_
  · intro a b hab ha
    obtain ⟨event,hev,he⟩ := List.mem_map.mp hab
    have he' : event.original.2.source=a ∧event.original.2.target=b := by simpa only [UFOp.union.injEq] using he
    have hB : event.original.1=B := (RuntimeMiddleJoinEvent.source_block p prelude event).symm.trans
      (by rw [he'.1];exact ha)
    have hew := runtimeUnaligned_edge_lt_halfName p prelude hmst hlarge event.original.1
      (by rw [hB];exact hns) event.unaligned record name key (by rw [hB];exact hname)
      event.original.2.edge
    have hweight : event.lower<key/2 := event.lower_le.trans_lt (event.original.2.weight_eq.trans_lt hew)
    have hr := out.source_event_mem event hev
    refine ⟨event.lower,?_,hweight⟩
    change (event.original.2.source,event.original.2.target,event.lower)∈out.records at hr
    simpa only [he'.1,he'.2] using hr
  · exact (runtimeTinyRepresentative_block p prelude representative _).trans
      (((computed.trees B).block.range_iff _).mpr ⟨u,rfl⟩)

 theorem same_block_bottleneck_lt_halfName (presence : RuntimeMiddleGridPresence prelude) (hmst : T.IsMST)
    (B : Fin computed.prepared.partition.size) (hns : 2≤(computed.trees B).block.graph.n)
    (unaligned : (prelude.cutoffs.2 B).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hu : computed.prepared.partition.stateBlock u=B) (hv : computed.prepared.partition.stateBlock v=B) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<((key/2 : ℝ) : WithTop ℝ) := by
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp hu
  obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hv
  have hc := out.block_bottleneck_lt_halfName presence hmst B hns unaligned record name key hname i j
  simpa only [hi,hj] using hc

end RuntimeMiddleJoinForest
end SSSP.Local
