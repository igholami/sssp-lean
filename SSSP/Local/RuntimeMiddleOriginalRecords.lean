import SSSP.Local.RuntimeMiddleConnectivity

/-! The actual significant middle events retain original weights and every
selected edge at or above its actual block cutoff. -/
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
namespace RuntimeMiddleJoinStream
variable (stream : RuntimeMiddleJoinStream p prelude hlarge)

 def originalRecords : List (WeightedMergeRecord computed.prepared.packing.arrays.inverse.size) :=
  stream.events.map (fun event =>(event.original.2.source,event.original.2.target,event.original.2.weight))

 theorem contains_selected_weighted (presence : RuntimeMiddleGridPresence prelude)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected)
    (habove : (prelude.cutoffs.2 B).value≤(computed.trees B).block.graph.w e) :
    (representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.u e)),
      representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.v e)),
      (computed.trees B).block.graph.w e)∈stream.originalRecords := by
  have hns := runtimeSelectedBlock_nontrivial B e he
  obtain ⟨grid,hgrid⟩ := Option.isSome_iff_exists.mp (presence B hns unaligned)
  let sources := readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h =>h)
  have hm : e∈sources.val.map RuntimeMiddleJoinSource.edge := by
    rw [readRuntimeMiddleJoinSources_edgeIDs]
    exact List.mem_filter.mpr ⟨he,decide_eq_true habove⟩
  obtain ⟨source,hs,hsource⟩ := List.mem_map.mp hm
  have horiginal : (⟨B,source⟩ : (B : Fin computed.prepared.partition.size)×RuntimeMiddleJoinSource p prelude B)∈
      (buildRuntimeMiddleBlockEvents p prelude hlarge B).val.map RuntimeMiddleJoinEvent.original := by
    rw [buildRuntimeMiddleBlockEvents_originals prelude hlarge B unaligned grid hgrid]
    exact List.mem_map.mpr ⟨source,hs,rfl⟩
  obtain ⟨event,hev,horiginal⟩ := List.mem_map.mp horiginal
  have hevent : event∈stream.events := by
    rw [stream.events_eq]
    apply List.mem_flatMap.mpr
    refine ⟨B,List.mem_finRange _,?_⟩
    rw [stream.cache_eq]
    exact hev
  apply List.mem_map.mpr
  refine ⟨event,hevent,?_⟩
  rw [horiginal,source.source_eq,source.target_eq,source.weight_eq,hsource,
    representative.property,representative.property]

end RuntimeMiddleJoinStream
end SSSP.Local
