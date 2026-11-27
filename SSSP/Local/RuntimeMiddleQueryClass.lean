import SSSP.Local.RuntimeMiddleForestSemantics
import SSSP.Local.GroupedSortedRecordWitness
import SSSP.Local.RuntimeGlobalTerminalMap

/-! Positive actual middle queries select a retained event in the queried
runtime block, and hence that block's concrete separate-grid class. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

 theorem positive_query_event (a b : Fin computed.prepared.packing.arrays.inverse.size)
    (H : ℝ) (hH : 0<H)
    (hvalue : forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf a b=(H : WithTop ℝ)) :
    ∃event∈out.ordered,event.lower=H ∧event.original.1=computed.prepared.partition.stateBlock a := by
  rw [out.bottleneck] at hvalue
  obtain ⟨record,hr,hweight,hgroup⟩ := out.raw.positive_bottleneck_record computed.prepared.partition.stateBlock
    out.records_stable (representative.val a) (representative.val b) H hH hvalue
  rw [out.records_eq] at hr
  obtain ⟨event,he,heq⟩ := List.mem_map.mp hr
  have hs := congrArg Prod.fst heq
  have hw := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.2) heq
  refine ⟨event,he,hw.trans hweight,?_⟩
  have hsrc := RuntimeMiddleJoinEvent.source_block p prelude event
  change event.original.2.source=record.1 at hs
  exact hsrc.symm.trans ((congrArg computed.prepared.partition.stateBlock hs).trans
    (hgroup.trans (runtimeTinyRepresentative_block p prelude representative a)))

end RuntimeMiddleJoinForest
end SSSP.Local
