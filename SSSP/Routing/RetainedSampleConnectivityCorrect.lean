import SSSP.Routing.RetainedSampleConnectivity
import SSSP.Routing.RetainedRoutingUFEdgeSet

/-! Exact graph meaning of the concrete sorted sample connectivity builder.
List/finset decoding is confined to these erased mathematical statements. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def sampledRecordEdges {G : PivotGraph} (records : List (SampledEdgeRecord G)) : Finset (Sym2 (Fin G.t)) :=
  (records.map fun record=>s(record.source,record.target)).toFinset

 theorem retainedSampleEndpointEdges {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} {rows : RetainedSampleRecordColumns capacity G n live}
    {before : ScalarArena capacity} (data : RetainedSampleSort rows before) :
    routingUFPassEdges data.readEndpoints data.count 0 (by omega) ∅=sampledRecordEdges data.records :=by
  have atIndex (i : Fin data.count) : (data.readEndpoints i).val=
      ((data.records[i.val]'(by rw [data.records_length];exact i.isLt)).source,
        (data.records[i.val]'(by rw [data.records_length];exact i.isLt)).target) :=by
    rw [data.readEndpoints_val,data.readRecord_at]
  apply Finset.ext
  intro e
  rw [routingUFPassEdges_mem]
  simp only [Finset.notMem_empty,false_or,Nat.zero_add,sampledRecordEdges,
    List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨i,_,_,same⟩
    refine ⟨data.records[i.val]'(by rw [data.records_length];exact i.isLt),List.getElem_mem _,?_⟩
    rwa [atIndex] at same
  · rintro ⟨record,member,same⟩
    obtain ⟨i,hi,hiRecord⟩:=List.mem_iff_getElem.mp member
    let index : Fin data.count:=⟨i,by rw [←data.records_length];exact hi⟩
    refine ⟨index,Nat.zero_le _,index.isLt,?_⟩
    rw [atIndex]
    change s((data.records[i]'hi).source,(data.records[i]'hi).target)=e
    rwa [hiRecord]

 theorem buildRetainedSampleConnectivity_correct {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} {rows : RetainedSampleRecordColumns capacity G n live}
    {before : ScalarArena capacity} (data : RetainedSampleSort rows before)
    (space : data.order.after.cursor+15+5*G.t≤capacity) (u v : Fin G.t) :
    ((buildRetainedSampleConnectivity data space).val.sameComponent u v).val=true ↔
      SubReachable (sampledRecordEdges rows.records) u v :=by
  rw [RetainedRoutingPartition.sameComponent_correct,retainedSampleEndpointEdges]
  have same : sampledRecordEdges data.records=sampledRecordEdges rows.records :=by
    apply Finset.ext
    intro e
    simp only [sampledRecordEdges,List.mem_toFinset]
    exact (data.records_perm.map fun record=>s(record.source,record.target)).mem_iff
  rw [same]

end SSSP.Routing
