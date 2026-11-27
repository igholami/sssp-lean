import SSSP.Local.RuntimeTinyJoinEvents

/-! Total tiny-stream copy cost is linear in the packed state array. The only
comparison sorting is the already proved per-component O(log localB) stage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

theorem storedTinyOrder_total_length (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) (B : Fin computed.prepared.partition.size) :
    ((List.finRange (computed.trees B).block.graph.n).map
      (fun key => ((buildStoredLocalTypeIOrders p prelude).val B key).length)).sum=
        (prelude.components B).retained.length := by
  simp only [buildStoredLocalTypeIOrders,buildDependentTable_val]
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  calc
    _ = ∑key : Fin (computed.trees B).block.graph.n,
        ((buildSubthresholdEdgeBuckets (prelude.components B)).val key).length := by
      apply Finset.sum_congr rfl
      intro key _
      exact (sortSubthresholdEdgeBuckets_perm (prelude.components B) key).length_eq
    _ = _ := buildSubthresholdEdgeBuckets_total_length (prelude.components B)

theorem RuntimeTinyJoinEvents.records_length
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    (out : RuntimeTinyJoinEvents p prelude) :
    out.records.length=∑B : Fin computed.prepared.partition.size,(prelude.components B).retained.length := by
  rw [out.records_eq,readRuntimeTinyJoinEvents_val]
  simp only [List.length_flatMap,List.length_map]
  rw [out.orders_eq]
  simp_rw [storedTinyOrder_total_length p prelude]
  rw [←List.ofFn_eq_map,List.sum_ofFn]

theorem RuntimeTinyJoinEvents.records_length_le
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    (out : RuntimeTinyJoinEvents p prelude) :
    out.records.length≤computed.prepared.packing.arrays.inverse.size := by
  rw [out.records_length]
  exact storedTypeI_retained_length_sum p prelude

theorem readRuntimeTinyJoinEvents_cost_actual (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) :
    (readRuntimeTinyJoinEvents p (buildStoredLocalTypeIOrders p prelude).val (List.finRange _)).cost≤
      computed.prepared.partition.size+14*computed.prepared.packing.arrays.inverse.size := by
  rw [readRuntimeTinyJoinEvents_cost,List.length_finRange]
  simp_rw [storedTinyOrder_total_length p prelude]
  rw [List.sum_map_add]
  simp_rw [List.sum_map_mul_left]
  rw [←List.ofFn_eq_map,List.sum_ofFn,←List.ofFn_eq_map,List.sum_ofFn]
  have hn := runtimeBlockGraph_sizes_sum (computed:=computed)
  have he := storedTypeI_retained_length_sum p prelude
  omega

theorem buildRuntimeTinyJoinEvents_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (prelude : StoredLocalTypeIData p) :
    (buildRuntimeTinyJoinEvents p prelude).cost≤3*computed.prepared.partition.size+
      (26+6*Nat.clog 2 (localB G.n+2))*computed.prepared.packing.arrays.inverse.size := by
  have ho := buildStoredLocalTypeIOrders_cost_packed p hmst prelude
  have hr := readRuntimeTinyJoinEvents_cost_actual p prelude
  unfold buildRuntimeTinyJoinEvents
  rw [Comp.bindWith_cost]
  change (buildStoredLocalTypeIOrders p prelude).cost+
    (readRuntimeTinyJoinEvents p (buildStoredLocalTypeIOrders p prelude).val (List.finRange _)).cost≤_
  nlinarith

end SSSP.Local
