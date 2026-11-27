import SSSP.Local.RuntimeTinyJoinEvents
import SSSP.Local.RuntimeTinyRepresentatives

/-! The actual tiny event stream is sorted within each disjoint computed
component. All grouping and ordering facts are proved from the returned
representative array and actual bucket-sort permutations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)

abbrev RuntimeTinyRepresentativeArray :=
  {representative : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size //
    ∀B i,representative ((computed.trees B).block.embed i)=
      (computed.trees B).block.embed ((prelude.components B).components.representative i)}

theorem storedTinyOrder_mem (B : Fin computed.prepared.partition.size)
    (key : Fin (computed.trees B).block.graph.n) (e : Fin (computed.trees B).block.graph.m) :
    e∈(buildStoredLocalTypeIOrders p prelude).val B key ↔
      e∈(prelude.components B).retained ∧
        (prelude.components B).components.representative ((computed.trees B).block.graph.u e)=key := by
  simp only [buildStoredLocalTypeIOrders,buildDependentTable_val]
  rw [(sortSubthresholdEdgeBuckets_perm (prelude.components B) key).mem_iff,
    buildSubthresholdEdgeBuckets_val]
  simp only [List.mem_filter,decide_eq_true_eq]

theorem storedTinyOrder_sorted (B : Fin computed.prepared.partition.size)
    (key : Fin (computed.trees B).block.graph.n) :
    ((buildStoredLocalTypeIOrders p prelude).val B key).Pairwise
      (fun e f =>(computed.trees B).block.graph.w e≤(computed.trees B).block.graph.w f) := by
  simp only [buildStoredLocalTypeIOrders,buildDependentTable_val]
  exact sortSubthresholdEdgeBuckets_sorted (prelude.components B) key

theorem storedTinyRecord_group (representative : RuntimeTinyRepresentativeArray p prelude)
    (B : Fin computed.prepared.partition.size) (key : Fin (computed.trees B).block.graph.n)
    (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size)
    (hr : record∈((buildStoredLocalTypeIOrders p prelude).val B key).map (runtimeTinyJoinRecord B)) :
    representative.val record.1=(computed.trees B).block.embed key := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  have hm := (storedTinyOrder_mem p prelude B key e).mp he
  change representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))=_
  rw [representative.property,hm.2]

theorem storedTinyBlock_order (representative : RuntimeTinyRepresentativeArray p prelude)
    (B : Fin computed.prepared.partition.size) :
    ((List.finRange (computed.trees B).block.graph.n).flatMap (fun key =>
      ((buildStoredLocalTypeIOrders p prelude).val B key).map (runtimeTinyJoinRecord B))).Pairwise
        (fun a b =>representative.val a.1=representative.val b.1 →a.2.2≤b.2.2) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro key _
    rw [List.pairwise_map]
    apply (storedTinyOrder_sorted p prelude B key).imp
    intro e f hef _
    exact hef
  · apply List.Pairwise.imp_of_mem (R:=fun a b =>a≠b) _ (List.nodup_finRange _)
    intro i j _ _ hij a ha b hb heq
    have ha' := storedTinyRecord_group p prelude representative B i a ha
    have hb' := storedTinyRecord_group p prelude representative B j b hb
    exact False.elim (hij ((computed.trees B).block.injective (ha'.symm.trans (heq.trans hb'))))

 theorem RuntimeTinyJoinEvents.group_order (representative : RuntimeTinyRepresentativeArray p prelude)
    (out : RuntimeTinyJoinEvents p prelude) :
    out.records.Pairwise (fun a b =>representative.val a.1=representative.val b.1 →a.2.2≤b.2.2) := by
  rw [out.records_eq,readRuntimeTinyJoinEvents_val,out.orders_eq,List.pairwise_flatMap]
  constructor
  · intro B _
    exact storedTinyBlock_order p prelude representative B
  · apply List.Pairwise.imp_of_mem (R:=fun B C =>B≠C) _ (List.nodup_finRange _)
    intro B C _ _ hBC a ha b hb heq
    obtain ⟨i,_,hai⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,_,hbj⟩ := List.mem_flatMap.mp hb
    have ha' := storedTinyRecord_group p prelude representative B i a hai
    have hb' := storedTinyRecord_group p prelude representative C j b hbj
    exact False.elim (runtimeBlockEmbeds_disjoint B C hBC i j (ha'.symm.trans (heq.trans hb')))

 theorem RuntimeTinyJoinEvents.group_stable (representative : RuntimeTinyRepresentativeArray p prelude)
    (out : RuntimeTinyJoinEvents p prelude)
    (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size) (hr : record∈out.records) :
    representative.val record.1=representative.val record.2.1 := by
  rw [out.records_eq,readRuntimeTinyJoinEvents_val,out.orders_eq] at hr
  obtain ⟨B,_,hB⟩ := List.mem_flatMap.mp hr
  obtain ⟨key,_,hkey⟩ := List.mem_flatMap.mp hB
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hkey
  have hm := (storedTinyOrder_mem p prelude B key e).mp he
  have hsame : (prelude.components B).components.representative ((computed.trees B).block.graph.u e)=
      (prelude.components B).components.representative ((computed.trees B).block.graph.v e) :=
    ((prelude.components B).components.same_iff _ _).mpr
      (reachableIn_of_edge (List.mem_toFinset.mpr hm.1) (Or.inl ⟨rfl,rfl⟩))
  change representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))=
    representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.v e))
  rw [representative.property,representative.property,hsame]

 theorem runtimeSelectedBlock_weight_positive (B : Fin computed.prepared.partition.size)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected) :
    0<(computed.trees B).block.graph.w e := by
  have hm : e∈(computed.trees B).block.tree.edges := by
    rw [←(computed.trees B).selected_spec]
    exact List.mem_toFinset.mpr he
  let block := (computed.trees B).block
  have hstep : runtimeTreeThresholdStep (localRadialParams G T data.decomp)
      computed.prepared.packing.index computed.prepared.partition computed.prepared.arcs
      (fun B =>(computed.trees B).block) (block.graph.w e)
      (computed.prepared.packing.index.symm (block.embed (block.graph.u e)))
      (computed.prepared.packing.index.symm (block.embed (block.graph.v e))) :=
    ⟨B,block.graph.u e,block.graph.v e,e,hm,Or.inl ⟨rfl,rfl⟩,
      (computed.prepared.packing.index.apply_symm_apply _).symm,
      (computed.prepared.packing.index.apply_symm_apply _).symm,le_rfl⟩
  obtain ⟨edge,_,hweight⟩ := runtimeTreeStep_intrastate (localRadialParams G T data.decomp)
    computed.prepared.packing.index computed.prepared.partition computed.prepared.arcs
    computed.prepared.arcs_complete (fun B =>(computed.trees B).block) hstep
  exact ((reducedGraph G T).w_pos edge).trans_le hweight

 theorem RuntimeTinyJoinEvents.records_positive (out : RuntimeTinyJoinEvents p prelude)
    (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size) (hr : record∈out.records) :
    0<record.2.2 := by
  rw [out.records_eq,readRuntimeTinyJoinEvents_val,out.orders_eq] at hr
  obtain ⟨B,_,hB⟩ := List.mem_flatMap.mp hr
  obtain ⟨key,_,hkey⟩ := List.mem_flatMap.mp hB
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hkey
  have hret := ((storedTinyOrder_mem p prelude B key e).mp he).1
  rw [(prelude.components B).retained_eq] at hret
  exact runtimeSelectedBlock_weight_positive B e (List.mem_filter.mp hret).1

 theorem RuntimeTinyJoinEvents.records_nonnegative (out : RuntimeTinyJoinEvents p prelude)
    (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size) (hr : record∈out.records) :
    0≤record.2.2 := by
  rw [out.records_eq,readRuntimeTinyJoinEvents_val] at hr
  obtain ⟨B,_,hB⟩ := List.mem_flatMap.mp hr
  obtain ⟨key,_,hkey⟩ := List.mem_flatMap.mp hB
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hkey
  exact (computed.trees B).block.graph.w_nonneg e

end SSSP.Local
