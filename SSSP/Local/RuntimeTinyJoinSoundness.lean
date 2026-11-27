import SSSP.Local.RuntimeTinyThresholdConnectivity
import SSSP.Local.RuntimeJoinConnectivity

/-! Every copied tiny edge is an actual retained block MST edge. Its computed
paths therefore imply the paper's local directed threshold connectivity. -/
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
namespace RuntimeTinyJoinEvents
variable (out : RuntimeTinyJoinEvents p prelude)

 theorem edge_runtime (W : ℝ) {u v : Fin computed.prepared.packing.arrays.inverse.size}
    (h : strictWeightedRecordEdge out.records W u v) :
    RuntimeJoinEdge G T data.decomp computed.prepared.packing.index computed.prepared.partition
      computed.prepared.arcs (fun B =>(computed.trees B).block) W
      (.inl (computed.prepared.packing.index.symm u)) (.inl (computed.prepared.packing.index.symm v)) := by
  obtain ⟨w,hr,hw⟩ := h
  rw [out.records_eq,readRuntimeTinyJoinEvents_val,out.orders_eq] at hr
  obtain ⟨B,_,hB⟩ := List.mem_flatMap.mp hr
  obtain ⟨key,_,hkey⟩ := List.mem_flatMap.mp hB
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hkey
  have hret := ((storedTinyOrder_mem p prelude B key e).mp he).1
  rw [(prelude.components B).retained_eq] at hret
  have hselected := (List.mem_filter.mp hret).1
  have htree : e∈(computed.trees B).block.tree.edges := by
    rw [←(computed.trees B).selected_spec]
    exact List.mem_toFinset.mpr hselected
  have hu := congrArg Prod.fst heq
  have hv := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.1) heq
  have hweight := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.2) heq
  change (computed.trees B).block.graph.w e=w at hweight
  change (computed.trees B).block.embed ((computed.trees B).block.graph.u e)=u at hu
  change (computed.trees B).block.embed ((computed.trees B).block.graph.v e)=v at hv
  exact ⟨B,_,_,e,htree,Or.inl ⟨rfl,rfl⟩,
    hu.trans (computed.prepared.packing.index.apply_symm_apply u).symm,
    hv.trans (computed.prepared.packing.index.apply_symm_apply v).symm,hweight.trans_le hw.le⟩

 theorem paths_scc (hmst : T.IsMST) (W : ℝ) (hW : 0≤W)
    {u v : Fin computed.prepared.packing.arrays.inverse.size}
    (h : Relation.EqvGen (strictWeightedRecordEdge out.records W) u v) :
    DirThresholdSCC G T data.decomp (fun w =>w≤W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  induction h with
  | rel u v huv =>
    exact (runtimeJoin_scc G T data.decomp computed.prepared.packing.index computed.prepared.partition
      computed.prepared.arcs computed.prepared.arcs_complete (fun B =>(computed.trees B).block)
      hmst W hW _ _).mp (Relation.ReflTransGen.single (out.edge_runtime W huv))
  | refl u => exact dirThresholdSCC_refl G T data.decomp hW _
  | symm u v huv ih => exact dirThresholdSCC_symm G T data.decomp ih
  | trans u v w huv hvw ih₁ ih₂ => exact dirThresholdSCC_trans G T data.decomp ih₁ ih₂

end RuntimeTinyJoinEvents
end SSSP.Local
