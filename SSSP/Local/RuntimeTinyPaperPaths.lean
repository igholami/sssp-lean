import SSSP.Local.RuntimeTinyJoinSoundness
import SSSP.Local.RuntimeCutoffThetaBound

/-! Below a block cutoff, runtime join paths cannot take an attachment edge.
Every selected edge of such a path is in the actual copied tiny stream. -/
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

theorem weak_record_runtime (W : ℝ) {u v : Fin computed.prepared.packing.arrays.inverse.size}
    (h : thresholdRecordEdge out.records W u v) :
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
    hv.trans (computed.prepared.packing.index.apply_symm_apply v).symm,hweight.trans_le hw⟩

theorem below_cutoff_runtime_lift (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    (B : Fin computed.prepared.partition.size) (hns : 2 ≤ (computed.trees B).block.graph.n)
    (W : ℝ) (hcut : W < (prelude.cutoffs.2 B).value)
    (s : StateVertex (localRadialParams G T data.decomp))
    (hs : computed.prepared.partition.stateBlock (computed.prepared.packing.index s)=B)
    {v : JoinVertex G T data.decomp}
    (path : Relation.ReflTransGen (RuntimeJoinEdge G T data.decomp computed.prepared.packing.index
      computed.prepared.partition computed.prepared.arcs (fun C =>(computed.trees C).block) W) (.inl s) v) :
    ∃t,v=.inl t ∧computed.prepared.partition.stateBlock (computed.prepared.packing.index t)=B ∧
      Relation.ReflTransGen (symmetricThresholdRecordEdge out.records W)
        (computed.prepared.packing.index s) (computed.prepared.packing.index t) := by
  induction path with
  | refl => exact ⟨s,rfl,hs,Relation.ReflTransGen.refl⟩
  | @tail mid last hpath hedge ih =>
    obtain ⟨t,rfl,htB,hrecords⟩ := ih
    cases last with
    | inr pivot =>
      obtain ⟨_,th,hth,hle⟩ := hedge
      have htheta := runtimeCutoff_le_theta p prelude hmst hlarge B hns
        (computed.prepared.packing.index t) htB th (by simpa only [Equiv.symm_apply_apply] using hth)
      exact False.elim (not_lt_of_ge htheta (hle.trans_lt hcut))
    | inl t' =>
      obtain ⟨C,i,j,e,hm,hstep,hu,hv,hw⟩ := hedge
      have htC : computed.prepared.partition.stateBlock (computed.prepared.packing.index t)=C :=
        ((computed.trees C).block.range_iff _).mpr ⟨i,hu⟩
      have hCB : C=B := htC.symm.trans htB
      clear htC
      subst C
      have ht'B : computed.prepared.partition.stateBlock (computed.prepared.packing.index t')=B :=
        ((computed.trees B).block.range_iff _).mpr ⟨j,hv⟩
      have hsel : e∈(computed.trees B).selected := List.mem_toFinset.mp ((computed.trees B).selected_spec.symm ▸ hm)
      have hret : e∈(prelude.components B).retained := by
        rw [(prelude.components B).retained_eq]
        exact List.mem_filter.mpr ⟨hsel,decide_eq_true (hw.trans_lt hcut)⟩
      have hrecord := out.contains_retained B e hret
      change ((computed.trees B).block.embed ((computed.trees B).block.graph.u e),
        (computed.trees B).block.embed ((computed.trees B).block.graph.v e),(computed.trees B).block.graph.w e)∈out.records at hrecord
      refine ⟨t',rfl,ht'B,Relation.ReflTransGen.tail hrecords ?_⟩
      rcases hstep with ⟨hui,hvj⟩|⟨hvj,hui⟩
      · rw [hui,hvj,hu,hv] at hrecord
        exact ⟨_,Or.inl hrecord,hw⟩
      · rw [hvj,hui,hu,hv] at hrecord
        exact ⟨_,Or.inr hrecord,hw⟩
end RuntimeTinyJoinEvents
end SSSP.Local
