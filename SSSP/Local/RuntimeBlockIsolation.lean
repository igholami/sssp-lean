import SSSP.Local.RuntimeTinyPaperPaths

/-! Runtime block isolation at every threshold below all finite attachment values. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

noncomputable def runtimeBlockSelectedRecords (B : Fin computed.prepared.partition.size) :
    List (WeightedMergeRecord computed.prepared.packing.arrays.inverse.size) :=
  (computed.trees B).selected.map fun e =>
    ((computed.trees B).block.embed ((computed.trees B).block.graph.u e),
     (computed.trees B).block.embed ((computed.trees B).block.graph.v e),
     (computed.trees B).block.graph.w e)

theorem theta_isolated_runtime_lift
    (B : Fin computed.prepared.partition.size)
    (W : ℝ)
    (hisolated : ∀t,computed.prepared.partition.stateBlock (computed.prepared.packing.index t)=B →
      ∀th : ℝ, theta (localRadialParams G T data.decomp) t= (th : WithTop ℝ) → W<th)
    (s : StateVertex (localRadialParams G T data.decomp))
    (hs : computed.prepared.partition.stateBlock (computed.prepared.packing.index s)=B)
    {v : JoinVertex G T data.decomp}
    (path : Relation.ReflTransGen (RuntimeJoinEdge G T data.decomp computed.prepared.packing.index
      computed.prepared.partition computed.prepared.arcs (fun C =>(computed.trees C).block) W) (.inl s) v) :
    ∃t,v=.inl t ∧computed.prepared.partition.stateBlock (computed.prepared.packing.index t)=B ∧
      Relation.ReflTransGen (symmetricThresholdRecordEdge (runtimeBlockSelectedRecords B) W)
        (computed.prepared.packing.index s) (computed.prepared.packing.index t) := by
  induction path with
  | refl => exact ⟨s,rfl,hs,Relation.ReflTransGen.refl⟩
  | @tail mid last hpath hedge ih =>
    obtain ⟨t,rfl,htB,hrecords⟩ := ih
    cases last with
    | inr pivot =>
      obtain ⟨_,th,hth,hle⟩ := hedge
      have htheta := hisolated t htB th hth
      exact False.elim (not_lt_of_ge hle htheta)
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
      have hrecord : ((computed.trees B).block.embed ((computed.trees B).block.graph.u e),
          (computed.trees B).block.embed ((computed.trees B).block.graph.v e),
          (computed.trees B).block.graph.w e) ∈ runtimeBlockSelectedRecords B :=
        List.mem_map.mpr ⟨e,hsel,rfl⟩
      change ((computed.trees B).block.embed ((computed.trees B).block.graph.u e),
        (computed.trees B).block.embed ((computed.trees B).block.graph.v e),(computed.trees B).block.graph.w e)∈runtimeBlockSelectedRecords B at hrecord
      refine ⟨t',rfl,ht'B,Relation.ReflTransGen.tail hrecords ?_⟩
      rcases hstep with ⟨hui,hvj⟩|⟨hvj,hui⟩
      · rw [hui,hvj,hu,hv] at hrecord
        exact ⟨_,Or.inl hrecord,hw⟩
      · rw [hvj,hui,hu,hv] at hrecord
        exact ⟨_,Or.inr hrecord,hw⟩

end SSSP.Local
