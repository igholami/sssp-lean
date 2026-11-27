import SSSP.Local.RuntimeTinyJoinSoundness

/-! Actual selected MST edges induce strict-threshold paper join paths. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

 theorem runtimeSelectedJoin_strict (hmst : T.IsMST) (B : Fin computed.prepared.partition.size)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected)
    (W : ℝ) (hw : (computed.trees B).block.graph.w e<W) :
    JoinConnected G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed ((computed.trees B).block.graph.u e)))
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed ((computed.trees B).block.graph.v e))) := by
  let block := (computed.trees B).block
  have hm : e∈block.tree.edges := by
    rw [←(computed.trees B).selected_spec]
    exact List.mem_toFinset.mpr he
  have hp := runtimeSelectedBlock_weight_positive (computed := computed) B e he
  have step : RuntimeJoinEdge G T data.decomp computed.prepared.packing.index computed.prepared.partition
      computed.prepared.arcs (fun B =>(computed.trees B).block) (block.graph.w e)
      (.inl (computed.prepared.packing.index.symm (block.embed (block.graph.u e))))
      (.inl (computed.prepared.packing.index.symm (block.embed (block.graph.v e)))) :=
    ⟨B,_,_,e,hm,Or.inl ⟨rfl,rfl⟩,(computed.prepared.packing.index.apply_symm_apply _).symm,
      (computed.prepared.packing.index.apply_symm_apply _).symm,le_rfl⟩
  have hc := (runtimeJoin_scc G T data.decomp computed.prepared.packing.index computed.prepared.partition
    computed.prepared.arcs computed.prepared.arcs_complete (fun B =>(computed.trees B).block)
    hmst (block.graph.w e) hp.le _ _).mp (Relation.ReflTransGen.single step)
  apply (threshold_join_lt_iff_scc G T hmst data.decomp (hp.trans hw) _ _).mpr
  obtain ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩ := hc
  exact ⟨⟨forward,hf.trans_lt hw⟩,⟨backward,hb.trans_lt hw⟩⟩

end SSSP.Local
