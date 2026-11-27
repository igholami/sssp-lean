import SSSP.Local.RuntimeGlobalJoinEdgeSoundness

/-! The actual source scan emits every significant retained MST edge. The
computed tiny/global contraction preserves its original projected endpoints. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
  (representative : RuntimeTinyRepresentativeArray p prelude)
  (packing : PackedVertexData data.pivotVertices)

theorem readRuntimeMiddleJoinSources_complete (B : Fin computed.prepared.partition.size)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected)
    (hw : (prelude.cutoffs.2 B).value≤(computed.trees B).block.graph.w e) :
    ∃source∈(readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h =>h)).val,
      source.edge=e := by
  have hm : e∈(readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h =>h)).val.map
      RuntimeMiddleJoinSource.edge := by
    rw [readRuntimeMiddleJoinSources_edgeIDs]
    exact List.mem_filter.mpr ⟨he,decide_eq_true hw⟩
  exact List.mem_map.mp hm

theorem runtimeGlobalAlignedSelected_mem (cuts : List (Fin (reducedGraph G T).m))
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hc : (prelude.cutoffs.2 B).classID=some i)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected)
    (hw : (prelude.cutoffs.2 B).value≤(computed.trees B).block.graph.w e) :
    (runtimeJoinEndpoint (runtimeGlobalTerminalSpec p prelude representative)
        (Fin.castAdd packing.inverse.size ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))),
      runtimeJoinEndpoint (runtimeGlobalTerminalSpec p prelude representative)
        (Fin.castAdd packing.inverse.size ((computed.trees B).block.embed ((computed.trees B).block.graph.v e))),
      (computed.trees B).block.graph.w e) ∈runtimeGlobalJoinOriginals p prelude packing cuts
        (runtimeGlobalTerminalSpec p prelude representative) := by
  obtain ⟨source,hs,hsource⟩ := readRuntimeMiddleJoinSources_complete p prelude B e he hw
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨B,List.mem_finRange B,?_⟩
  unfold runtimeAlignedBlockOriginals
  rw [hc]
  apply List.mem_map.mpr
  refine ⟨source,hs,?_⟩
  simp only [runtimeJoinEndpoint_state]
  rw [source.source_eq,source.target_eq,source.weight_eq,hsource,
    ←representative.property B ((computed.trees B).block.graph.u e),
    ←representative.property B ((computed.trees B).block.graph.v e),
    runtimeGlobalTerminalSpec_tiny_idempotent,runtimeGlobalTerminalSpec_tiny_idempotent]

theorem runtimeGlobalTheta_mem (cuts : List (Fin (reducedGraph G T).m))
    (z : StateVertex (localRadialParams G T data.decomp)) (w : ℝ)
    (hth : computed.values.threshold z=(w : WithTop ℝ)) :
    (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl z),
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inr (localOwnerPivot G T data.decomp z)),w)∈runtimeGlobalJoinOriginals p prelude packing cuts
          (runtimeGlobalTerminalSpec p prelude representative) := by
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨(runtimeJoinIndex (computed := computed) packing (.inl z),
    runtimeJoinIndex (computed := computed) packing (.inr (localOwnerPivot G T data.decomp z)),w),?_,rfl⟩
  apply List.mem_append_left
  apply (thetaJoinRecord_mem G T data.decomp _ _ _ _ _ _).mpr
  refine ⟨z,List.mem_map.mpr ⟨computed.prepared.packing.index z,List.mem_finRange _,
    computed.prepared.packing.index.symm_apply_apply z⟩,hth,rfl,rfl⟩

theorem runtimeGlobalCorridor_mem (cuts : List (Fin (reducedGraph G T).m))
    (e : Fin (reducedGraph G T).m) (he : e∈cuts) :
    (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inr ⟨data.decomp.owner ((reducedGraph G T).u e),data.decomp.owner_mem_A _⟩),
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inr ⟨data.decomp.owner ((reducedGraph G T).v e),data.decomp.owner_mem_A _⟩),
      (reducedGraph G T).w e) ∈runtimeGlobalJoinOriginals p prelude packing cuts
        (runtimeGlobalTerminalSpec p prelude representative) := by
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨corridorJoinRecord G T data.decomp (runtimeJoinIndex (computed := computed) packing) e,?_,rfl⟩
  exact List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩)
end SSSP.Local
