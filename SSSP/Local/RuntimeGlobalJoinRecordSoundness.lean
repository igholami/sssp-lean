import SSSP.Local.RuntimeGlobalJoinEdgeSoundness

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

theorem runtimeGlobalJoinOriginals_edge_witness (hmst : T.IsMST)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (W : ℝ) (x y : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size))
    (he : strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) W x y) :
    RuntimeGlobalEdgeWitness p prelude representative packing W x y := by
  obtain ⟨w,hr,hw⟩ := he
  dsimp only [runtimeGlobalJoinOriginals] at hr
  rcases List.mem_append.mp hr with hfirst|haligned
  · obtain ⟨record,hrecord,heq⟩ := List.mem_map.mp hfirst
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hx,hy,hweight⟩ := heq
    rcases List.mem_append.mp hrecord with htheta|hcorridor
    · obtain ⟨z,hz,hth,hs,ht⟩ :=
        (thetaJoinRecord_mem G T data.decomp (runtimeJoinIndex (computed := computed) packing)
          computed.values.threshold
          ((List.finRange computed.prepared.packing.arrays.inverse.size).map computed.prepared.packing.index.symm)
          record.1 record.2.1 record.2.2).mp htheta
      rw [computed.values.threshold_eq] at hth
      have h := runtimeTheta_join_witness p prelude representative packing z record.2.2 W hth (hweight.trans_lt hw)
      have hx' : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl z)=x := by
        unfold runtimeJoinProjection
        rw [←hs]
        exact hx
      have hy' : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
          (.inr (localOwnerPivot G T data.decomp z))=y := by
        unfold runtimeJoinProjection
        rw [←ht]
        exact hy
      rw [hx',hy'] at h
      exact h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hcorridor
      have h := runtimeCorridor_join_witness p prelude representative packing e (hcuts e he) W
        (show (reducedGraph G T).w e<W from hweight.trans_lt hw)
      change runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inr ⟨data.decomp.owner ((reducedGraph G T).u e),data.decomp.owner_mem_A _⟩)=x at hx
      change runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inr ⟨data.decomp.owner ((reducedGraph G T).v e),data.decomp.owner_mem_A _⟩)=y at hy
      rw [hx,hy] at h
      exact h
  · obtain ⟨B,hB,hrecord⟩ := List.mem_flatMap.mp haligned
    exact runtimeAlignedBlockOriginals_sound p prelude representative packing hmst B W x y w hrecord hw
end SSSP.Local
