import SSSP.Local.RuntimeGlobalJoinRecordCompleteness

/-! Projection of every actual selected block edge: internal tiny edges and
unaligned blocks become loops; all other selected edges are retained events. -/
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

theorem runtimeSelectedBelow_global_eq (B : Fin computed.prepared.partition.size)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected)
    (hw : (computed.trees B).block.graph.w e<(prelude.cutoffs.2 B).value) :
    runtimeGlobalTerminalSpec p prelude representative ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))=
      runtimeGlobalTerminalSpec p prelude representative ((computed.trees B).block.embed ((computed.trees B).block.graph.v e)) := by
  apply runtimeGlobalTerminalSpec_tiny p prelude representative
  rw [representative.property,representative.property]
  apply congrArg (computed.trees B).block.embed
  apply ((prelude.components B).same_iff _ _).mpr
  exact reachableIn_of_edge (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,hw⟩) (Or.inl ⟨rfl,rfl⟩)

theorem runtimeSelected_project_connected (cuts : List (Fin (reducedGraph G T).m))
    (B : Fin computed.prepared.partition.size) (e : Fin (computed.trees B).block.graph.m)
    (he : e∈(computed.trees B).selected) (W : ℝ) (hw : (computed.trees B).block.graph.w e<W) :
    Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude representative)) W)
      (runtimeJoinEndpoint (runtimeGlobalTerminalSpec p prelude representative)
        (Fin.castAdd packing.inverse.size ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))))
      (runtimeJoinEndpoint (runtimeGlobalTerminalSpec p prelude representative)
        (Fin.castAdd packing.inverse.size ((computed.trees B).block.embed ((computed.trees B).block.graph.v e)))) := by
  cases hc : (prelude.cutoffs.2 B).classID with
  | none =>
    have hu := runtimeGlobalTerminalSpec_unaligned p prelude representative B hc
      ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))
      (((computed.trees B).block.range_iff _).mpr ⟨_,rfl⟩)
    have hv := runtimeGlobalTerminalSpec_unaligned p prelude representative B hc
      ((computed.trees B).block.embed ((computed.trees B).block.graph.v e))
      (((computed.trees B).block.range_iff _).mpr ⟨_,rfl⟩)
    simp only [runtimeJoinEndpoint_state,hu,hv]
    exact Relation.EqvGen.refl _
  | some i =>
    by_cases hbelow : (computed.trees B).block.graph.w e<(prelude.cutoffs.2 B).value
    · simp only [runtimeJoinEndpoint_state,runtimeSelectedBelow_global_eq p prelude representative B e he hbelow]
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ ⟨(computed.trees B).block.graph.w e,
        runtimeGlobalAlignedSelected_mem p prelude representative packing cuts B i hc e he (le_of_not_gt hbelow),hw⟩
end SSSP.Local
