import SSSP.Local.RuntimeGlobalJoinOriginals
import SSSP.Local.RuntimeActiveJoinFibers
import SSSP.Local.RuntimeSelectedJoinStrict

/-! Actual global records have genuine active join-path witnesses before
contraction. Tiny representatives change only the projected endpoint. -/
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

noncomputable def RuntimeGlobalEdgeWitness (W : ℝ)
    (x y : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size)) : Prop :=
  ∃a b : JoinVertex G T data.decomp,
    runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) a=x ∧
    runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) b=y ∧
    runtimeJoinActive p prelude W a ∧runtimeJoinActive p prelude W b ∧
    Relation.ReflTransGen (JoinEdge G T data.decomp (fun w =>w<W)) a b

theorem runtimeAlignedSource_join_witness (hmst : T.IsMST)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hc : (prelude.cutoffs.2 B).classID=some i)
    (source : RuntimeMiddleJoinSource p prelude B) (W : ℝ) (hw : source.weight<W) :
    RuntimeGlobalEdgeWitness p prelude representative packing W
      (runtimeJoinEndpoint (runtimeGlobalTerminalSpec p prelude representative) (Fin.castAdd packing.inverse.size source.source))
      (runtimeJoinEndpoint (runtimeGlobalTerminalSpec p prelude representative) (Fin.castAdd packing.inverse.size source.target)) := by
  let block := (computed.trees B).block
  let u := block.embed (block.graph.u source.edge)
  let v := block.embed (block.graph.v source.edge)
  have hu : computed.prepared.partition.stateBlock u=B := block.range_iff u |>.mpr ⟨_,rfl⟩
  have hv : computed.prepared.partition.stateBlock v=B := block.range_iff v |>.mpr ⟨_,rfl⟩
  refine ⟨.inl (computed.prepared.packing.index.symm u),.inl (computed.prepared.packing.index.symm v),?_,?_,?_,?_,?_⟩
  · simp only [runtimeJoinProjection_state,Equiv.apply_symm_apply,runtimeJoinEndpoint_state]
    rw [source.source_eq,←representative.property B (block.graph.u source.edge),
      runtimeGlobalTerminalSpec_tiny_idempotent]
  · simp only [runtimeJoinProjection_state,Equiv.apply_symm_apply,runtimeJoinEndpoint_state]
    rw [source.target_eq,←representative.property B (block.graph.v source.edge),
      runtimeGlobalTerminalSpec_tiny_idempotent]
  · change runtimeActiveState p prelude W (computed.prepared.packing.index (computed.prepared.packing.index.symm u))
    rw [Equiv.apply_symm_apply]
    right
    rw [hu]
    exact ⟨i,hc,source.above.trans_lt hw⟩
  · change runtimeActiveState p prelude W (computed.prepared.packing.index (computed.prepared.packing.index.symm v))
    rw [Equiv.apply_symm_apply]
    right
    rw [hv]
    exact ⟨i,hc,source.above.trans_lt hw⟩
  · exact runtimeSelectedJoin_strict hmst B source.edge source.selected W (by rw [←source.weight_eq];exact hw)

theorem runtimeTheta_join_witness (z : StateVertex (localRadialParams G T data.decomp))
    (w W : ℝ) (hth : theta (localRadialParams G T data.decomp) z=(w : WithTop ℝ)) (hw : w<W) :
    RuntimeGlobalEdgeWitness p prelude representative packing W
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl z))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inr (localOwnerPivot G T data.decomp z))) := by
  refine ⟨.inl z,.inr (localOwnerPivot G T data.decomp z),rfl,rfl,?_,True.intro,?_⟩
  · left
    exact ⟨computed.prepared.packing.index z,w,rfl,by simpa only [Equiv.symm_apply_apply] using hth,hw⟩
  · exact Relation.ReflTransGen.single ⟨rfl,w,hth,hw⟩

theorem runtimeCorridor_join_witness (e : Fin (reducedGraph G T).m) (he : e∈data.decomp.cutEdges)
    (W : ℝ) (hw : (reducedGraph G T).w e<W) :
    RuntimeGlobalEdgeWitness p prelude representative packing W
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inr ⟨data.decomp.owner ((reducedGraph G T).u e),data.decomp.owner_mem_A _⟩))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
        (.inr ⟨data.decomp.owner ((reducedGraph G T).v e),data.decomp.owner_mem_A _⟩)) := by
  refine ⟨_,_,rfl,rfl,True.intro,True.intro,Relation.ReflTransGen.single ?_⟩
  exact ⟨e,he,hw,Or.inl ⟨rfl,rfl⟩⟩

theorem runtimeAlignedBlockOriginals_sound (hmst : T.IsMST)
    (B : Fin computed.prepared.partition.size) (W : ℝ)
    (x y : Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size)) (w : ℝ)
    (he : (x,y,w)∈runtimeAlignedBlockOriginals p prelude
      (fun v =>runtimeJoinEndpoint (runtimeGlobalTerminalSpec p prelude representative)
        (Fin.castAdd packing.inverse.size v)) B) (hw : w<W) :
    RuntimeGlobalEdgeWitness p prelude representative packing W x y := by
  unfold runtimeAlignedBlockOriginals at he
  split at he
  · cases he
  · rename_i i hc
    obtain ⟨source,hs,heq⟩ := List.mem_map.mp he
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hx,hy,hweight⟩ := heq
    rw [←hx,←hy]
    exact runtimeAlignedSource_join_witness p prelude representative packing hmst B i hc source W
      (hweight.trans_lt hw)

end SSSP.Local
