import SSSP.Local.RuntimeGlobalThresholdEquivalence
import SSSP.Local.RuntimeLocalGlobalConnectivity
import SSSP.Local.RuntimeLocalGlobalLeaves
import SSSP.Local.RuntimeBlockUnboundedSCC

/-! Complete component semantics of the actual final local forest. Arbitrary
finite paths are bounded only in erased proofs; no bound is supplied as data. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
-- Skip only optional suggestion-frequency indexing of this deep signature.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "runtimeGlobal_unions_iff_scc"

namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

private theorem foldr_max_nonnegative (xs : List ℝ) : 0≤xs.foldr max 0 := by
  induction xs with
  | nil =>exact le_rfl
  | cons x rest ih =>exact ih.trans (le_max_right _ _)

private theorem member_le_foldr_max (xs : List ℝ) (x : ℝ) (hx : x∈xs) : x≤xs.foldr max 0 := by
  induction xs with
  | nil =>cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n} {inner : RuntimeLocalInnerData p prelude hlarge}
    {packing : PackedVertexData data.pivotVertices} {global : RuntimeGlobalJoinForest p packing}

 theorem runtimeGlobal_unions_iff_scc (hmst : T.IsMST)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    ufEquiv (global.events.map fun event =>UFOp.union event.original.1 event.original.2.1)
      (Fin.castAdd packing.inverse.size (inner.global.val u)) (Fin.castAdd packing.inverse.size (inner.global.val v)) ↔
    DirThresholdSCC G T data.decomp (fun _ =>True)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  constructor
  · intro path
    by_cases he : inner.global.val u=inner.global.val v
    · have hb : computed.prepared.partition.stateBlock u=computed.prepared.partition.stateBlock v := by
        rw [inner.global.property u,inner.global.property v] at he
        have hu := runtimeGlobalTerminalSpec_block p prelude inner.representative u
        have hv := runtimeGlobalTerminalSpec_block p prelude inner.representative v
        rw [he] at hu
        exact hu.symm.trans hv
      exact runtimeBlock_allSCC_packed hmst u v hb
    · let weights := global.events.map (fun event =>event.original.2.2)
      let W := weights.foldr max 0+1
      have hW : 0<W := by have hh:=foldr_max_nonnegative weights;dsimp only [W];linarith
      have hpath : Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
          (runtimeGlobalTerminalSpec p prelude inner.representative)) W)
          (Fin.castAdd packing.inverse.size (inner.global.val u))
          (Fin.castAdd packing.inverse.size (inner.global.val v)) := by
        apply Relation.EqvGen.mono _ _ _ path
        intro a b hab
        obtain ⟨event,hev,heq⟩ := List.mem_map.mp hab
        have heq' : event.original.1=a ∧event.original.2.1=b := by simpa only [UFOp.union.injEq] using heq
        have hmem : event.original∈runtimeGlobalJoinOriginals p prelude packing cuts
            (runtimeGlobalTerminalSpec p prelude inner.representative) := by
          rw [←originals];exact List.mem_map.mpr ⟨event,hev,rfl⟩
        have hw := member_le_foldr_max weights event.original.2.2 (List.mem_map.mpr ⟨event,hev,rfl⟩)
        refine ⟨event.original.2.2,?_,?_⟩
        · simpa only [←heq'.1,←heq'.2] using hmem
        · dsimp only [W];linarith
      have hne : runtimeGlobalTerminalSpec p prelude inner.representative
          (computed.prepared.packing.index (computed.prepared.packing.index.symm u))≠
          runtimeGlobalTerminalSpec p prelude inner.representative
          (computed.prepared.packing.index (computed.prepared.packing.index.symm v)) := by
        simpa only [Equiv.apply_symm_apply,←inner.global.property u,←inner.global.property v] using he
      have hpath' : Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
          (runtimeGlobalTerminalSpec p prelude inner.representative)) W)
          (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
            (.inl (computed.prepared.packing.index.symm u)))
          (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
            (.inl (computed.prepared.packing.index.symm v))) := by
        simpa only [runtimeJoinProjection_state,Equiv.apply_symm_apply,inner.global.property u,inner.global.property v] using hpath
      have hj := (runtimeGlobalJoinOriginals_path_sound p prelude inner.tiny.source inner.representative packing hmst hlarge W hW
        cuts (fun e he =>(hcuts e).mp he) _ _ hne hpath').2.2
      obtain ⟨⟨forward,_⟩,⟨backward,_⟩⟩ := (threshold_join_lt_iff_scc G T hmst data.decomp hW _ _).mp hj
      exact ⟨⟨forward,True.intro⟩,⟨backward,True.intro⟩⟩
  · rintro ⟨⟨forward,_⟩,⟨backward,_⟩⟩
    let W := max forward.maxArcLen backward.maxArcLen+1
    have hW : 0<W := by
      have hh := forward.maxArcLen_nonneg.trans (le_max_left _ backward.maxArcLen)
      dsimp only [W];linarith
    have hscc : DirThresholdSCC G T data.decomp (fun w =>w<W)
        (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
      refine ⟨⟨forward,?_⟩,⟨backward,?_⟩⟩
      · have hh:=le_max_left forward.maxArcLen backward.maxArcLen;dsimp only [W];linarith
      · have hh:=le_max_right forward.maxArcLen backward.maxArcLen;dsimp only [W];linarith
    have hj := (threshold_join_lt_iff_scc G T hmst data.decomp hW _ _).mpr hscc
    have path := paperJoinPath_project_connected p prelude inner.representative packing cuts hcuts W hj
    have hpath : ufEquiv (global.events.map fun event =>UFOp.union event.original.1 event.original.2.1)
        (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
          (.inl (computed.prepared.packing.index.symm u)))
        (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
          (.inl (computed.prepared.packing.index.symm v))) := by
      apply Relation.EqvGen.mono _ _ _ path
      intro a b hab
      obtain ⟨w,hr,_⟩ := hab
      rw [←originals] at hr
      obtain ⟨event,hev,heq⟩ := List.mem_map.mp hr
      have hs := congrArg Prod.fst heq
      have ht := congrArg (fun r : WeightedMergeRecord (computed.prepared.packing.arrays.inverse.size+packing.inverse.size) =>r.2.1) heq
      exact List.mem_map.mpr ⟨event,hev,by rw [hs,ht]⟩
    simpa only [runtimeJoinProjection_state,Equiv.apply_symm_apply,inner.global.property u,inner.global.property v] using hpath

namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)

 theorem global_scc (hmst : T.IsMST)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    out.expansion.result.forest.sameComponent (out.expansion.result.terminalLeaf u) (out.expansion.result.terminalLeaf v) ↔
      DirThresholdSCC G T data.decomp (fun _ =>True)
        (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) :=
  (out.connected u v).trans (runtimeGlobal_unions_iff_scc hmst cuts hcuts originals u v)

end RuntimeLocalGlobalExpansion
end SSSP.Local
