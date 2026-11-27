import SSSP.Local.RuntimeActiveInnerClassBound
import SSSP.Local.RuntimeLocalGlobalBottleneck
import SSSP.Local.RuntimeLocalGlobalLeaves
import SSSP.Local.RuntimeGlobalThresholdEquivalence

/-! Exact weak global-class boundaries of the completed actual local forest.
Activation makes same-fiber inner queries fall below the global class. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
-- Exclude only optional suggestion indexing of these deeply dependent APIs.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "runtimeGlobal_weak_query_sound"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "runtimeGlobal_weak_query_complete"

namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n} {inner : RuntimeLocalInnerData p prelude hlarge}
    {packing : PackedVertexData data.pivotVertices} {global : RuntimeGlobalJoinForest p packing}

 theorem runtimeGlobal_weak_query_sound (hmst : T.IsMST)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (i : Fin p.grid.grid.len) (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (hne : inner.global.val s≠inner.global.val t)
    (hq : (global.forest.index.query (Fin.castAdd packing.inverse.size (inner.global.val s))
      (Fin.castAdd packing.inverse.size (inner.global.val t))).val≤(p.grid.grid.base i : WithTop ℝ)) :
    runtimeActiveState p prelude (2*p.grid.grid.base i) s ∧
    runtimeActiveState p prelude (2*p.grid.grid.base i) t ∧
    DirThresholdSCC G T data.decomp (fun w =>w<2*p.grid.grid.base i)
      (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) := by
  have hp := (global.forest.threshold i _ _).mp hq
  rw [originals] at hp
  have hpath : Relation.EqvGen (strictWeightedRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude inner.representative)) (2*p.grid.grid.base i))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
        (.inl (computed.prepared.packing.index.symm s)))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
        (.inl (computed.prepared.packing.index.symm t))) := by
    rw [runtimeJoinProjection_state,runtimeJoinProjection_state,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      ←inner.global.property s,←inner.global.property t]
    exact Relation.EqvGen.mono (fun _ _ h =>h) _ _ hp
  have hn : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
        (.inl (computed.prepared.packing.index.symm s))≠
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
        (.inl (computed.prepared.packing.index.symm t)) := by
    rw [runtimeJoinProjection_state,runtimeJoinProjection_state,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      ←inner.global.property s,←inner.global.property t]
    intro he
    exact hne (Fin.ext (congrArg (fun v : Fin
      (computed.prepared.packing.arrays.inverse.size+packing.inverse.size) =>v.val) he))
  have hpos : 0<2*p.grid.grid.base i := by have hp:=p.grid.grid.base_pos i;positivity
  have hf := runtimeGlobalJoinOriginals_path_sound_join p prelude inner.tiny.source inner.representative packing
    hmst hlarge _ hpos cuts hcuts (.inl (computed.prepared.packing.index.symm s))
    (.inl (computed.prepared.packing.index.symm t)) hn hpath
  refine ⟨?_,?_,(threshold_join_lt_iff_scc G T hmst data.decomp hpos _ _).mp hf.2.2⟩
  · simpa only [runtimeJoinActive,Equiv.apply_symm_apply] using hf.1
  · simpa only [runtimeJoinActive,Equiv.apply_symm_apply] using hf.2.1

 theorem runtimeGlobal_weak_query_complete
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (hmst : T.IsMST) (i : Fin p.grid.grid.len) (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (hscc : DirThresholdSCC G T data.decomp (fun w =>w<2*p.grid.grid.base i)
      (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t)) :
    (global.forest.index.query (Fin.castAdd packing.inverse.size (inner.global.val s))
      (Fin.castAdd packing.inverse.size (inner.global.val t))).val≤(p.grid.grid.base i : WithTop ℝ) := by
  have hpos : 0<2*p.grid.grid.base i := by have hp:=p.grid.grid.base_pos i;positivity
  have hj := (threshold_join_lt_iff_scc G T hmst data.decomp hpos _ _).mpr hscc
  have hp := paperJoinPath_project_connected p prelude inner.representative packing cuts hcuts _ hj
  apply (global.forest.threshold i _ _).mpr
  rw [originals]
  have hp' : Relation.EqvGen (strictThresholdRecordEdge (runtimeGlobalJoinOriginals p prelude packing cuts
      (runtimeGlobalTerminalSpec p prelude inner.representative)) (2*p.grid.grid.base i))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
        (.inl (computed.prepared.packing.index.symm s)))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude inner.representative)
        (.inl (computed.prepared.packing.index.symm t))) := Relation.EqvGen.mono (fun _ _ h =>h) _ _ hp
  simpa only [runtimeJoinProjection_state,Equiv.apply_symm_apply,inner.global.property s,inner.global.property t] using hp'

namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)

 theorem weak_class_iff_scc (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (i : Fin p.grid.grid.len) (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (ha : runtimeActiveState p prelude (2*p.grid.grid.base i) s) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t≤
      (p.grid.grid.base i : WithTop ℝ) ↔
    DirThresholdSCC G T data.decomp (fun w =>w<2*p.grid.grid.base i)
      (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) := by
  by_cases he : inner.global.val s=inner.global.val t
  · have hinner := inner.active_class_bottleneck_lt hmst lower i s t ha he
    have hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t≤
        (p.grid.grid.base i : WithTop ℝ) := by rw [out.bottleneck_inner s t he];exact hinner.le
    have he' : runtimeGlobalTerminalSpec p prelude inner.representative s=
        runtimeGlobalTerminalSpec p prelude inner.representative t := by
      rw [←inner.global.property s,←inner.global.property t];exact he
    have hscc := (runtimeActiveState_fiber p prelude inner.tiny.source inner.representative hmst hlarge _
      (by have hp:=p.grid.grid.base_pos i;positivity) ha he').2
    exact ⟨fun _ =>hscc,fun _ =>hq⟩
  · rw [out.bottleneck_global s t he]
    exact ⟨fun hq =>(runtimeGlobal_weak_query_sound hmst cuts (fun e he =>(hcuts e).mp he) originals i s t he hq).2.2,
      runtimeGlobal_weak_query_complete cuts hcuts originals hmst i s t⟩

 theorem active_of_weak_class (hmst : T.IsMST)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (i : Fin p.grid.grid.len) (a s : Fin computed.prepared.packing.arrays.inverse.size)
    (ha : runtimeActiveState p prelude (2*p.grid.grid.base i) a)
    (hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
      (p.grid.grid.base i : WithTop ℝ)) : runtimeActiveState p prelude (2*p.grid.grid.base i) s := by
  by_cases he : inner.global.val a=inner.global.val s
  · have he' : runtimeGlobalTerminalSpec p prelude inner.representative a=
        runtimeGlobalTerminalSpec p prelude inner.representative s := by
      rw [←inner.global.property a,←inner.global.property s];exact he
    exact (runtimeActiveState_fiber p prelude inner.tiny.source inner.representative hmst hlarge _
      (by have hp:=p.grid.grid.base_pos i;positivity) ha he').1
  · rw [out.bottleneck_global a s he] at hq
    exact (runtimeGlobal_weak_query_sound hmst cuts hcuts originals i a s he hq).2.1

end RuntimeLocalGlobalExpansion
end SSSP.Local
