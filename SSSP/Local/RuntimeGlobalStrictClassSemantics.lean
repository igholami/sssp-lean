import SSSP.Local.RuntimeGlobalWeakClassSemantics
import SSSP.Local.ClassedJoinForestQueryClass

/-! Strict global-class boundaries and both pair-boundary conclusions for an
actual cross-fiber query in the completed local forest. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "runtimeGlobal_strict_query_iff_scc"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n} {inner : RuntimeLocalInnerData p prelude hlarge}
    {packing : PackedVertexData data.pivotVertices} {global : RuntimeGlobalJoinForest p packing}

 theorem runtimeGlobal_strict_query_iff_scc (hmst : T.IsMST)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (i : Fin p.grid.grid.len) (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (hne : inner.global.val s≠inner.global.val t) :
    (global.forest.index.query (Fin.castAdd packing.inverse.size (inner.global.val s))
      (Fin.castAdd packing.inverse.size (inner.global.val t))).val<(p.grid.grid.base i : WithTop ℝ) ↔
    DirThresholdSCC G T data.decomp (fun w =>w<p.grid.grid.base i)
      (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) := by
  have hn : runtimeGlobalTerminalSpec p prelude inner.representative
      (computed.prepared.packing.index (computed.prepared.packing.index.symm s))≠
      runtimeGlobalTerminalSpec p prelude inner.representative
      (computed.prepared.packing.index (computed.prepared.packing.index.symm t)) := by
    simpa only [Equiv.apply_symm_apply,←inner.global.property s,←inner.global.property t] using hne
  have hp := (runtimeGlobalJoinOriginals_path_iff p prelude inner.tiny.source inner.representative packing hmst hlarge
    _ (p.grid.grid.base_pos i) cuts hcuts (computed.prepared.packing.index.symm s)
    (computed.prepared.packing.index.symm t) hn).trans
      (threshold_join_lt_iff_scc G T hmst data.decomp (p.grid.grid.base_pos i) _ _)
  let source := global.events.map ClassifiedJoinRecord.original
  let spec := runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative)
  let x := Fin.castAdd packing.inverse.size (inner.global.val s)
  let y := Fin.castAdd packing.inverse.size (inner.global.val t)
  have hsource : Relation.EqvGen (strictThresholdRecordEdge source (p.grid.grid.base i)) x y ↔
      DirThresholdSCC G T data.decomp (fun w =>w<p.grid.grid.base i)
        (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) := by
    dsimp only [source]
    rw [originals]
    have hedge : strictThresholdRecordEdge spec (p.grid.grid.base i)=strictWeightedRecordEdge spec (p.grid.grid.base i) := rfl
    change Relation.EqvGen (strictThresholdRecordEdge spec (p.grid.grid.base i)) x y ↔_
    rw [hedge]
    dsimp only [spec,x,y]
    simpa only [runtimeJoinProjection_state,Equiv.apply_symm_apply,←inner.global.property s,←inner.global.property t] using hp
  exact (global.strict_threshold i x y).trans hsource

namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)

 theorem strict_class_iff_scc (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (i : Fin p.grid.grid.len) (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (ha : runtimeActiveState p prelude (2*p.grid.grid.base i) s) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t<
      (p.grid.grid.base i : WithTop ℝ) ↔
    DirThresholdSCC G T data.decomp (fun w =>w<p.grid.grid.base i)
      (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) := by
  by_cases he : inner.global.val s=inner.global.val t
  · have hinner := inner.active_class_bottleneck_lt hmst lower i s t ha he
    have hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t<
        (p.grid.grid.base i : WithTop ℝ) := (out.bottleneck_inner s t he).trans_lt hinner
    have hscc := inner.active_class_fiber_scc hmst i s t ha he
    exact ⟨fun _ =>hscc,fun _ =>hq⟩
  · have hqiff := Iff.of_eq (congrArg (fun q : WithTop ℝ =>q<(p.grid.grid.base i : WithTop ℝ))
      (out.bottleneck_global s t he))
    exact hqiff.trans (runtimeGlobal_strict_query_iff_scc hmst cuts hcuts originals i s t he)

 theorem positive_cross_query_class (a b : Fin computed.prepared.packing.arrays.inverse.size)
    (H : ℝ) (hH : 0<H) (hne : inner.global.val a≠inner.global.val b)
    (hvalue : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
      out.expansion.result.terminalLeaf a b=(H : WithTop ℝ)) : ∃i : Fin p.grid.grid.len,p.grid.grid.base i=H := by
  let x := Fin.castAdd packing.inverse.size (inner.global.val a)
  let y := Fin.castAdd packing.inverse.size (inner.global.val b)
  have hg : (global.forest.index.query x y).val=(H : WithTop ℝ) :=
    (out.bottleneck_global a b hne).symm.trans hvalue
  exact global.positive_query_class x y H hH hg

 theorem global_pair_boundaries (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (a b : Fin computed.prepared.packing.arrays.inverse.size) (H : ℝ) (hH : 0<H)
    (hne : inner.global.val a≠inner.global.val b)
    (hvalue : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
      out.expansion.result.terminalLeaf a b=(H : WithTop ℝ)) :
    (∀s t,forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
        (H : WithTop ℝ) →
      forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a t≤
        (H : WithTop ℝ) →
      (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t<
        (H : WithTop ℝ) ↔DirThresholdSCC G T data.decomp (fun w =>w<H)
          (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t))) ∧
    (∀s,forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
        (H : WithTop ℝ) →∀t,
      (DirThresholdSCC G T data.decomp (fun w =>w<2*H)
          (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) ↔
        forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t≤
          (H : WithTop ℝ))) := by
  let q := forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
  have hex := out.positive_cross_query_class a b H hH hne hvalue
  let i := Classical.choose hex
  have hi := Classical.choose_spec hex
  change p.grid.grid.base i=H at hi
  have hq : (global.forest.index.query (Fin.castAdd packing.inverse.size (inner.global.val a))
      (Fin.castAdd packing.inverse.size (inner.global.val b))).val≤(p.grid.grid.base i : WithTop ℝ) := by
    have hg := (out.bottleneck_global a b hne).symm.trans hvalue
    have hbase : (H : WithTop ℝ)=(p.grid.grid.base i : WithTop ℝ) := congrArg (fun h : ℝ =>(h : WithTop ℝ)) hi.symm
    exact (hg.trans hbase).le
  have ha := (runtimeGlobal_weak_query_sound hmst cuts (fun e he =>(hcuts e).mp he) originals i a b hne hq).1
  constructor
  · intro s t hs _
    have hs' : forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
        (p.grid.grid.base i : WithTop ℝ) := by
      change q a s≤(p.grid.grid.base i : WithTop ℝ)
      change q a s≤(H : WithTop ℝ) at hs
      exact hs.trans_eq (congrArg (fun h : ℝ =>(h : WithTop ℝ)) hi.symm)
    have hactive := out.active_of_weak_class hmst cuts (fun e he =>(hcuts e).mp he) originals i a s ha hs'
    have hh := out.strict_class_iff_scc hmst lower cuts hcuts originals i s t hactive
    change (q s t<(p.grid.grid.base i : WithTop ℝ) ↔_) at hh
    change (q s t<(H : WithTop ℝ) ↔_)
    simpa only [hi] using hh
  · intro s hs t
    have hs' : forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
        (p.grid.grid.base i : WithTop ℝ) := by
      change q a s≤(p.grid.grid.base i : WithTop ℝ)
      change q a s≤(H : WithTop ℝ) at hs
      exact hs.trans_eq (congrArg (fun h : ℝ =>(h : WithTop ℝ)) hi.symm)
    have hactive := out.active_of_weak_class hmst cuts (fun e he =>(hcuts e).mp he) originals i a s ha hs'
    have hh := (out.weak_class_iff_scc hmst lower cuts hcuts originals i s t hactive).symm
    change (_ ↔q s t≤(p.grid.grid.base i : WithTop ℝ)) at hh
    change (_ ↔q s t≤(H : WithTop ℝ))
    simpa only [hi] using hh

end RuntimeLocalGlobalExpansion
end SSSP.Local
