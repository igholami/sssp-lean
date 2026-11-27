import SSSP.Local.RuntimeTinyQueryLocalization

/-! Exact strict and closed paper boundaries for positive actual tiny queries. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
-- These dependent wrappers remain kernel checked; skip optional premise indexing.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RuntimeLocalGlobalExpansion"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RuntimeTinyJoinForest"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
  {hlarge : 2*(L G.n)^4<G.n} {inner : RuntimeLocalInnerData p prelude hlarge}
  {packing : PackedVertexData data.pivotVertices} {global : RuntimeGlobalJoinForest p packing}

namespace RuntimeTinyJoinForest
variable (tiny : RuntimeTinyJoinForest p prelude) (rep : RuntimeTinyRepresentativeArray p prelude)
theorem weak_query_sameRepresentative (s t : Fin computed.prepared.packing.arrays.inverse.size) (H : ℝ)
    (hq : forestBottleneckValue tiny.result.forest tiny.result.height tiny.result.terminalLeaf s t≤(H : WithTop ℝ)) :
    rep.val s=rep.val t := by
  apply (tiny.root_iff rep s t).mp
  by_contra hn
  have hh := (tiny.result.forest.lca_eq_none_iff _ _).mpr hn
  simp only [forestBottleneckValue,hh] at hq
  exact not_le_of_gt (WithTop.coe_lt_top H) hq
end RuntimeTinyJoinForest

namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)
  (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
  (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
  (originals : global.events.map ClassifiedJoinRecord.original=
    runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))

include hmst lower cuts hcuts originals

theorem below_cutoff_weak_iff_scc (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (H : ℝ) (hH : 0≤H)
    (hns : 2≤(computed.trees (computed.prepared.partition.stateBlock s)).block.graph.n)
    (hcut : H<(prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).value) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t≤
      (H : WithTop ℝ) ↔ DirThresholdSCC G T data.decomp (fun w =>w≤H)
      (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) := by
  have hcore := (inner.tiny.threshold inner.representative s t H hH).trans
    (inner.tiny.source.weak_paths_iff_paper hmst hlarge _ hns H hH hcut s t rfl)
  constructor
  · intro hq
    have he := out.weak_query_same_tiny hmst lower cuts hcuts originals s t H hns hcut hq
    exact hcore.mp ((out.bottleneck_tiny s t he).symm.le.trans hq)
  · intro hscc
    have hq := hcore.mpr hscc
    have he := inner.tiny.weak_query_sameRepresentative inner.representative s t H hq
    exact (out.bottleneck_tiny s t he).le.trans hq

theorem below_cutoff_strict_iff_scc (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (H : ℝ) (hH : 0<H)
    (hns : 2≤(computed.trees (computed.prepared.partition.stateBlock s)).block.graph.n)
    (hcut : H<(prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).value) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t<
      (H : WithTop ℝ) ↔ DirThresholdSCC G T data.decomp (fun w =>w<H)
      (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) := by
  have hcore := (inner.tiny.strict_threshold inner.representative s t H hH).trans
    (inner.tiny.source.strict_paths_iff_paper hmst hlarge _ hns H hH hcut.le s t rfl)
  constructor
  · intro hq
    have he := out.weak_query_same_tiny hmst lower cuts hcuts originals s t H hns hcut hq.le
    exact hcore.mp ((out.bottleneck_tiny s t he).symm.trans_lt hq)
  · intro hscc
    have hq := hcore.mpr hscc
    have he := inner.tiny.weak_query_sameRepresentative inner.representative s t H hq.le
    exact (out.bottleneck_tiny s t he).trans_lt hq

theorem tiny_pair_boundaries (a b : Fin computed.prepared.packing.arrays.inverse.size)
    (H : ℝ) (hH : 0<H) (he : inner.representative.val a=inner.representative.val b)
    (hvalue : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
      out.expansion.result.terminalLeaf a b=(H : WithTop ℝ)) :
    (∀s t,forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
      (H : WithTop ℝ) →
      (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t<
        (H : WithTop ℝ) ↔DirThresholdSCC G T data.decomp (fun w =>w<H)
          (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t))) ∧
    (∀s,forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
      (H : WithTop ℝ) →∀t,
      (DirThresholdSCC G T data.decomp (fun w =>w≤H)
        (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) ↔
      forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t≤
        (H : WithTop ℝ))) := by
  have hqt := (out.bottleneck_tiny a b he).symm.trans hvalue
  have hboth := inner.tiny.positive_same_query_cutoff inner.representative a b he H hH hqt
  have hns := hboth.1
  have hcut := hboth.2
  have hsizes (s : Fin computed.prepared.packing.arrays.inverse.size)
      (hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
        (H : WithTop ℝ)) : computed.prepared.partition.stateBlock s=computed.prepared.partition.stateBlock a := by
    have hr := out.weak_query_same_tiny hmst lower cuts hcuts originals a s H hns hcut hq
    exact (runtimeTinyRepresentative_block p prelude inner.representative s).symm.trans
      ((congrArg computed.prepared.partition.stateBlock hr.symm).trans
        (runtimeTinyRepresentative_block p prelude inner.representative a))
  constructor
  · intro s t hs
    have hb := hsizes s hs
    exact out.below_cutoff_strict_iff_scc hmst lower cuts hcuts originals s t H hH
      (by rwa [hb]) (by rwa [hb])
  · intro s hs t
    have hb := hsizes s hs
    exact (out.below_cutoff_weak_iff_scc hmst lower cuts hcuts originals s t H hH.le
      (by rwa [hb]) (by rwa [hb])).symm
end RuntimeLocalGlobalExpansion
end SSSP.Local
