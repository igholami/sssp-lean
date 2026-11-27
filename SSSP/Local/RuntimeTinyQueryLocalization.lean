import SSSP.Local.RuntimeTinyMiddleBottleneck
import SSSP.Local.RuntimeLocalQueryLocalization
import SSSP.Local.RuntimeTinyPaperThreshold
import SSSP.Local.RuntimeMiddleHeightLowerBound
import SSSP.Local.RuntimeUnalignedSeparation
import SSSP.Local.RuntimeTinyHeightBounds

/-! Queries below a block cutoff stay in its actually computed tiny component. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
-- Exclude only optional premise-frequency indexing of these dependent wrappers.
-- Proofs remain kernel checked and accessible by name.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RuntimeTinyJoinForest"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RuntimeLocalGlobalExpansion"
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
  {hlarge : 2*(L G.n)^4<G.n} {inner : RuntimeLocalInnerData p prelude hlarge}
  {packing : PackedVertexData data.pivotVertices} {global : RuntimeGlobalJoinForest p packing}
namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)

theorem bottleneck_tiny (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (he : inner.representative.val s=inner.representative.val t) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t=
      forestBottleneckValue inner.tiny.result.forest inner.tiny.result.height inner.tiny.result.terminalLeaf s t := by
  have hG : inner.global.val s=inner.global.val t := by
    rw [inner.global.property s,inner.global.property t]
    exact runtimeGlobalTerminalSpec_tiny p prelude inner.representative he
  exact (out.bottleneck_inner s t hG).trans (inner.joined.bottleneck_tiny s t he)

theorem weak_query_same_tiny (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
    (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
    (originals : global.events.map ClassifiedJoinRecord.original=
      runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
    (s t : Fin computed.prepared.packing.arrays.inverse.size) (H : ℝ)
    (hns : 2≤(computed.trees (computed.prepared.partition.stateBlock s)).block.graph.n)
    (hcut : H<(prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).value)
    (hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
      out.expansion.result.terminalLeaf s t≤(H : WithTop ℝ)) :
    inner.representative.val s=inner.representative.val t := by
  let B := computed.prepared.partition.stateBlock s
  have hG : inner.global.val s=inner.global.val t := by
    cases hc : (prelude.cutoffs.2 B).classID with
    | none =>
      apply out.weak_query_same_unaligned_global hmst cuts hcuts originals s t H hc ?_ hq
      intro record name key hname
      have hs := runtimeUnaligned_scale_lt_halfName p prelude hmst hlarge B hns hc record name key hname
      have hh := (prelude.cutoffs.2 B).le_scale
      exact hcut.trans_le hh |>.trans hs
    | some i => exact out.weak_query_same_aligned_global hmst cuts hcuts originals s t H i hc hcut hq
  by_contra hne
  have hm : forestBottleneckValue inner.middle.result.forest inner.middle.result.height
      inner.middle.result.terminalLeaf s t≤(H : WithTop ℝ) :=
    (inner.joined.bottleneck_middle s t hne).symm.le.trans ((out.bottleneck_inner s t hG).symm.le.trans hq)
  have hleaf : inner.middle.result.terminalLeaf s≠inner.middle.result.terminalLeaf t :=
    fun he =>hne ((inner.middle.terminal_eq_iff s t).mp he)
  obtain ⟨parent,hp,hh⟩ := leaf_parent_height_le_query_ne inner.middle.result.forest inner.middle.result.height
    inner.middle.result.terminalLeaf inner.middle.terminal_leaf inner.middle.height_parent s t hleaf H hm
  have hlo := inner.middle.parent_height_ge_scale inner.presence lower s parent hp
  have hc := (prelude.cutoffs.2 B).le_scale
  exact not_lt_of_ge (hc.trans (hlo.trans hh)) hcut
end RuntimeLocalGlobalExpansion

namespace RuntimeTinyJoinForest
variable (tiny : RuntimeTinyJoinForest p prelude) (rep : RuntimeTinyRepresentativeArray p prelude)

theorem positive_same_query_cutoff (a b : Fin computed.prepared.packing.arrays.inverse.size)
    (he : rep.val a=rep.val b) (H : ℝ) (hH : 0<H)
    (hq : forestBottleneckValue tiny.result.forest tiny.result.height tiny.result.terminalLeaf a b=(H : WithTop ℝ)) :
    2≤(computed.trees (computed.prepared.partition.stateBlock a)).block.graph.n ∧
      H<(prelude.cutoffs.2 (computed.prepared.partition.stateBlock a)).value := by
  let B := computed.prepared.partition.stateBlock a
  have hb : computed.prepared.partition.stateBlock b=B := by
    have ha := runtimeTinyRepresentative_block p prelude rep a
    have hb := runtimeTinyRepresentative_block p prelude rep b
    rw [he] at ha
    exact hb.symm.trans ha
  have hab : a≠b := by
    intro hab
    subst b
    have hz : forestBottleneckValue tiny.result.forest tiny.result.height tiny.result.terminalLeaf a a=(0 : WithTop ℝ) := by
      simp only [forestBottleneckValue,tiny.result.forest.lca_self,tiny.terminal_height_zero]
      rfl
    have hh : H=0 := WithTop.coe_inj.mp (hq.symm.trans hz)
    linarith
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff a).mp rfl
  obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff b).mp hb
  have hij : i≠j := fun hij =>hab (hi.symm.trans ((congrArg (computed.trees B).block.embed hij).trans hj))
  have hn : 2≤(computed.trees B).block.graph.n := by
    by_contra hn
    exact hij (Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;omega))
  refine ⟨hn,?_⟩
  have hh := tiny.sameRepresentative_bottleneck_lt rep (prelude.cutoffs.2 B).value
    (runtimeCutoff_positive B hn) a b le_rfl he
  rw [hq] at hh
  exact WithTop.coe_lt_coe.mp hh
end RuntimeTinyJoinForest
end SSSP.Local
