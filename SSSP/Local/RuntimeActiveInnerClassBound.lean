import SSSP.Local.RuntimeTinyMiddleHeightBounds
import SSSP.Local.RuntimeLocalInnerPipeline
import SSSP.Local.RuntimeAlignedActivationBound
import SSSP.Local.RuntimeBlockAttachmentSemantics
import SSSP.Local.LeafBottleneckHeightBound
import SSSP.Local.RuntimeTinyPaperThreshold

/-! A fiber active before twice a global grid class has all its actual inner
queries strictly below that class. Doubling separation turns cutoff activation
into the required bound, including an aligned cutoff equal to the class. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
-- These dependent wrappers remain available by name; avoid exponential
-- optional symbol-frequency indexing during module export.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RuntimeLocalInnerData"

namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n}

 theorem runtimeActiveState_mono (W U : ℝ) (hWU : W≤U)
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (ha : runtimeActiveState p prelude W s) : runtimeActiveState p prelude U s := by
  rcases ha with ⟨v,th,hv,hth,hactive⟩|⟨i,hi,hactive⟩
  · exact Or.inl ⟨v,th,hv,hth,hactive.trans_le hWU⟩
  · exact Or.inr ⟨i,hi,hactive.trans_le hWU⟩

 theorem doublingGrid_base_le_of_lt_double (grid : DoublingGrid) (i j : Fin grid.len)
    (h : grid.base j<2*grid.base i) : grid.base j≤grid.base i := by
  by_cases hji : j.val ≤ i.val
  · by_cases he : j=i
    · rw [he]
    · have hh := grid.base_strictMono (show j.val < i.val by
        have hn : j.val≠i.val := fun hv =>he (Fin.ext hv)
        omega)
      have hp := grid.base_pos j
      linarith
  · have hh := grid.base_strictMono (show i.val < j.val from Nat.lt_of_not_ge hji)
    exact False.elim (not_lt_of_ge hh h)

namespace RuntimeLocalInnerData
variable (inner : RuntimeLocalInnerData p prelude hlarge)

 theorem active_class_bottleneck_lt (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
    (i : Fin p.grid.grid.len) (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (ha : runtimeActiveState p prelude (2*p.grid.grid.base i) s)
    (he : inner.global.val s=inner.global.val t) :
    forestBottleneckValue inner.joined.expansion.result.forest inner.joined.expansion.result.height
      inner.joined.expansion.result.terminalLeaf s t<(p.grid.grid.base i : WithTop ℝ) := by
  let r := inner.joined.expansion.result.forest.rootOf (inner.joined.expansion.result.terminalLeaf s)
  have hs : inner.joined.expansion.result.forest.IsAncestor r (inner.joined.expansion.result.terminalLeaf s) :=
    inner.joined.expansion.result.forest.isAncestor_rootOf _
  have ht : inner.joined.expansion.result.forest.IsAncestor r (inner.joined.expansion.result.terminalLeaf t) := by
    have hroot := (inner.root_iff s t).mpr he
    change inner.joined.expansion.result.forest.IsAncestor
      (inner.joined.expansion.result.forest.rootOf (inner.joined.expansion.result.terminalLeaf s)) _
    rw [hroot]
    exact inner.joined.expansion.result.forest.isAncestor_rootOf _
  have hbound := bottleneck_le_of_common_ancestor inner.joined.expansion.result.forest
    inner.joined.expansion.result.height inner.joined.expansion.result.terminalLeaf
    (fun u parent hp =>(inner.joined.height_parent_strict inner.presence lower u parent hp).le) r s t hs ht
  have hr : inner.joined.expansion.result.height r<p.grid.grid.base i := by
    let B := computed.prepared.partition.stateBlock s
    cases hc : (prelude.cutoffs.2 B).classID with
    | some j =>
      have hcut : (prelude.cutoffs.2 B).value<2*p.grid.grid.base i := by
        by_contra hh
        exact runtimeAligned_notActive p prelude hmst hlarge B j hc s rfl
          (runtimeActiveState_mono _ _ (le_of_not_gt hh) s ha)
      have hlevel : (prelude.cutoffs.2 B).value≤p.grid.grid.base i := by
        rw [((prelude.cutoffs.2 B).aligned j hc).1] at hcut ⊢
        exact doublingGrid_base_le_of_lt_double p.grid.grid i j hcut
      exact (inner.joined.height_lt_aligned_cutoff inner.presence r s hs j hc).trans_le hlevel
    | none =>
      rcases ha with ⟨v,th,hv,hth,hactive⟩|⟨j,hj,_⟩
      · obtain ⟨record,name,key,hname⟩ := runtimeBlockName_present_of_theta p B v hv th hth
        have hk := runtimeBlockName_le_theta p hmst hlarge B record name key hname v hv th hth
        have hhalf : key/2<p.grid.grid.base i := by linarith
        exact (inner.joined.height_lt_unaligned_halfName inner.presence hmst r s hs hc record name key hname).trans hhalf
      · change (prelude.cutoffs.2 B).classID=some j at hj
        rw [hc] at hj
        cases hj
  exact hbound.trans_lt (WithTop.coe_lt_coe.mpr hr)

 theorem active_class_fiber_scc (hmst : T.IsMST)
    (i : Fin p.grid.grid.len) (s t : Fin computed.prepared.packing.arrays.inverse.size)
    (ha : runtimeActiveState p prelude (2*p.grid.grid.base i) s)
    (he : inner.global.val s=inner.global.val t) :
    DirThresholdSCC G T data.decomp (fun w =>w<p.grid.grid.base i)
      (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) := by
  let B := computed.prepared.partition.stateBlock s
  have hG : runtimeGlobalTerminalSpec p prelude inner.representative s=
      runtimeGlobalTerminalSpec p prelude inner.representative t := by
    rw [←inner.global.property s,←inner.global.property t];exact he
  have htB : computed.prepared.partition.stateBlock t=B := by
    have hs' := runtimeGlobalTerminalSpec_block p prelude inner.representative s
    have ht' := runtimeGlobalTerminalSpec_block p prelude inner.representative t
    rw [hG] at hs'
    exact ht'.symm.trans hs'
  cases hc : (prelude.cutoffs.2 B).classID with
  | some j =>
    have hcut : (prelude.cutoffs.2 B).value<2*p.grid.grid.base i := by
      by_contra hh
      exact runtimeAligned_notActive p prelude hmst hlarge B j hc s rfl
        (runtimeActiveState_mono _ _ (le_of_not_gt hh) s ha)
    have hlevel : (prelude.cutoffs.2 B).value≤p.grid.grid.base i := by
      rw [((prelude.cutoffs.2 B).aligned j hc).1] at hcut ⊢
      exact doublingGrid_base_le_of_lt_double p.grid.grid i j hcut
    have hns : 2≤(computed.trees B).block.graph.n := by
      have hh := (prelude.cutoffs.2 B).active
      rw [hc] at hh
      have hb : (decide (2≤(computed.trees B).block.graph.n) && prelude.cutoffs.1.val B)=true := by
        simpa only [Option.isSome_some] using hh.symm
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
    have hrep : inner.representative.val s=inner.representative.val t := by
      rw [runtimeGlobalTerminalSpec_aligned p prelude inner.representative B j hc s rfl,
        runtimeGlobalTerminalSpec_aligned p prelude inner.representative B j hc t htB] at hG
      exact hG
    have hp := runtimeCutoff_positive (prelude := prelude) B hns
    have hq := inner.tiny.sameRepresentative_bottleneck_lt inner.representative _ hp s t le_rfl hrep
    have hpath := (inner.tiny.strict_threshold inner.representative s t _ hp).mp hq
    have hscc := (inner.tiny.source.strict_paths_iff_paper hmst hlarge B hns _ hp le_rfl s t rfl).mp hpath
    obtain ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩ := hscc
    exact ⟨⟨forward,hf.trans_le hlevel⟩,⟨backward,hb.trans_le hlevel⟩⟩
  | none =>
    rcases ha with ⟨v,th,hv,hth,hactive⟩|⟨j,hj,_⟩
    · obtain ⟨record,name,key,hname⟩ := runtimeBlockName_present_of_theta p B v hv th hth
      have hk := runtimeBlockName_le_theta p hmst hlarge B record name key hname v hv th hth
      have hhalf : key/2<p.grid.grid.base i := by linarith
      obtain ⟨a,ha⟩ := ((computed.trees B).block.range_iff s).mp rfl
      obtain ⟨b,hb⟩ := ((computed.trees B).block.range_iff t).mp htB
      by_cases hns : 2≤(computed.trees B).block.graph.n
      · have hscc := runtimeUnaligned_blockSCC hmst hlarge B hns hc record name key hname a b
        rw [ha,hb] at hscc
        obtain ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩ := hscc
        exact ⟨⟨forward,hf.trans_lt hhalf⟩,⟨backward,hb.trans_lt hhalf⟩⟩
      · have hab : a=b := Fin.ext (by have hh:=a.isLt;have hh':=b.isLt;omega)
        have hst : s=t := ha.symm.trans ((congrArg (computed.trees B).block.embed hab).trans hb)
        rw [hst]
        exact dirThresholdSCC_refl G T data.decomp (p.grid.grid.base_pos i) _
    · change (prelude.cutoffs.2 B).classID=some j at hj
      rw [hc] at hj
      cases hj

end RuntimeLocalInnerData
end SSSP.Local
