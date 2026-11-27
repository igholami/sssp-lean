import SSSP.Local.RuntimeTinyPaperPaths

/-! Exact paper SCC boundaries for the executed tiny forest, below the stored cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
namespace RuntimeTinyJoinEvents
variable (out : RuntimeTinyJoinEvents p prelude)

theorem weak_paths_paper (hmst : T.IsMST) (W : ℝ) (hW : 0 ≤ W)
    {u v : Fin computed.prepared.packing.arrays.inverse.size}
    (path : Relation.ReflTransGen (symmetricThresholdRecordEdge out.records W) u v) :
    DirThresholdSCC G T data.decomp (fun w => w ≤ W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  have edge (a b : Fin computed.prepared.packing.arrays.inverse.size)
      (he : thresholdRecordEdge out.records W a b) :
      DirThresholdSCC G T data.decomp (fun w => w ≤ W)
        (computed.prepared.packing.index.symm a) (computed.prepared.packing.index.symm b) :=
    (runtimeJoin_scc G T data.decomp computed.prepared.packing.index computed.prepared.partition
      computed.prepared.arcs computed.prepared.arcs_complete (fun B => (computed.trees B).block)
      hmst W hW _ _).mp (.single (out.weak_record_runtime W he))
  induction path with
  | refl => exact dirThresholdSCC_refl G T data.decomp hW _
  | tail _ he ih =>
    obtain ⟨w,hr,hw⟩ := he
    apply dirThresholdSCC_trans G T data.decomp ih
    rcases hr with hr | hr
    · exact edge _ _ ⟨w,hr,hw⟩
    · exact dirThresholdSCC_symm G T data.decomp (edge _ _ ⟨w,hr,hw⟩)

theorem weak_paths_iff_paper (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    (B : Fin computed.prepared.partition.size) (hns : 2 ≤ (computed.trees B).block.graph.n)
    (W : ℝ) (hW : 0 ≤ W) (hcut : W < (prelude.cutoffs.2 B).value)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hu : computed.prepared.partition.stateBlock u = B) :
    Relation.ReflTransGen (symmetricThresholdRecordEdge out.records W) u v ↔
    DirThresholdSCC G T data.decomp (fun w => w ≤ W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  constructor
  · exact out.weak_paths_paper hmst W hW
  · intro hscc
    have hp := (runtimeJoin_scc G T data.decomp computed.prepared.packing.index computed.prepared.partition
      computed.prepared.arcs computed.prepared.arcs_complete (fun C => (computed.trees C).block)
      hmst W hW _ _).mpr hscc
    obtain ⟨t,ht,_,hpath⟩ := out.below_cutoff_runtime_lift hmst hlarge B hns W hcut
      (computed.prepared.packing.index.symm u) (by simpa using hu) hp
    have ht' := Sum.inl.inj ht
    subst t
    simpa only [Equiv.apply_symm_apply] using hpath

theorem strict_paths_iff_paper (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    (B : Fin computed.prepared.partition.size) (hns : 2 ≤ (computed.trees B).block.graph.n)
    (W : ℝ) (hW : 0 < W) (hcut : W ≤ (prelude.cutoffs.2 B).value)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hu : computed.prepared.partition.stateBlock u = B) :
    Relation.EqvGen (strictWeightedRecordEdge out.records W) u v ↔
    DirThresholdSCC G T data.decomp (fun w => w < W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  constructor
  · intro path
    clear hu
    induction path with
    | rel a b he =>
      obtain ⟨w,hr,hw⟩ := he
      have hw0 := RuntimeTinyJoinEvents.records_nonnegative p prelude out (_,_,w) hr
      have hs := out.weak_paths_paper hmst w hw0
        (Relation.ReflTransGen.single ⟨w,Or.inl hr,le_rfl⟩)
      obtain ⟨⟨f,hf⟩,⟨b,hb⟩⟩ := hs
      exact ⟨⟨f,hf.trans_lt hw⟩,⟨b,hb.trans_lt hw⟩⟩
    | refl a => exact dirThresholdSCC_refl G T data.decomp hW (computed.prepared.packing.index.symm a)
    | symm a b he ih => exact dirThresholdSCC_symm G T data.decomp ih
    | trans a b c hab hbc ih₁ ih₂ => exact dirThresholdSCC_trans G T data.decomp ih₁ ih₂
  · rintro ⟨⟨f,hf⟩,⟨b,hb⟩⟩
    let V := max f.maxArcLen b.maxArcLen
    have hV : 0 ≤ V := f.maxArcLen_nonneg.trans (le_max_left _ _)
    have hVW : V < W := max_lt hf hb
    have hs : DirThresholdSCC G T data.decomp (fun w => w ≤ V)
        (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) :=
      ⟨⟨f,le_max_left _ _⟩,⟨b,le_max_right _ _⟩⟩
    have hp := (out.weak_paths_iff_paper hmst hlarge B hns V hV (hVW.trans_le hcut) u v hu).mpr hs
    have convert {a b : Fin computed.prepared.packing.arrays.inverse.size}
        (path : Relation.ReflTransGen (symmetricThresholdRecordEdge out.records V) a b) :
        Relation.EqvGen (strictWeightedRecordEdge out.records W) a b := by
      induction path with
      | refl => exact .refl _
      | tail _ he ih =>
        obtain ⟨w,hr,hw⟩ := he
        apply Relation.EqvGen.trans _ _ _ ih
        rcases hr with hr | hr
        · exact .rel _ _ ⟨w,hr,hw.trans_lt hVW⟩
        · exact .symm _ _ (.rel _ _ ⟨w,hr,hw.trans_lt hVW⟩)
    exact convert hp
end RuntimeTinyJoinEvents
end SSSP.Local
