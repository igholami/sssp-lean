import SSSP.Local.RuntimeMiddleOriginalRecords
import SSSP.Local.RuntimeBlockIsolation

/-! Project actual selected-tree paths into the executed middle original
records. Below-cutoff selected edges become true tiny-representative loops. -/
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
    {hlarge : 2*(L G.n)^4<G.n} {representative : RuntimeTinyRepresentativeArray p prelude}
namespace RuntimeMiddleJoinStream
variable (stream : RuntimeMiddleJoinStream p prelude hlarge)

 theorem selected_representative_eq (B : Fin computed.prepared.partition.size)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected)
    (hw : (computed.trees B).block.graph.w e<(prelude.cutoffs.2 B).value) :
    representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))=
      representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.v e)) := by
  rw [representative.property,representative.property]
  apply congrArg (computed.trees B).block.embed
  apply ((prelude.components B).same_iff _ _).mpr
  exact reachableIn_of_edge (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,hw⟩) (Or.inl ⟨rfl,rfl⟩)

 theorem selected_project (presence : RuntimeMiddleGridPresence prelude)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected)
    (W : ℝ) (hw : (computed.trees B).block.graph.w e<W) :
    Relation.EqvGen (strictWeightedRecordEdge stream.originalRecords W)
      (representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.u e)))
      (representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.v e))) := by
  by_cases hbelow : (computed.trees B).block.graph.w e<(prelude.cutoffs.2 B).value
  · rw [selected_representative_eq (representative := representative) B e he hbelow]
    exact .refl _
  · exact .rel _ _ ⟨(computed.trees B).block.graph.w e,
      stream.contains_selected_weighted presence B unaligned e he (le_of_not_gt hbelow),hw⟩

 theorem selected_paths_project (presence : RuntimeMiddleGridPresence prelude)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (V W : ℝ) (hVW : V<W) (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (path : Relation.ReflTransGen (symmetricThresholdRecordEdge (runtimeBlockSelectedRecords B) V) u v) :
    Relation.EqvGen (strictWeightedRecordEdge stream.originalRecords W) (representative.val u) (representative.val v) := by
  have hedge : ∀a b,symmetricThresholdRecordEdge (runtimeBlockSelectedRecords B) V a b →
      Relation.EqvGen (strictWeightedRecordEdge stream.originalRecords W) (representative.val a) (representative.val b) := by
    intro a b hab
    obtain ⟨w,hr,hw⟩ := hab
    rcases hr with hr|hr
    · obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
      have hs := congrArg Prod.fst heq
      have ht := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.1) heq
      have hweight := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.2) heq
      change (computed.trees B).block.embed ((computed.trees B).block.graph.u e)=a at hs
      change (computed.trees B).block.embed ((computed.trees B).block.graph.v e)=b at ht
      have hstep := stream.selected_project (representative := representative) presence B unaligned e he W
        ((hweight.trans_le hw).trans_lt hVW)
      rw [hs,ht] at hstep
      exact hstep
    · obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
      have hs := congrArg Prod.fst heq
      have ht := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.1) heq
      have hweight := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.2) heq
      change (computed.trees B).block.embed ((computed.trees B).block.graph.u e)=b at hs
      change (computed.trees B).block.embed ((computed.trees B).block.graph.v e)=a at ht
      have hstep := stream.selected_project (representative := representative) presence B unaligned e he W
        ((hweight.trans_le hw).trans_lt hVW)
      rw [hs,ht] at hstep
      exact .symm _ _ hstep
  induction path with
  | refl =>exact .refl _
  | tail hab hbc ih =>exact .trans _ _ _ ih (hedge _ _ hbc)

 theorem paper_scc_project (presence : RuntimeMiddleGridPresence prelude) (hmst : T.IsMST)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (W : ℝ) (hW : 0<W)
    (hisolated : ∀s,computed.prepared.partition.stateBlock s=B →∀th : ℝ,
      theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=(th : WithTop ℝ) →W≤th)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) (hu : computed.prepared.partition.stateBlock u=B)
    (hscc : DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v)) :
    computed.prepared.partition.stateBlock v=B ∧
      Relation.EqvGen (strictWeightedRecordEdge stream.originalRecords W) (representative.val u) (representative.val v) := by
  obtain ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩ := hscc
  let V := max forward.maxArcLen backward.maxArcLen
  have hV : 0≤V := forward.maxArcLen_nonneg.trans (le_max_left _ _)
  have hVW : V<W := max_lt hf hb
  have hsccV : DirThresholdSCC G T data.decomp (fun w =>w≤V)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) :=
    ⟨⟨forward,le_max_left _ _⟩,⟨backward,le_max_right _ _⟩⟩
  have path := (runtimeJoin_scc G T data.decomp computed.prepared.packing.index computed.prepared.partition
    computed.prepared.arcs computed.prepared.arcs_complete (fun C =>(computed.trees C).block) hmst V hV _ _).mpr hsccV
  have htheta : ∀t,computed.prepared.partition.stateBlock (computed.prepared.packing.index t)=B →∀th : ℝ,
      theta (localRadialParams G T data.decomp) t=(th : WithTop ℝ) →V<th := by
    intro t ht th hth
    have hh := hisolated (computed.prepared.packing.index t) ht th (by simpa only [Equiv.symm_apply_apply] using hth)
    exact hVW.trans_le hh
  obtain ⟨t,hteq,htB,hrecords⟩ := theta_isolated_runtime_lift B V htheta (computed.prepared.packing.index.symm u)
    (by simpa only [Equiv.apply_symm_apply] using hu) path
  have he : computed.prepared.packing.index.symm v=t := Sum.inl.inj hteq
  subst t
  simp only [Equiv.apply_symm_apply] at htB hrecords
  exact ⟨htB,stream.selected_paths_project presence B unaligned V W hVW u v hrecords⟩

end RuntimeMiddleJoinStream
end SSSP.Local
