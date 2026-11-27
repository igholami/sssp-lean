import SSSP.Local.RuntimeMiddleOriginalSoundness
import SSSP.Local.RuntimeMiddleProjection

/-! Compose actual separate-grid class boundaries with actual selected-tree
paths. The upper cutoff can truncate 2H before any block attachment activates. -/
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
namespace RuntimeMiddleJoinForest
variable (out : RuntimeMiddleJoinForest p prelude hlarge representative)

 theorem strict_query_iff_paper (tiny : RuntimeTinyJoinEvents p prelude) (hmst : T.IsMST)
    (presence : RuntimeMiddleGridPresence prelude)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (i : Fin grid.grid.len)
    (hcut : (prelude.cutoffs.2 B).value≤grid.grid.base i)
    (hisolated : ∀s,computed.prepared.partition.stateBlock s=B →∀th : ℝ,
      theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=(th : WithTop ℝ) →grid.grid.base i≤th)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) (hu : computed.prepared.partition.stateBlock u=B) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(grid.grid.base i : WithTop ℝ) ↔
    DirThresholdSCC G T data.decomp (fun w =>w<grid.grid.base i)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  have hgroup := (runtimeTinyRepresentative_block p prelude representative u).trans hu
  apply (out.strict_threshold u v _ (grid.grid.base_pos i)).trans
  apply (out.strict_paths_original_iff B grid hgrid i _ _ hgroup).trans
  exact ⟨out.original_projected_paths_scc tiny hmst B _ (grid.grid.base_pos i) hcut u v hu,
    fun hscc =>(out.source.paper_scc_project presence hmst B unaligned _ (grid.grid.base_pos i) hisolated u v hu hscc).2⟩

 theorem weak_query_iff_paper_cut (tiny : RuntimeTinyJoinEvents p prelude) (hmst : T.IsMST)
    (presence : RuntimeMiddleGridPresence prelude)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : prelude.separate B=some grid) (i : Fin grid.grid.len)
    (U : ℝ) (hU : 0<U) (hU_le : U≤2*grid.grid.base i)
    (hcut : (prelude.cutoffs.2 B).value≤U)
    (hisolated : ∀s,computed.prepared.partition.stateBlock s=B →∀th : ℝ,
      theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=(th : WithTop ℝ) →U≤th)
    (restrict : ∀r∈out.source.originalRecords,computed.prepared.partition.stateBlock r.1=B →
      r.2.2 < 2*grid.grid.base i → r.2.2 < U)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) (hu : computed.prepared.partition.stateBlock u=B) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v≤(grid.grid.base i : WithTop ℝ) ↔
    DirThresholdSCC G T data.decomp (fun w =>w<U)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  have hgroup := (runtimeTinyRepresentative_block p prelude representative u).trans hu
  have hrestrict : Relation.EqvGen (strictWeightedRecordEdge out.source.originalRecords (2*grid.grid.base i))
        (representative.val u) (representative.val v) ↔
      Relation.EqvGen (strictWeightedRecordEdge out.source.originalRecords U) (representative.val u) (representative.val v) := by
    constructor
    · intro path
      apply eqvGen_transport_group computed.prepared.partition.stateBlock B
        (fun a b hab =>by obtain ⟨w,hw,_⟩:=hab;exact out.originals_stable (a,b,w) hw) ?_ path hgroup
      intro a b hab ha
      obtain ⟨w,hr,hw⟩ := hab
      exact ⟨w,hr,restrict (a,b,w) hr ha hw⟩
    · apply Relation.EqvGen.mono
      intro a b hab
      obtain ⟨w,hr,hw⟩ := hab
      exact ⟨w,hr,hw.trans_le hU_le⟩
  apply (out.threshold u v _ (grid.grid.base_pos i).le).trans
  apply (thresholdRecord_paths_iff_eqv out.records (grid.grid.base i) _ _).trans
  apply (out.weak_paths_original_iff B grid hgrid i _ _ hgroup).trans
  apply hrestrict.trans
  exact ⟨out.original_projected_paths_scc tiny hmst B U hU hcut u v hu,
    fun hscc =>(out.source.paper_scc_project presence hmst B unaligned U hU hisolated u v hu hscc).2⟩

end RuntimeMiddleJoinForest
end SSSP.Local
