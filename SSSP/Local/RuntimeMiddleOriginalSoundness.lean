import SSSP.Local.RuntimeMiddleRecordThresholds
import SSSP.Local.RuntimeTinyFiberStrictSCC
import SSSP.Local.RuntimeSelectedJoinStrict

/-! Actual middle original paths lift through the computed tiny fibers to
physical selected-tree paths, and hence original directed threshold SCCs. -/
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

include representative hlarge in
 theorem runtimeMiddleEvent_original_scc (tiny : RuntimeTinyJoinEvents p prelude)
    (hmst : T.IsMST) (event : RuntimeMiddleJoinEvent p prelude) (W : ℝ) (hW : 0<W)
    (hcut : (prelude.cutoffs.2 event.original.1).value≤W) (hw : event.original.2.weight<W) :
    DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm event.original.2.source)
      (computed.prepared.packing.index.symm event.original.2.target) := by
  let B := event.original.1
  let block := (computed.trees B).block
  let u := block.embed (block.graph.u event.original.2.edge)
  let v := block.embed (block.graph.v event.original.2.edge)
  have hsrc : event.original.2.source=representative.val u :=
    event.original.2.source_eq.trans (representative.property B _).symm
  have hdst : event.original.2.target=representative.val v :=
    event.original.2.target_eq.trans (representative.property B _).symm
  have hs := tiny.sameRepresentative_strict_scc representative hmst hlarge W hW event.original.2.source u
    (by rw [RuntimeMiddleJoinEvent.source_block p prelude event];exact hcut)
    (by rw [hsrc];exact runtimeTinyRepresentative_idempotent p prelude representative u)
  have ht := tiny.sameRepresentative_strict_scc representative hmst hlarge W hW event.original.2.target v
    (by rw [RuntimeMiddleJoinEvent.target_block p prelude event];exact hcut)
    (by rw [hdst];exact runtimeTinyRepresentative_idempotent p prelude representative v)
  have he := (threshold_join_lt_iff_scc G T hmst data.decomp hW _ _).mp
    (runtimeSelectedJoin_strict hmst B event.original.2.edge event.original.2.selected W
      (event.original.2.weight_eq.symm.trans_lt hw))
  exact dirThresholdSCC_trans G T data.decomp (dirThresholdSCC_trans G T data.decomp hs he)
    (dirThresholdSCC_symm G T data.decomp ht)

namespace RuntimeMiddleJoinForest
variable (out : RuntimeMiddleJoinForest p prelude hlarge representative)

 theorem original_paths_scc (tiny : RuntimeTinyJoinEvents p prelude) (hmst : T.IsMST)
    (B : Fin computed.prepared.partition.size) (W : ℝ) (hW : 0<W)
    (hcut : (prelude.cutoffs.2 B).value≤W)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) (hu : computed.prepared.partition.stateBlock u=B)
    (path : Relation.EqvGen (strictWeightedRecordEdge out.source.originalRecords W) u v) :
    DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  let S := fun a b : Fin computed.prepared.packing.arrays.inverse.size =>
    DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm a) (computed.prepared.packing.index.symm b)
  have mapped : Relation.EqvGen S u v := by
    apply eqvGen_transport_group computed.prepared.partition.stateBlock B
      (fun a b hab =>by obtain ⟨w,hw,_⟩:=hab;exact out.originals_stable (a,b,w) hw) ?_ path hu
    intro a b hab ha
    obtain ⟨w,hr,hw⟩ := hab
    obtain ⟨event,_,heq⟩ := List.mem_map.mp hr
    have hs := congrArg Prod.fst heq
    have ht := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.1) heq
    have hweight := congrArg (fun r : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size =>r.2.2) heq
    change event.original.2.source=a at hs
    change event.original.2.target=b at ht
    have hB : event.original.1=B := (RuntimeMiddleJoinEvent.source_block p prelude event).symm.trans
      ((congrArg computed.prepared.partition.stateBlock hs).trans ha)
    have hp := runtimeMiddleEvent_original_scc (hlarge := hlarge) (representative := representative) tiny hmst event W hW
      (by rw [hB];exact hcut) (hweight.trans_lt hw)
    rw [hs,ht] at hp
    exact hp
  clear path hu
  induction mapped with
  | rel a b hab =>exact hab
  | refl a =>exact dirThresholdSCC_refl G T data.decomp hW _
  | symm a b hab ih =>exact dirThresholdSCC_symm G T data.decomp ih
  | trans a b c hab hbc ih₁ ih₂ =>exact dirThresholdSCC_trans G T data.decomp ih₁ ih₂

 theorem original_projected_paths_scc (tiny : RuntimeTinyJoinEvents p prelude) (hmst : T.IsMST)
    (B : Fin computed.prepared.partition.size) (W : ℝ) (hW : 0<W)
    (hcut : (prelude.cutoffs.2 B).value≤W)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) (hu : computed.prepared.partition.stateBlock u=B)
    (path : Relation.EqvGen (strictWeightedRecordEdge out.source.originalRecords W)
      (representative.val u) (representative.val v)) :
    DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  have hgroup := eqvGen_group_preserves computed.prepared.partition.stateBlock
    (fun a b hab =>by obtain ⟨w,hw,_⟩:=hab;exact out.originals_stable (a,b,w) hw) path
  have hv : computed.prepared.partition.stateBlock v=B := by
    rw [runtimeTinyRepresentative_block p prelude representative u,
      runtimeTinyRepresentative_block p prelude representative v,hu] at hgroup
    exact hgroup.symm
  have hs := tiny.sameRepresentative_strict_scc representative hmst hlarge W hW u (representative.val u)
    (by rw [hu];exact hcut) (runtimeTinyRepresentative_idempotent p prelude representative u).symm
  have ht := tiny.sameRepresentative_strict_scc representative hmst hlarge W hW v (representative.val v)
    (by rw [hv];exact hcut) (runtimeTinyRepresentative_idempotent p prelude representative v).symm
  have hm := out.original_paths_scc tiny hmst B W hW hcut (representative.val u) (representative.val v)
    ((runtimeTinyRepresentative_block p prelude representative u).trans hu) path
  exact dirThresholdSCC_trans G T data.decomp (dirThresholdSCC_trans G T data.decomp hs hm)
    (dirThresholdSCC_symm G T data.decomp ht)

end RuntimeMiddleJoinForest
end SSSP.Local
