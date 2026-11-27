import SSSP.Outer.StoredNumericInnerGroupedSemantics
import SSSP.Outer.StoredNumericPartSemantics

/-! Trace membership and block provenance of actual inner records, plus the
cutoff-component equality for discarded selected edges. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

 include prelude in
 theorem numericBlockEdge_count_two (B : Fin stars.blocks.size) (e : Fin (stars.trees B).data.graph.m) :
    2≤columns.counts B.castSucc := by
  obtain ⟨B0,x,y,edge,hB,hx,hy,hxB,hyB,ha,hw⟩ := numericBlockEdge_geometry prelude B e
  have hne : (stars.trees B).data.state ((stars.trees B).data.graph.u e)≠
      (stars.trees B).data.state ((stars.trees B).data.graph.v e) := by
    rw [(stars.trees B).data.state_source,(stars.trees B).data.state_target]
    exact (stars.source.input.arcs_sound B ((stars.trees B).data.arc e) ((stars.trees B).data.arc_mem e)).2.2
  have hxy : x≠y := by
    intro eq
    apply hne
    rw [hx,hy,eq]
  have hn : 2≤blockSize (outerRadialParams D cert hmst) B0 := by
    change 2≤(blockStates (outerRadialParams D cert hmst) B0).card
    have hh : 1<(blockStates (outerRadialParams D cert hmst) B0).card := Finset.one_lt_card.mpr ⟨x,by simp [blockStates,hxB],y,by simp [blockStates,hyB],hxy⟩
    omega
  rw [hB,prelude.paperCount]
  exact hn

 theorem numericSelectedBelow_part_eq (B : Fin stars.blocks.size)
    (e : Fin (stars.trees B).data.graph.m) (selected : e∈(stars.trees B).selection.selected)
    (below : (stars.trees B).data.graph.w e<prelude.cutoff B) :
    parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.u e))=
      parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.v e)) := by
  apply (parts.components.same_iff _ _).mpr
  apply Relation.EqvGen.rel
  apply List.mem_map.mpr
  refine ⟨_,numericPartSelected_mem prelude B e ?_ below,rfl⟩
  rw [←List.mem_toFinset,(stars.trees B).selection.selected_spec] at selected
  exact selected

 theorem buildNumericInnerBlock_unaligned (B : Fin stars.blocks.size)
    (e : StoredNumericInnerEvent prelude parts) (he : e∈(buildNumericInnerBlock prelude parts B).val) :
    prelude.alignment.alignment.aligned B=false := by
  unfold buildNumericInnerBlock at he
  simp only [Comp.emit_val] at he
  split at he
  · rename_i take
    have h := (Bool.and_eq_true_iff.mp take).1
    cases hf : prelude.alignment.alignment.aligned B <;> simp_all
  · simp only [Comp.pure_val,List.not_mem_nil] at he

 theorem StoredNumericInnerStream.unaligned (stream : StoredNumericInnerStream prelude parts)
    (e : StoredNumericInnerEvent prelude parts) (he : e∈stream.events) :
    prelude.alignment.alignment.aligned e.original.1=false := by
  have hc := stream.member_cache e he
  rw [stream.cache_eq] at hc
  exact buildNumericInnerBlock_unaligned e.original.1 e hc

 theorem StoredNumericInnerForest.significant_present (out : StoredNumericInnerForest prelude parts)
    (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B=false)
    (hns : 2≤columns.counts B.castSucc) (source : StoredNumericSignificantEdge prelude parts B)
    (hs : source∈(readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h =>h)).val) :
    ∃r∈out.records,r.1=source.sourcePart ∧r.2.1=source.targetPart := by
  have hp := buildNumericInnerBlock_originals_perm prelude parts B hal hns
  have hm : (⟨B,source⟩ : (B : Fin stars.blocks.size)×StoredNumericSignificantEdge prelude parts B)∈
      ((buildNumericInnerBlock prelude parts B).val.map StoredNumericInnerEvent.original) :=
    hp.mem_iff.mpr (List.mem_map.mpr ⟨source,hs,rfl⟩)
  obtain ⟨event,he,horig⟩ := List.mem_map.mp hm
  have hcache : event∈out.stream.cache B := by rw [out.stream.cache_eq];exact he
  have hstream : event∈out.stream.events := by
    rw [out.stream.events_eq,List.mem_flatMap]
    exact ⟨B,List.mem_finRange _,hcache⟩
  have hordered := out.ordered_perm.mem_iff.mpr hstream
  refine ⟨StoredNumericInnerEvent.rounded prelude parts event,?_,?_,?_⟩
  · rw [out.records_eq]
    exact List.mem_map.mpr ⟨event,hordered,rfl⟩
  · change event.original.2.sourcePart=source.sourcePart
    rw [horig]
  · change event.original.2.targetPart=source.targetPart
    rw [horig]

end SSSP.Outer
