import SSSP.Outer.StoredNumericInnerWeightPolicy
import SSSP.Outer.OuterInnerWeightPolicy
import SSSP.Outer.StoredNumericInnerForest
import SSSP.Outer.OuterInnerForest

/-! Weighted completeness and adaptive threshold policy for actual selected
source scans and their materialized per-block event caches. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
 {tables : AuxEdgeTables D cert}
 {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
 {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
 {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

theorem numericInnerSource_by_edge (B : Fin stars.blocks.size)
 (e : Fin (stars.trees B).data.graph.m) (selected : e∈(stars.trees B).selection.selected)
 (above : prelude.cutoff B≤(stars.trees B).data.graph.w e) :
 ∃source∈(readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h=>h)).val,
  source.edge=e := by
 have he : e∈(readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected
   (fun _ h=>h)).val.map StoredNumericSignificantEdge.edge := by
   rw [readStoredNumericSignificantEdges_ids]
   exact List.mem_filter.mpr ⟨selected,decide_eq_true above⟩
 exact List.mem_map.mp he

theorem buildNumericInnerBlock_weight_policy (B : Fin stars.blocks.size)
 (hal : prelude.alignment.alignment.aligned B=false) (hns : 2≤columns.counts B.castSucc)
 (event : StoredNumericInnerEvent prelude parts) (he : event∈(buildNumericInnerBlock prelude parts B).val)
 (W : ℝ) : event.lower≤W ↔numericInnerWeightPredicate (prelude:=prelude) B hns
  (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h=>h)).val.length
  W event.original.2.weight := by
 have htake : (!prelude.alignment.alignment.aligned B && decide (2≤columns.counts B.castSucc))=true := by simp [hal,hns]
 unfold buildNumericInnerBlock at he
 simp only [Comp.emit_val] at he
 split at he
 · simp only [Comp.bind_val',Comp.map_val] at he
   change event∈(orderNumericInnerBlock B hns
    (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h=>h)).val).val.events at he
   exact orderNumericInnerBlock_weight_policy B hns _ event he W
 · rename_i hbad
   exact False.elim (hbad htake)

theorem StoredNumericInnerForest.original_present (out : StoredNumericInnerForest prelude parts)
 (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B=false) (hns : 2≤columns.counts B.castSucc)
 (source : StoredNumericSignificantEdge prelude parts B)
 (hs : source∈(readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h=>h)).val) :
 ∃event∈out.ordered,event.original=⟨B,source⟩ := by
 have hp := buildNumericInnerBlock_originals_perm prelude parts B hal hns
 have hm : (⟨B,source⟩ : (B : Fin stars.blocks.size)×StoredNumericSignificantEdge prelude parts B)∈
  (buildNumericInnerBlock prelude parts B).val.map StoredNumericInnerEvent.original :=
  hp.mem_iff.mpr (List.mem_map.mpr ⟨source,hs,rfl⟩)
 obtain ⟨event,he,horiginal⟩ := List.mem_map.mp hm
 have hcache : event∈out.stream.cache B := by rw [out.stream.cache_eq];exact he
 have hstream : event∈out.stream.events := by
   rw [out.stream.events_eq]
   exact List.mem_flatMap.mpr ⟨B,List.mem_finRange _,hcache⟩
 exact ⟨event,out.ordered_perm.mem_iff.mpr hstream,horiginal⟩

theorem StoredNumericInnerForest.original_present_with_cache (out : StoredNumericInnerForest prelude parts)
 (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B=false) (hns : 2≤columns.counts B.castSucc)
 (source : StoredNumericSignificantEdge prelude parts B)
 (hs : source∈(readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h=>h)).val) :
 ∃event∈out.ordered,event∈(buildNumericInnerBlock prelude parts B).val ∧event.original=⟨B,source⟩ := by
 have hp := buildNumericInnerBlock_originals_perm prelude parts B hal hns
 have hm : (⟨B,source⟩ : (B : Fin stars.blocks.size)×StoredNumericSignificantEdge prelude parts B)∈
  (buildNumericInnerBlock prelude parts B).val.map StoredNumericInnerEvent.original :=
  hp.mem_iff.mpr (List.mem_map.mpr ⟨source,hs,rfl⟩)
 obtain ⟨event,he,horiginal⟩ := List.mem_map.mp hm
 have hcache : event∈out.stream.cache B := by rw [out.stream.cache_eq];exact he
 have hstream : event∈out.stream.events := by
   rw [out.stream.events_eq]
   exact List.mem_flatMap.mpr ⟨B,List.mem_finRange _,hcache⟩
 exact ⟨event,out.ordered_perm.mem_iff.mpr hstream,he,horiginal⟩

section Paper
variable {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst≃Fin n}
 {paperParts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
 {trees : OuterBlockSelections D cert hmst}

theorem outerInnerSource_by_edge (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : p.inputs.aligned B=false) (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
 (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) (selected : e∈(trees B).selected)
 (above : p.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e) :
 ∃source∈(readOuterInnerSources p index paperParts trees B hal hns (trees B).selected (fun _ h=>h)).val,source.edge=e := by
 have he : e∈(readOuterInnerSources p index paperParts trees B hal hns (trees B).selected
   (fun _ h=>h)).val.map OuterInnerSource.edge := by
   rw [readOuterInnerSources_edgeIDs]
   exact List.mem_filter.mpr ⟨selected,decide_eq_true above⟩
 exact List.mem_map.mp he

theorem buildOuterInnerBlock_weight_policy (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : p.inputs.aligned B=false) (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
 (event : OuterInnerEvent p index paperParts trees) (he : event∈(buildOuterInnerBlock p index paperParts trees B).val)
 (W : ℝ) : event.lower≤W ↔outerInnerWeightPredicate (p:=p) B hns
  (readOuterInnerSources p index paperParts trees B hal hns (trees B).selected (fun _ h=>h)).val.length
  W event.original.2.weight := by
 have htake : (!p.inputs.aligned B && decide (2≤blockSize (outerRadialParams D cert hmst) B))=true := by simp [hal,hns]
 unfold buildOuterInnerBlock at he
 simp only [Comp.emit_val] at he
 split at he
 · simp only [Comp.bind_val',Comp.map_val] at he
   change event∈(orderOuterInnerBlock B hns
    (readOuterInnerSources p index paperParts trees B hal hns (trees B).selected (fun _ h=>h)).val).val.events at he
   exact orderOuterInnerBlock_weight_policy B hns _ event he W
 · rename_i hbad
   exact False.elim (hbad htake)

theorem OuterInnerForest.original_present (out : OuterInnerForest p index paperParts trees)
 (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : p.inputs.aligned B=false) (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
 (source : OuterInnerSource p index paperParts trees B)
 (hs : source∈(readOuterInnerSources p index paperParts trees B hal hns (trees B).selected (fun _ h=>h)).val) :
 ∃event∈out.ordered,event.original=⟨B,source⟩ := by
 have hp := buildOuterInnerBlock_originals_perm p index paperParts trees B hal hns
 have hm : (⟨B,source⟩ : (B : Fin (outerRadialParams D cert hmst).numBlocks)×OuterInnerSource p index paperParts trees B)∈
  (buildOuterInnerBlock p index paperParts trees B).val.map OuterInnerEvent.original :=
  hp.mem_iff.mpr (List.mem_map.mpr ⟨source,hs,rfl⟩)
 obtain ⟨event,he,horiginal⟩ := List.mem_map.mp hm
 have hcache : event∈out.stream.cache B := by rw [out.stream.cache_eq];exact he
 have hstream : event∈out.stream.events := by
   rw [out.stream.events_eq]
   exact List.mem_flatMap.mpr ⟨B,List.mem_finRange _,hcache⟩
 exact ⟨event,out.ordered_perm.mem_iff.mpr hstream,horiginal⟩
theorem OuterInnerForest.original_present_with_cache (out : OuterInnerForest p index paperParts trees)
 (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : p.inputs.aligned B=false) (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
 (source : OuterInnerSource p index paperParts trees B)
 (hs : source∈(readOuterInnerSources p index paperParts trees B hal hns (trees B).selected (fun _ h=>h)).val) :
 ∃event∈out.ordered,event∈(buildOuterInnerBlock p index paperParts trees B).val ∧event.original=⟨B,source⟩ := by
 have hp := buildOuterInnerBlock_originals_perm p index paperParts trees B hal hns
 have hm : (⟨B,source⟩ : (B : Fin (outerRadialParams D cert hmst).numBlocks)×OuterInnerSource p index paperParts trees B)∈
  (buildOuterInnerBlock p index paperParts trees B).val.map OuterInnerEvent.original :=
  hp.mem_iff.mpr (List.mem_map.mpr ⟨source,hs,rfl⟩)
 obtain ⟨event,he,horiginal⟩ := List.mem_map.mp hm
 have hcache : event∈out.stream.cache B := by rw [out.stream.cache_eq];exact he
 have hstream : event∈out.stream.events := by
   rw [out.stream.events_eq]
   exact List.mem_flatMap.mpr ⟨B,List.mem_finRange _,hcache⟩
 exact ⟨event,out.ordered_perm.mem_iff.mpr hstream,he,horiginal⟩
end Paper
end SSSP.Outer
