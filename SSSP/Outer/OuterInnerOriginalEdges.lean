import SSSP.Outer.OuterInnerOriginalThreshold
import SSSP.Outer.OuterInnerConnectivity

/-! Exact selected-edge coverage of the actual inner original record stream.
Edges already contracted into one part are reflexive steps. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

theorem outerInnerOriginal_selected_step (out : OuterInnerForest p index parts terminals.trees)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B=false)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (he : e∈(terminals.trees B).selected) (W : ℝ)
    (hw : (blockMultigraph (outerRadialParams D cert hmst) B).w e<W) :
    Relation.EqvGen (strictWeightedRecordEdge (outerInnerOriginalRecords terminals out) W)
      (outerBlockPart p index parts B ((blockMultigraph _ B).u e))
      (outerBlockPart p index parts B ((blockMultigraph _ B).v e)) := by
  by_cases habove : p.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e
  · let sources := readOuterInnerSources p index parts terminals.trees B hal hns
      (terminals.trees B).selected (fun _ h => h)
    have hmem : e∈sources.val.map OuterInnerSource.edge := by
      rw [readOuterInnerSources_edgeIDs]
      exact List.mem_filter.mpr ⟨he,decide_eq_true habove⟩
    obtain ⟨source,hs,hsource⟩ := List.mem_map.mp hmem
    have hp := buildOuterInnerBlock_originals_perm p index parts terminals.trees B hal hns
    have hm : (⟨B,source⟩ : (B : Fin (outerRadialParams D cert hmst).numBlocks) ×
        OuterInnerSource p index parts terminals.trees B) ∈
        (buildOuterInnerBlock p index parts terminals.trees B).val.map OuterInnerEvent.original :=
      hp.mem_iff.mpr (List.mem_map.mpr ⟨source,hs,rfl⟩)
    obtain ⟨event,hev,horiginal⟩ := List.mem_map.mp hm
    have hstream : event∈out.stream.events := by
      rw [out.stream.events_eq]
      apply List.mem_flatMap.mpr
      refine ⟨B,List.mem_finRange _,?_⟩
      rw [out.stream.cache_eq]
      exact hev
    have hordered := out.ordered_perm.mem_iff.mpr hstream
    apply Relation.EqvGen.rel
    refine ⟨source.weight,?_,?_⟩
    · apply List.mem_map.mpr
      refine ⟨event,hordered,?_⟩
      rw [horiginal]
      simp only [source.source_eq,source.target_eq,hsource]
    · rw [source.weight_eq,hsource]
      exact hw
  · rw [outerSelectedBelow_part_eq p index parts terminals.trees B hns e he (lt_of_not_ge habove)]
    exact Relation.EqvGen.refl _

end SSSP.Outer
