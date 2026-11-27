import SSSP.Outer.StoredNumericInnerOrderSemantics
import SSSP.Outer.OuterInnerOrderSemantics
import SSSP.Outer.StoredNumericSignificantCount
import SSSP.Outer.StoredNumericPaperPreparation
import SSSP.Local.AdaptiveInnerThreshold

/-! The numeric and paper references choose the same adaptive branch and use
identical separate-grid values. No runtime constructor calls the paper view. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
 {tables : AuxEdgeTables D cert}
 {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
 {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
 (prelude : StoredNumericGridPreparation columns base)

theorem numericInnerSeparateGrid_eq (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
 (hnumeric : 2≤columns.counts (prelude.paperBlock B).castSucc) :
 (buildSeparateNumericBlockGrid prelude (prelude.paperBlock B) hnumeric).val.grid=
 (buildSeparateOuterBlockGrid prelude.paperPreparation B hns).val.grid := rfl

theorem numericInnerSourceCount_eq (parts : StoredNumericPartData prelude)
 (paperParts : StoredOuterPartPartition
  (mkOuterGridCtxOf D cert hmst prelude.paperPreparation.inputs) prep.special.index)
 (trees : OuterBlockSelections D cert hmst)
 (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : prelude.paperPreparation.inputs.aligned B=false)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B) :
 (readStoredNumericSignificantEdges prelude parts (prelude.paperBlock B)
   (stars.trees (prelude.paperBlock B)).selection.selected (fun _ h =>h)).val.length=
 (readOuterInnerSources prelude.paperPreparation prep.special.index paperParts trees B hal hns
   (trees B).selected (fun _ h =>h)).val.length := by
 have ha := congrArg List.length (readStoredNumericSignificantEdges_ids prelude parts (prelude.paperBlock B)
   (stars.trees (prelude.paperBlock B)).selection.selected (fun _ h =>h))
 have hc := congrArg List.length (readOuterInnerSources_edgeIDs prelude.paperPreparation prep.special.index paperParts trees
   B hal hns (trees B).selected (fun _ h =>h))
 simp only [List.length_map] at ha hc
 apply ha.trans
 apply (numericSignificantListLength_eq prelude B).trans
 apply Eq.trans ?_ hc.symm
 have hnodup := (trees B).selected_nodup.filter
  (fun e =>decide (prelude.paperPreparation.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e))
 rw [←List.toFinset_card_of_nodup hnodup]
 simp only [List.toFinset_filter,(trees B).selected_spec,(trees B).tree_eq,decide_eq_true_eq]
 rfl
end SSSP.Outer
