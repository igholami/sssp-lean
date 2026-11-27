import SSSP.Outer.StoredNumericInnerReferenceData
import SSSP.Outer.StoredNumericInnerWeightPolicy
import SSSP.Outer.OuterInnerWeightPolicy

/-! Adaptive branch and separate-grid equality give one identical original
weight predicate for both retained numeric and reference event streams. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
 {tables : AuxEdgeTables D cert}
 {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
 {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
 (prelude : StoredNumericGridPreparation columns base)

theorem numericInnerWeightPredicate_agrees (parts : StoredNumericPartData prelude)
 (paperParts : StoredOuterPartPartition
  (mkOuterGridCtxOf D cert hmst prelude.paperPreparation.inputs) prep.special.index)
 (trees : OuterBlockSelections D cert hmst)
 (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : prelude.paperPreparation.inputs.aligned B=false)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
 (hnumeric : 2≤columns.counts (prelude.paperBlock B).castSucc) (W w : ℝ) :
 numericInnerWeightPredicate (prelude:=prelude) (prelude.paperBlock B) hnumeric
  (readStoredNumericSignificantEdges prelude parts (prelude.paperBlock B)
   (stars.trees (prelude.paperBlock B)).selection.selected (fun _ h =>h)).val.length W w ↔
 outerInnerWeightPredicate (p:=prelude.paperPreparation) B hns
  (readOuterInnerSources prelude.paperPreparation prep.special.index paperParts trees B hal hns
   (trees B).selected (fun _ h =>h)).val.length W w := by
 have hc := numericInnerSourceCount_eq prelude parts paperParts trees B hal hns
 unfold numericInnerWeightPredicate outerInnerWeightPredicate
 rw [hc]
 by_cases hs : (readOuterInnerSources prelude.paperPreparation prep.special.index paperParts trees B hal hns
   (trees B).selected (fun _ h =>h)).val.length≤outerSeparateSteps D
 · simp only [hs,ite_true]
   rfl
 · simp only [hs,ite_false]
   rw [numericInnerSeparateGrid_eq prelude B hns hnumeric]
   rfl
end SSSP.Outer
