import SSSP.Outer.StoredNumericInnerRecordReference
import SSSP.Outer.StoredNumericInnerForestSemantics
import SSSP.Outer.OuterInnerForestSemantics
import SSSP.Primitives.WeightedRecordConnectivity
/-! Exact numeric/reference inner queries. This is the cutoff contraction and
separate-grid argument in `outer.tex`, Numerical Scales and Atom Substitution:
sub-cutoff MST edges contract to part identities; at every retained boundary,
MST threshold replacement preserves the resulting rounded connectivity. -/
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
 {prelude : StoredNumericGridPreparation columns base}



theorem numericInnerRecord_paths_iff (parts : StoredNumericPartData prelude)
 (terminals : OuterGlobalTerminals prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts))
 (actual : StoredNumericInnerForest prelude parts)
 (paper : OuterInnerForest prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts) terminals.trees)
 (W : ℝ) (u v : Fin parts.components.size) :
 Relation.ReflTransGen (symmetricThresholdRecordEdge actual.records W) u v ↔
 Relation.ReflTransGen (symmetricThresholdRecordEdge paper.records W) u v := by
 rw [thresholdRecord_paths_iff_eqv,thresholdRecord_paths_iff_eqv]
 constructor
 · intro path
   induction path with
   | rel a b hab =>exact numericInnerRecord_to_paper prelude parts terminals.trees actual paper W hab
   | refl =>exact Relation.EqvGen.refl _
   | symm a b hab ih =>exact Relation.EqvGen.symm _ _ ih
   | trans a b c hab hbc ih₁ ih₂ =>exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
 · intro path
   induction path with
   | rel a b hab =>exact paperInnerRecord_to_numeric prelude parts terminals actual paper W hab
   | refl =>exact Relation.EqvGen.refl _
   | symm a b hab ih =>exact Relation.EqvGen.symm _ _ ih
   | trans a b c hab hbc ih₁ ih₂ =>exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem forestQuery_nonnegative {n k : ℕ} (F : RootedForest k)
 (height : Fin k→ℝ) (leaf : Fin n→Fin k) (hn : ∀i,0≤height i) (u v : Fin n) :
 0≤forestBottleneckValue F height leaf u v := by
 unfold forestBottleneckValue
 split
 · exact le_top
 · exact_mod_cast hn _

private theorem withTopNonnegative_eq_of_weak_cuts (a b : WithTop ℝ)
 (ha : 0≤a) (hb : 0≤b)
 (cuts : ∀W : ℝ,0≤W→(a≤(W : WithTop ℝ) ↔b≤(W : WithTop ℝ))) : a=b := by
 have bound : ∀a b : WithTop ℝ,0≤b→
  (∀W : ℝ,0≤W→(a≤(W : WithTop ℝ) ↔b≤(W : WithTop ℝ)))→a≤b := by
  intro a b hb hc
  cases b using WithTop.recTopCoe with
  | top =>exact le_top
  | coe r =>
    have hr : 0≤r := by exact_mod_cast hb
    exact (hc r hr).mpr le_rfl
 exact le_antisymm (bound a b hb cuts) (bound b a ha (fun W hW=>(cuts W hW).symm))

theorem numericInnerForest_query_eq (parts : StoredNumericPartData prelude)
 (terminals : OuterGlobalTerminals prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts)) (u v : Fin parts.components.size) :
 let actual := (buildStoredNumericInnerForest prelude parts).val
 let paper := (buildOuterInnerForest prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts) terminals.trees).val
 forestBottleneckValue actual.raw.forest actual.raw.merges.height
  (enumeratedKruskalLeaf actual.records) u v =
 forestBottleneckValue paper.index.forest paper.index.height paper.index.leaf u v := by
 let actual := (buildStoredNumericInnerForest prelude parts).val
 let paper := (buildOuterInnerForest prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts) terminals.trees).val
 apply withTopNonnegative_eq_of_weak_cuts
 · exact forestQuery_nonnegative _ _ _
    (actual.raw.height_nonnegative (fun r hr=>(actual.records_positive r hr).le)) u v
 · apply forestQuery_nonnegative
   rw [show paper.index.height=_ from buildOuterInnerForest_height terminals]
   exact buildKruskalMerges_height_nonneg _ _
    (enumerateKruskalEvents_nonneg paper.records
     (fun r hr=>(OuterInnerForest.records_positive terminals paper r hr).le))
 · intro W hW
   exact (actual.threshold u v W hW).trans
    ((numericInnerRecord_paths_iff parts terminals actual paper W u v).trans
     (buildOuterInnerForest_threshold terminals u v W hW).symm)

theorem numericPrunedInnerForest_query_eq (parts : StoredNumericPartData prelude)
 (terminals : OuterGlobalTerminals prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts)) (u v : Fin parts.components.size) :
 let actual := (buildStoredNumericPrunedInnerForest prelude parts).val
 let paper := (buildOuterPrunedInnerForest prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts) terminals.trees).val
 forestBottleneckValue actual.result.forest actual.result.height actual.result.terminalLeaf u v =
 forestBottleneckValue paper.result.forest paper.result.height paper.result.terminalLeaf u v := by
 let actual := (buildStoredNumericPrunedInnerForest prelude parts).val
 let paper := (buildOuterPrunedInnerForest prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts) terminals.trees).val
 change forestBottleneckValue actual.result.forest actual.result.height actual.result.terminalLeaf u v =
  forestBottleneckValue paper.result.forest paper.result.height paper.result.terminalLeaf u v
 rw [actual.bottleneck,paper.bottleneck]
 exact numericInnerForest_query_eq parts terminals u v

theorem numericPrunedInnerForest_query_eq_of_eq (parts : StoredNumericPartData prelude)
 (actual : StoredNumericPrunedInnerForest prelude parts)
 (actual_eq : actual=(buildStoredNumericPrunedInnerForest prelude parts).val)
 (terminals : OuterGlobalTerminals prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts)) (u v : Fin parts.components.size) :
 let paper := (buildOuterPrunedInnerForest prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts) terminals.trees).val
 forestBottleneckValue actual.result.forest actual.result.height actual.result.terminalLeaf u v =
 forestBottleneckValue paper.result.forest paper.result.height paper.result.terminalLeaf u v := by
 subst actual
 exact numericPrunedInnerForest_query_eq parts terminals u v
end SSSP.Outer
