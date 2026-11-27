import SSSP.Outer.OuterPrunedInnerForest
import SSSP.Outer.OuterInnerForestSemantics
import SSSP.Local.HeightFlattenedForestOrder

/-! The actual inner suppression and pruning have strict positive parent heights. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)
attribute [local irreducible] buildOuterInnerForest pruneOuterInnerForest

theorem buildOuterPrunedInnerForest_source :
    (buildOuterPrunedInnerForest p index parts terminals.trees).val.source=
      (buildOuterInnerForest p index parts terminals.trees).val := by
  simp only [buildOuterPrunedInnerForest,pruneOuterInnerForest,Comp.bind_val',Comp.pure_val]

theorem buildOuterPrunedInnerForest_parent_strict :
    let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    ∀u v,out.result.forest.parent u=some v → out.result.height u<out.result.height v := by
  let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
  change ∀u v,out.result.forest.parent u=some v → out.result.height u<out.result.height v
  apply out.result.flattened_height_parent_lt
  · rw [show out.source=_ from buildOuterPrunedInnerForest_source terminals]
    exact buildOuterInnerForest_height_parent terminals
  · rw [show out.source=_ from buildOuterPrunedInnerForest_source terminals]
    exact buildOuterInnerForest_leaf_zero terminals
  · rw [show out.source=_ from buildOuterPrunedInnerForest_source terminals]
    exact buildOuterInnerForest_parent_positive terminals

theorem buildOuterPrunedInnerForest_parent_positive :
    let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    ∀u v,out.result.forest.parent u=some v → 0<out.result.height v := by
  let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
  change ∀u v,out.result.forest.parent u=some v → 0<out.result.height v
  apply out.result.parent_height_positive
  apply out.flattened.parent_height_positive
  rw [show out.source=_ from buildOuterPrunedInnerForest_source terminals]
  exact buildOuterInnerForest_parent_positive terminals

theorem buildOuterPrunedInnerForest_leaf_zero (u : Fin parts.size) :
    let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    out.result.height (out.result.terminalLeaf u)=0 := by
  let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
  change out.result.height (out.result.terminalLeaf u)=0
  rw [out.result.height_eq]
  change out.source.index.height (out.result.embed (out.result.terminalLeaf u))=0
  rw [out.result.embed_terminalLeaf]
  rw [show out.source=_ from buildOuterPrunedInnerForest_source terminals]
  exact buildOuterInnerForest_leaf_zero terminals u

theorem buildOuterPrunedInnerForest_strict_threshold (u v : Fin parts.size) (W : ℝ) (hW : 0<W) :
    let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(W : WithTop ℝ) ↔
      Relation.EqvGen (strictWeightedRecordEdge out.source.records W) u v := by
  let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
  change forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(W : WithTop ℝ) ↔ _
  rw [OuterPrunedInnerForest.bottleneck p index parts terminals.trees out u v]
  rw [show out.source=_ from buildOuterPrunedInnerForest_source terminals]
  exact buildOuterInnerForest_strict_threshold terminals u v W hW

theorem buildOuterPrunedInnerForest_threshold (u v : Fin parts.size) (W : ℝ) (hW : 0≤W) :
    let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v≤(W : WithTop ℝ) ↔
      Relation.ReflTransGen (symmetricThresholdRecordEdge out.source.records W) u v := by
  let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
  change forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v≤(W : WithTop ℝ) ↔ _
  rw [OuterPrunedInnerForest.bottleneck p index parts terminals.trees out u v]
  rw [show out.source=_ from buildOuterPrunedInnerForest_source terminals]
  exact buildOuterInnerForest_threshold terminals u v W hW

end SSSP.Outer
