import SSSP.Outer.OuterInnerForest
import SSSP.Primitives.ForestHeightFlattening
import SSSP.Primitives.TerminalPrunedBottleneck
import SSSP.Primitives.TerminalForestPruningWitnesses

/-! Suppress actual equal-height parent chains, then retain only part leaves
and their branch vertices. All arrays come from the implemented passes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
  (trees : OuterBlockSelections D cert hmst)

structure OuterPrunedInnerForest where
  source : OuterInnerForest p index parts trees
  flattened : HeightFlattenedForest source.index.forest source.index.leaf source.index.height
  result : TerminalForestPruning.TerminalPrunedForest flattened.rewired.forest source.index.leaf source.index.height

noncomputable def pruneOuterInnerForest (source : OuterInnerForest p index parts trees) :
    Comp (OuterPrunedInnerForest p index parts trees) :=
  Comp.bind (flattenForestHeights source.index.forest source.index.leaf source.index.height) fun flat =>
    Comp.bind (TerminalForestPruning.buildTerminalPrunedForest flat.rewired.forest source.index.leaf source.index.height)
      fun result => Comp.pure ⟨source,flat,result⟩

noncomputable def buildOuterPrunedInnerForest : Comp (OuterPrunedInnerForest p index parts trees) :=
  Comp.bind (buildOuterInnerForest p index parts trees) (pruneOuterInnerForest p index parts trees)

 theorem pruneOuterInnerForest_cost (source : OuterInnerForest p index parts trees) :
    (pruneOuterInnerForest p index parts trees source).cost ≤
      171*parts.size+167*source.records.length+5 := by
  have hf := flattenForestHeights_cost source.index.forest source.index.leaf source.index.height
  have hp := TerminalForestPruning.buildTerminalPrunedForest_cost
    (flattenForestHeights source.index.forest source.index.leaf source.index.height).val.rewired.forest
    source.index.leaf source.index.height
  simp only [pruneOuterInnerForest,Comp.bind_cost',Comp.pure_cost]
  omega

 theorem OuterPrunedInnerForest.bottleneck (out : OuterPrunedInnerForest p index parts trees)
    (u v : Fin parts.size) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v =
      forestBottleneckValue out.source.index.forest out.source.index.height out.source.index.leaf u v := by
  rw [out.result.bottleneck,out.flattened.bottleneck]

 theorem OuterPrunedInnerForest.sameComponent (out : OuterPrunedInnerForest p index parts trees)
    (u v : Fin parts.size) :
    out.result.forest.sameComponent (out.result.terminalLeaf u) (out.result.terminalLeaf v) ↔
      out.source.index.forest.sameComponent (out.source.index.leaf u) (out.source.index.leaf v) := by
  rw [←out.flattened.sameComponent]
  have h := out.result.lca_raw u v
  rw [←not_iff_not]
  rw [←out.result.forest.lca_eq_none_iff,←out.flattened.rewired.forest.lca_eq_none_iff]
  rw [←h,Option.map_eq_none_iff]

 theorem OuterPrunedInnerForest.terminal_descendant (out : OuterPrunedInnerForest p index parts trees)
    (v : Fin out.result.size) : ∃t,out.result.forest.IsAncestor v (out.result.terminalLeaf t) :=
  out.result.terminal_descendant v

end SSSP.Outer
