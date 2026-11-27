import SSSP.Outer.StoredNumericInnerForest
import SSSP.Primitives.ForestHeightFlattening
import SSSP.Primitives.TerminalPrunedBottleneck
import SSSP.Primitives.TerminalForestPruningWitnesses

/-! Actual equal-height suppression and terminal/branch pruning of the numeric
inner forest. No semantic block enumeration occurs in these passes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

structure StoredNumericPrunedInnerForest where
  source : StoredNumericInnerForest prelude parts
  flattened : HeightFlattenedForest source.raw.forest (enumeratedKruskalLeaf source.records) source.raw.merges.height
  result : TerminalForestPruning.TerminalPrunedForest flattened.rewired.forest
    (enumeratedKruskalLeaf source.records) source.raw.merges.height

noncomputable def pruneStoredNumericInnerForest (source : StoredNumericInnerForest prelude parts) :
    Comp (StoredNumericPrunedInnerForest prelude parts) :=
  Comp.bind (flattenForestHeights source.raw.forest (enumeratedKruskalLeaf source.records) source.raw.merges.height) fun flat =>
    Comp.bind (TerminalForestPruning.buildTerminalPrunedForest flat.rewired.forest
      (enumeratedKruskalLeaf source.records) source.raw.merges.height) fun result =>Comp.pure ⟨source,flat,result⟩

noncomputable def buildStoredNumericPrunedInnerForest : Comp (StoredNumericPrunedInnerForest prelude parts) :=
  Comp.bind (buildStoredNumericInnerForest prelude parts) (pruneStoredNumericInnerForest prelude parts)

 theorem pruneStoredNumericInnerForest_cost (source : StoredNumericInnerForest prelude parts) :
    (pruneStoredNumericInnerForest prelude parts source).cost≤
      171*parts.components.size+167*source.records.length+5 := by
  have hf := flattenForestHeights_cost source.raw.forest (enumeratedKruskalLeaf source.records) source.raw.merges.height
  have hp := TerminalForestPruning.buildTerminalPrunedForest_cost
    (flattenForestHeights source.raw.forest (enumeratedKruskalLeaf source.records) source.raw.merges.height).val.rewired.forest
    (enumeratedKruskalLeaf source.records) source.raw.merges.height
  simp only [pruneStoredNumericInnerForest,Comp.bind_cost',Comp.pure_cost]
  omega

 theorem StoredNumericPrunedInnerForest.bottleneck (out : StoredNumericPrunedInnerForest prelude parts)
    (u v : Fin parts.components.size) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v=
      forestBottleneckValue out.source.raw.forest out.source.raw.merges.height
        (enumeratedKruskalLeaf out.source.records) u v := by
  rw [out.result.bottleneck,out.flattened.bottleneck]

end SSSP.Outer
