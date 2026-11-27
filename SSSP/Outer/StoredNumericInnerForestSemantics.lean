import SSSP.Outer.StoredNumericInnerGroupedSemantics
import SSSP.Outer.StoredNumericPrunedInnerForest
import SSSP.Local.HeightFlattenedForestOrder

/-! Grouped correctness applies directly to the actual numeric reconstruction,
equal-height suppression and terminal-pruning passes. -/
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
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

namespace StoredNumericInnerForest
variable (out : StoredNumericInnerForest prelude parts)
 theorem height_parent (u p : Fin (parts.components.size+out.records.length)) (hp : out.raw.forest.parent u=some p) :
    out.raw.merges.height u≤out.raw.merges.height p :=
  out.raw.grouped_height_parent parts.partBlock out.records_grouped_order out.records_group_stable
    (fun r hr =>(out.records_positive r hr).le) u p hp
 theorem strict_threshold (u v : Fin parts.components.size) (W : ℝ) (hW : 0<W) :
    forestBottleneckValue out.raw.forest out.raw.merges.height (enumeratedKruskalLeaf out.records) u v<(W : WithTop ℝ) ↔
      Relation.EqvGen (strictWeightedRecordEdge out.records W) u v :=
  out.raw.grouped_strict_threshold parts.partBlock out.records_grouped_order out.records_group_stable
    (fun r hr =>(out.records_positive r hr).le) u v W hW
 theorem threshold (u v : Fin parts.components.size) (W : ℝ) (hW : 0≤W) :
    forestBottleneckValue out.raw.forest out.raw.merges.height (enumeratedKruskalLeaf out.records) u v≤(W : WithTop ℝ) ↔
      Relation.ReflTransGen (symmetricThresholdRecordEdge out.records W) u v :=
  out.raw.grouped_threshold parts.partBlock out.records_grouped_order out.records_group_stable
    (fun r hr =>(out.records_positive r hr).le) u v W hW
end StoredNumericInnerForest

namespace StoredNumericPrunedInnerForest
variable (out : StoredNumericPrunedInnerForest prelude parts)
 theorem parent_strict (u p : Fin out.result.size) (hp : out.result.forest.parent u=some p) :
    out.result.height u<out.result.height p := by
  apply out.result.flattened_height_parent_lt
  · exact out.source.height_parent
  · exact out.source.raw.leaf_height_zero
  · exact out.source.raw.parent_height_positive out.source.records_positive
  · exact hp
 theorem parent_positive (u p : Fin out.result.size) (hp : out.result.forest.parent u=some p) :
    0<out.result.height p := by
  apply out.result.parent_height_positive
  · apply out.flattened.parent_height_positive
    exact out.source.raw.parent_height_positive out.source.records_positive
  · exact hp
 theorem leaf_zero (u : Fin parts.components.size) : out.result.height (out.result.terminalLeaf u)=0 := by
  rw [out.result.height_eq]
  change out.source.raw.merges.height (out.result.embed (out.result.terminalLeaf u))=0
  rw [out.result.embed_terminalLeaf]
  exact out.source.raw.leaf_height_zero u
 theorem strict_threshold (u v : Fin parts.components.size) (W : ℝ) (hW : 0<W) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(W : WithTop ℝ) ↔
      Relation.EqvGen (strictWeightedRecordEdge out.source.records W) u v := by
  rw [out.bottleneck]
  exact out.source.strict_threshold u v W hW
 theorem threshold (u v : Fin parts.components.size) (W : ℝ) (hW : 0≤W) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v≤(W : WithTop ℝ) ↔
      Relation.ReflTransGen (symmetricThresholdRecordEdge out.source.records W) u v := by
  rw [out.bottleneck]
  exact out.source.threshold u v W hW
end StoredNumericPrunedInnerForest
end SSSP.Outer
