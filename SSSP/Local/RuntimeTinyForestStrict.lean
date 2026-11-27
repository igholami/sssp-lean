import SSSP.Local.RuntimeTinyForestSemantics
import SSSP.Local.HeightFlattenedForestOrder

/-! Strict thresholds and strict stored parent heights for the actual tiny
forest, after equal-height suppression and terminal pruning. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
namespace RuntimeTinyJoinForest
variable (out : RuntimeTinyJoinForest p prelude) (representative : RuntimeTinyRepresentativeArray p prelude)

include representative in
 theorem strict_threshold (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (W : ℝ) (hW : 0<W) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(W : WithTop ℝ) ↔
      Relation.EqvGen (strictWeightedRecordEdge out.source.records W) u v := by
  rw [out.bottleneck]
  exact out.raw.grouped_strict_threshold representative.val
    (RuntimeTinyJoinEvents.group_order p prelude representative out.source)
    (RuntimeTinyJoinEvents.group_stable p prelude representative out.source)
    (RuntimeTinyJoinEvents.records_nonnegative p prelude out.source) u v W hW

include representative in
 theorem height_parent_strict (u parent : Fin out.result.size)
    (hp : out.result.forest.parent u=some parent) : out.result.height u<out.result.height parent :=
  out.result.flattened_height_parent_lt (out.raw_height_parent representative)
    out.raw.leaf_height_zero out.raw_parent_positive u parent hp

end RuntimeTinyJoinForest
end SSSP.Local
