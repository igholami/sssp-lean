import SSSP.Local.RuntimeMiddleJoinForest
import SSSP.Local.GroupedSortedRecordForest
import SSSP.Local.HeightFlattenedForestOrder

/-! Correctness of actual middle reconstruction on contracted tiny IDs. Integer
classes are used only for ordering; retained real grid heights give exact
rounded-record thresholds and strict parent increases after suppression. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] runtimeSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n} {representative : RuntimeTinyRepresentativeArray p prelude}
namespace RuntimeMiddleJoinForest
variable (out : RuntimeMiddleJoinForest p prelude hlarge representative)

 theorem records_order : out.records.Pairwise (fun a b =>
    computed.prepared.partition.stateBlock a.1=computed.prepared.partition.stateBlock b.1 →a.2.2≤b.2.2) := by
  rw [out.records_eq]
  exact runtimeMiddleRounded_group_order p prelude out.ordered out.class_order

 theorem records_stable (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size)
    (hr : record∈out.records) :
    computed.prepared.partition.stateBlock record.1=computed.prepared.partition.stateBlock record.2.1 := by
  rw [out.records_eq] at hr
  exact runtimeMiddleRounded_group_stable p prelude out.ordered record hr

 theorem records_positive (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size)
    (hr : record∈out.records) : 0<record.2.2 := by
  rw [out.records_eq] at hr
  exact runtimeMiddleRounded_positive p prelude out.ordered record hr

 theorem raw_height_parent
    (u parent : Fin (computed.prepared.packing.arrays.inverse.size+out.records.length))
    (hp : out.raw.forest.parent u=some parent) : out.raw.merges.height u≤out.raw.merges.height parent :=
  out.raw.grouped_height_parent computed.prepared.partition.stateBlock out.records_order out.records_stable
    (fun r hr =>(out.records_positive r hr).le) u parent hp

 theorem raw_terminal_leaf (s : Fin computed.prepared.packing.arrays.inverse.size)
    (u : Fin (computed.prepared.packing.arrays.inverse.size+out.records.length)) :
    out.raw.forest.parent u≠some (out.terminal s) := by
  rw [out.terminal_eq]
  exact out.raw.leaf_is_leaf (representative.val s) u

 theorem raw_terminal_zero (s : Fin computed.prepared.packing.arrays.inverse.size) :
    out.raw.merges.height (out.terminal s)=0 := by
  rw [out.terminal_eq]
  exact out.raw.leaf_height_zero _

 theorem height_parent (u parent : Fin out.result.size)
    (hp : out.result.forest.parent u=some parent) : out.result.height u≤out.result.height parent :=
  out.result.height_parent (out.flattened.height_parent out.raw_height_parent) u parent hp

 theorem height_parent_strict (u parent : Fin out.result.size)
    (hp : out.result.forest.parent u=some parent) : out.result.height u<out.result.height parent :=
  out.result.flattened_height_parent_lt out.raw_height_parent out.raw_terminal_zero
    (out.raw.parent_height_positive out.records_positive) u parent hp

 theorem terminal_leaf (s : Fin computed.prepared.packing.arrays.inverse.size)
    (u : Fin out.result.size) : out.result.forest.parent u≠some (out.result.terminalLeaf s) :=
  out.result.terminal_is_leaf (out.flattened.terminal_leaf_preserved out.raw_terminal_leaf) s u

 theorem terminal_eq_iff (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    out.result.terminalLeaf u=out.result.terminalLeaf v ↔representative.val u=representative.val v := by
  constructor
  · intro he
    apply enumeratedKruskalLeaf_injective out.records
    have hh := congrArg out.result.embed he
    rw [out.result.embed_terminalLeaf,out.result.embed_terminalLeaf,out.terminal_eq,out.terminal_eq] at hh
    exact hh
  · intro he
    apply out.result.embed_injective
    rw [out.result.embed_terminalLeaf,out.result.embed_terminalLeaf,out.terminal_eq,out.terminal_eq,he]

 theorem bottleneck (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v=
      forestBottleneckValue out.raw.forest out.raw.merges.height (enumeratedKruskalLeaf out.records)
        (representative.val u) (representative.val v) := by
  rw [out.result.bottleneck,out.flattened.bottleneck]
  have ht : out.terminal=(fun v =>enumeratedKruskalLeaf out.records (representative.val v)) :=funext out.terminal_eq
  rw [ht]
  rfl

 theorem threshold (u v : Fin computed.prepared.packing.arrays.inverse.size) (W : ℝ) (hW : 0≤W) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v≤(W : WithTop ℝ) ↔
      Relation.ReflTransGen (symmetricThresholdRecordEdge out.records W) (representative.val u) (representative.val v) := by
  rw [out.bottleneck]
  exact out.raw.grouped_threshold computed.prepared.partition.stateBlock out.records_order out.records_stable
    (fun r hr =>(out.records_positive r hr).le) _ _ W hW

 theorem strict_threshold (u v : Fin computed.prepared.packing.arrays.inverse.size) (W : ℝ) (hW : 0<W) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(W : WithTop ℝ) ↔
      Relation.EqvGen (strictWeightedRecordEdge out.records W) (representative.val u) (representative.val v) := by
  rw [out.bottleneck]
  exact out.raw.grouped_strict_threshold computed.prepared.partition.stateBlock out.records_order out.records_stable
    (fun r hr =>(out.records_positive r hr).le) _ _ W hW

 theorem terminal_descendant (u : Fin out.result.size) :
    ∃v,out.result.forest.IsAncestor u (out.result.terminalLeaf v) :=out.result.terminal_descendant u

 theorem size_le : out.result.size≤2*computed.prepared.packing.arrays.inverse.size :=out.result.size_le

end RuntimeMiddleJoinForest
end SSSP.Local
