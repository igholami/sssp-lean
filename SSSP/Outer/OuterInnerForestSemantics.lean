import SSSP.Outer.OuterInnerGroupedSemantics
import SSSP.Primitives.KruskalPositiveParents
import SSSP.Primitives.KruskalMergeLeaves

/-! Height and threshold correctness of the actual computed inner forest. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)
attribute [local irreducible] buildOuterInnerStream storedBucketOrder copyOuterInnerRounded
  buildEnumeratedKruskalLeaves enumerateKruskalEvents

theorem buildOuterInnerForest_leaf :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    out.index.leaf=enumeratedKruskalLeaf out.records := by
  dsimp only [buildOuterInnerForest]
  rw [buildKruskalMergeIndex_leaf,buildEnumeratedKruskalLeaves_val]

theorem buildOuterInnerForest_height :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    out.index.height=(buildKruskalMerges (enumeratedKruskalLeaf out.records)
      (enumerateKruskalEvents out.records).val).val.height := by
  dsimp only [buildOuterInnerForest]
  rw [buildKruskalMergeIndex_height,buildEnumeratedKruskalLeaves_val]

theorem buildOuterInnerForest_parent :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    out.index.forest.parent=(buildKruskalMerges (enumeratedKruskalLeaf out.records)
      (enumerateKruskalEvents out.records).val).val.parent := by
  dsimp only [buildOuterInnerForest]
  rw [buildKruskalMergeIndex_parent,buildEnumeratedKruskalLeaves_val]

theorem buildOuterInnerForest_height_parent :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    ∀u v,out.index.forest.parent u=some v → out.index.height u≤out.index.height v := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  change ∀u v,out.index.forest.parent u=some v → out.index.height u≤out.index.height v
  intro u v hp
  rw [show out.index.forest.parent=_ from buildOuterInnerForest_parent terminals] at hp
  rw [show out.index.height=_ from buildOuterInnerForest_height terminals]
  exact enumeratedKruskalMerges_grouped_heights_monotone terminals.partition.part out.records
    (OuterInnerForest.records_grouped_order terminals out)
    (OuterInnerForest.records_group_stable terminals out)
    (fun r hr => le_of_lt (OuterInnerForest.records_positive terminals out r hr)) u v hp

theorem buildOuterInnerForest_threshold (u v : Fin parts.size) (W : ℝ) (hW : 0≤W) :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    forestBottleneckValue out.index.forest out.index.height out.index.leaf u v≤(W : WithTop ℝ) ↔
      Relation.ReflTransGen (symmetricThresholdRecordEdge out.records W) u v := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  change forestBottleneckValue out.index.forest out.index.height out.index.leaf u v ≤ (W : WithTop ℝ) ↔ _
  rw [show out.index.height=_ from buildOuterInnerForest_height terminals,
    show out.index.leaf=_ from buildOuterInnerForest_leaf terminals]
  exact enumeratedKruskalMerges_grouped_threshold terminals.partition.part out.records
    (OuterInnerForest.records_grouped_order terminals out)
    (OuterInnerForest.records_group_stable terminals out)
    (fun r hr => le_of_lt (OuterInnerForest.records_positive terminals out r hr))
    out.index.forest (buildOuterInnerForest_parent terminals) u v W hW

theorem buildOuterInnerForest_strict_threshold (u v : Fin parts.size) (W : ℝ) (hW : 0<W) :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    forestBottleneckValue out.index.forest out.index.height out.index.leaf u v<(W : WithTop ℝ) ↔
      Relation.EqvGen (strictWeightedRecordEdge out.records W) u v := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  change forestBottleneckValue out.index.forest out.index.height out.index.leaf u v < (W : WithTop ℝ) ↔ _
  rw [show out.index.height=_ from buildOuterInnerForest_height terminals,
    show out.index.leaf=_ from buildOuterInnerForest_leaf terminals]
  exact enumeratedKruskalMerges_grouped_strict_threshold terminals.partition.part out.records
    (OuterInnerForest.records_grouped_order terminals out)
    (OuterInnerForest.records_group_stable terminals out)
    (fun r hr => le_of_lt (OuterInnerForest.records_positive terminals out r hr))
    out.index.forest (buildOuterInnerForest_parent terminals) u v W hW

theorem buildOuterInnerForest_leaf_zero (u : Fin parts.size) :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    out.index.height (out.index.leaf u)=0 := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  change out.index.height (out.index.leaf u)=0
  rw [show out.index.height=_ from buildOuterInnerForest_height terminals,
    show out.index.leaf=_ from buildOuterInnerForest_leaf terminals]
  rcases buildKruskalMerges_height_origin_node (enumeratedKruskalLeaf out.records)
    (enumerateKruskalEvents out.records).val (enumeratedKruskalLeaf out.records u) with h|⟨e,he,hn,hh⟩
  · exact h
  · have hf := enumerateKruskalEvents_leaf_floor out.records e he u
    rw [hn] at hf
    exact False.elim ((lt_irrefl _) hf)

theorem buildOuterInnerForest_parent_positive :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    ∀u v,out.index.forest.parent u=some v → 0<out.index.height v := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  change ∀u v,out.index.forest.parent u=some v → 0<out.index.height v
  intro u v hp
  rw [show out.index.forest.parent=_ from buildOuterInnerForest_parent terminals] at hp
  rw [show out.index.height=_ from buildOuterInnerForest_height terminals]
  apply buildKruskalMerges_parent_height_pos _ _ _ u v hp
  intro e he
  have hr : (e.src,e.dst,e.weight)∈
      (enumerateKruskalEvents out.records).val.map (fun e => (e.src,e.dst,e.weight)) :=
    List.mem_map.mpr ⟨e,he,rfl⟩
  rw [enumerateKruskalEvents_records] at hr
  exact OuterInnerForest.records_positive terminals out _ hr

end SSSP.Outer
