import SSSP.Local.ClassedRecordedJoinForest
import SSSP.Primitives.KruskalEnumeratedGroups
import SSSP.Primitives.KruskalPositiveParents
import SSSP.Primitives.KruskalMergeLeaves
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {grid : DoublingGrid} {n : ℕ} (source : List (ClassifiedJoinRecord grid n))
attribute [local irreducible] storedBucketOrder copyRoundedClassRecords
  buildEnumeratedKruskalLeaves enumerateKruskalEvents
theorem buildClassedJoinForest_leaf :
    let out := (buildClassedJoinForest source).val
    out.index.leaf=enumeratedKruskalLeaf out.records := by
  dsimp only [buildClassedJoinForest]
  rw [buildKruskalMergeIndex_leaf,buildEnumeratedKruskalLeaves_val]

theorem buildClassedJoinForest_height :
    let out := (buildClassedJoinForest source).val
    out.index.height=(buildKruskalMerges (enumeratedKruskalLeaf out.records)
      (enumerateKruskalEvents out.records).val).val.height := by
  dsimp only [buildClassedJoinForest]
  rw [buildKruskalMergeIndex_height,buildEnumeratedKruskalLeaves_val]

theorem buildClassedJoinForest_parent :
    let out := (buildClassedJoinForest source).val
    out.index.forest.parent=(buildKruskalMerges (enumeratedKruskalLeaf out.records)
      (enumerateKruskalEvents out.records).val).val.parent := by
  dsimp only [buildClassedJoinForest]
  rw [buildKruskalMergeIndex_parent,buildEnumeratedKruskalLeaves_val]


theorem buildClassedJoinForest_leaf_injective :
    Function.Injective (buildClassedJoinForest source).val.index.leaf := by
  rw [buildClassedJoinForest_leaf]
  exact enumeratedKruskalLeaf_injective _

theorem buildClassedJoinForest_leaf_is_leaf (u : Fin n) :
    let out := (buildClassedJoinForest source).val
    ∀q,out.index.forest.parent q≠some (out.index.leaf u) := by
  let out := (buildClassedJoinForest source).val
  change ∀q,out.index.forest.parent q≠some (out.index.leaf u)
  rw [show out.index.forest.parent=_ from buildClassedJoinForest_parent source,
    show out.index.leaf=_ from buildClassedJoinForest_leaf source]
  exact buildKruskalMerges_leaf_noIncoming _ _ (enumerateKruskalEvents_leaf_floor out.records) u

theorem ClassedJoinForest.records_positive (out : ClassedJoinForest source) : ∀r∈out.records,0<r.2.2 := by
  intro r hr
  rw [out.records_eq] at hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  change 0<e.lower
  rw [e.lower_eq]
  exact grid.base_pos _

theorem buildClassedJoinForest_height_parent :
    let out := (buildClassedJoinForest source).val
    ∀u v,out.index.forest.parent u=some v → out.index.height u≤out.index.height v := by
  let out := (buildClassedJoinForest source).val
  change ∀u v,out.index.forest.parent u=some v → out.index.height u≤out.index.height v
  intro u v hp
  rw [show out.index.forest.parent=_ from buildClassedJoinForest_parent source] at hp
  rw [show out.index.height=_ from buildClassedJoinForest_height source]
  have hs : out.records.Pairwise (fun a b => a.2.2≤b.2.2) := by
    rw [out.records_eq]
    exact classifiedRoundedRecords_sorted out.ordered out.class_order
  exact enumeratedKruskalMerges_grouped_heights_monotone (fun _ : Fin n => ()) out.records
    (hs.imp (fun h _ => h)) (fun _ _ => rfl)
    (fun r hr => le_of_lt (ClassedJoinForest.records_positive source out r hr)) u v hp
theorem buildClassedJoinForest_leaf_zero (u : Fin n) :
    let out := (buildClassedJoinForest source).val
    out.index.height (out.index.leaf u)=0 := by
  let out := (buildClassedJoinForest source).val
  change out.index.height (out.index.leaf u)=0
  rw [show out.index.height=_ from buildClassedJoinForest_height source,
    show out.index.leaf=_ from buildClassedJoinForest_leaf source]
  rcases buildKruskalMerges_height_origin_node (enumeratedKruskalLeaf out.records)
    (enumerateKruskalEvents out.records).val (enumeratedKruskalLeaf out.records u) with h|⟨e,he,hn,hh⟩
  · exact h
  · have hf := enumerateKruskalEvents_leaf_floor out.records e he u
    rw [hn] at hf
    exact False.elim ((lt_irrefl _) hf)

theorem buildClassedJoinForest_parent_positive :
    let out := (buildClassedJoinForest source).val
    ∀u v,out.index.forest.parent u=some v → 0<out.index.height v := by
  let out := (buildClassedJoinForest source).val
  change ∀u v,out.index.forest.parent u=some v → 0<out.index.height v
  intro u v hp
  rw [show out.index.forest.parent=_ from buildClassedJoinForest_parent source] at hp
  rw [show out.index.height=_ from buildClassedJoinForest_height source]
  apply buildKruskalMerges_parent_height_pos _ _ _ u v hp
  intro e he
  have hr : (e.src,e.dst,e.weight)∈
      (enumerateKruskalEvents out.records).val.map (fun e => (e.src,e.dst,e.weight)) :=
    List.mem_map.mpr ⟨e,he,rfl⟩
  rw [enumerateKruskalEvents_records] at hr
  exact ClassedJoinForest.records_positive source out _ hr

end SSSP.Local
