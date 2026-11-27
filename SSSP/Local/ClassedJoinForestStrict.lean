import SSSP.Local.ClassedRecordedJoinForest
import SSSP.Primitives.KruskalEnumeratedGroups

/-! Strict class boundaries for the actual integer-bucket reconstruction.
The constructor need not sort arbitrary reals, and the statement concerns the
returned index and the original event weights. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem buildClassedJoinForest_strict_boundary {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) (i : Fin grid.len) (u v : Fin n) :
    ((buildClassedJoinForest source).val.index.query u v).val<(grid.base i : WithTop ℝ) ↔
      Relation.EqvGen (strictThresholdRecordEdge (source.map ClassifiedJoinRecord.original) (grid.base i)) u v := by
  let ordered := storedBucketOrder ClassifiedJoinRecord.classID source
  let records := copyRoundedClassRecords ordered.val
  let leaves := buildEnumeratedKruskalLeaves records.val
  let events := enumerateKruskalEvents records.val
  have hfloor : ∀e∈events.val,∀r,(leaves.val r).val<e.node.val := by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor records.val
  let index := buildKruskalMergeIndex leaves.val events.val (enumerateKruskalEvents_order records.val) hfloor
  have hs : records.val.Pairwise (fun a b => a.2.2≤b.2.2) := by
    rw [copyRoundedClassRecords_val]
    exact classifiedRoundedRecords_sorted ordered.val (storedBucketOrder_sorted ClassifiedJoinRecord.classID source)
  have hn : ∀r∈records.val,0≤r.2.2 := by
    intro r hr
    rw [copyRoundedClassRecords_val] at hr
    obtain ⟨event,he,rfl⟩ := List.mem_map.mp hr
    change 0≤event.lower
    rw [event.lower_eq]
    exact (grid.base_pos _).le
  have hgroup : records.val.Pairwise (fun a b => (fun _ : Fin n => ()) a.1=() → a.2.2≤b.2.2) :=
    hs.imp (fun h _ => h)
  have ht := enumeratedKruskalMerges_grouped_strict_threshold (fun _ : Fin n => ()) records.val hgroup
    (fun _ _ => rfl) hn index.val.forest
    (by rw [buildKruskalMergeIndex_parent,buildEnumeratedKruskalLeaves_val]) u v (grid.base i) (grid.base_pos i)
  have hperm : ordered.val.Perm source := storedBucketOrder_perm ClassifiedJoinRecord.classID source
  have he : strictWeightedRecordEdge records.val (grid.base i)=
      strictThresholdRecordEdge (source.map ClassifiedJoinRecord.original) (grid.base i) := by
    change strictThresholdRecordEdge records.val (grid.base i)=_
    rw [copyRoundedClassRecords_val,strict_rounded_class_threshold]
    funext a b
    apply propext
    simp only [strictThresholdRecordEdge,
      (hperm.map ClassifiedJoinRecord.original).mem_iff]
  rw [he] at ht
  change (index.val.query u v).val<(grid.base i : WithTop ℝ) ↔ _
  have hleaves : leaves.val=enumeratedKruskalLeaf records.val := buildEnumeratedKruskalLeaves_val records.val
  have hquery : (index.val.query u v).val =
      forestBottleneckValue index.val.forest
        (buildKruskalMerges (enumeratedKruskalLeaf records.val) (enumerateKruskalEvents records.val).val).val.height
        (enumeratedKruskalLeaf records.val) u v := by
    rw [KruskalMergeIndex.query_val]
    have hl : index.val.leaf=leaves.val :=
      buildKruskalMergeIndex_leaf leaves.val events.val (enumerateKruskalEvents_order records.val) hfloor
    have hh : index.val.height=(buildKruskalMerges leaves.val events.val).val.height :=
      buildKruskalMergeIndex_height leaves.val events.val (enumerateKruskalEvents_order records.val) hfloor
    rw [hl,hh,hleaves]
    rfl
  rw [hquery]
  exact ht

end SSSP.Local
