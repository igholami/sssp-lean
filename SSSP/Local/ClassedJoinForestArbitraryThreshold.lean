import SSSP.Local.ClassedJoinForestShape

/-! Arbitrary positive query thresholds have sound original-weight paths at
the doubled threshold, using the actual copied rounded records. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem buildClassedJoinForest_strict_original_sound {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) (W : ℝ) (hW : 0<W) (u v : Fin n)
    (hquery : ((buildClassedJoinForest source).val.index.query u v).val<(W : WithTop ℝ)) :
    Relation.EqvGen (strictWeightedRecordEdge (source.map ClassifiedJoinRecord.original) (2*W)) u v := by
  let out := (buildClassedJoinForest source).val
  have hsorted : out.records.Pairwise (fun a b => a.2.2≤b.2.2) := by
    rw [out.records_eq]
    exact classifiedRoundedRecords_sorted out.ordered out.class_order
  have hthreshold := enumeratedKruskalMerges_grouped_strict_threshold (fun _ : Fin n => ())
    out.records (hsorted.imp (fun h _ => h)) (fun _ _ => rfl)
    (fun r hr => (ClassedJoinForest.records_positive source out r hr).le)
    out.index.forest (buildClassedJoinForest_parent source) u v W hW
  have hvalue : (out.index.query u v).val=
      forestBottleneckValue out.index.forest
        (buildKruskalMerges (enumeratedKruskalLeaf out.records) (enumerateKruskalEvents out.records).val).val.height
        (enumeratedKruskalLeaf out.records) u v := by
    rw [KruskalMergeIndex.query_val]
    rw [show out.index.height=_ from buildClassedJoinForest_height source,
      show out.index.leaf=_ from buildClassedJoinForest_leaf source]
    rfl
  have hpath := hthreshold.mp (hvalue ▸ hquery)
  apply Relation.EqvGen.mono _ u v hpath
  intro a b hab
  obtain ⟨w,hr,hw⟩ := hab
  rw [out.records_eq] at hr
  obtain ⟨event,he,heq⟩ := List.mem_map.mp hr
  have hs : event.original.1=a := congrArg Prod.fst heq
  have ht : event.original.2.1=b := congrArg (fun r : WeightedMergeRecord n => r.2.1) heq
  have hweight : event.lower=w := congrArg (fun r : WeightedMergeRecord n => r.2.2) heq
  refine ⟨event.original.2.2,List.mem_map.mpr ⟨event,out.ordered_perm.mem_iff.mp he,?_⟩,?_⟩
  · exact Prod.ext hs (Prod.ext ht rfl)
  · have hl := hweight.trans_lt hw
    have hu := event.upper_lt
    linarith

end SSSP.Local
