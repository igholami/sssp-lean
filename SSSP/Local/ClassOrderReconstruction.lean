import SSSP.Local.WindowClassifiedEvents
import SSSP.Primitives.StoredBucketOrder
import SSSP.Primitives.KruskalThresholdCorrectness
import SSSP.Primitives.KruskalRecordConnectivity

/-! Reconstruction in integer class order, without comparison sorting arbitrary
real event weights. Class-boundary semantics use the original upper threshold. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def copyRoundedClassRecords {grid : DoublingGrid} {n : ℕ} :
    List (ClassifiedJoinRecord grid n) → Comp (List (WeightedMergeRecord n))
  | [] =>Comp.pure []
  | e::rest =>
    Comp.bind (Comp.emit .arrayRead e.original.1) fun src =>
    Comp.bind (Comp.emit .arrayRead e.original.2.1) fun dst =>
    Comp.bind (Comp.emit .arrayRead e.lower) fun lower =>
    Comp.bind (Comp.emitN .arrayWrite 3 (src,dst,lower)) fun record =>
    Comp.bind (copyRoundedClassRecords rest) fun tail =>
      Comp.emit .arrayWrite (record::tail)

@[simp] theorem copyRoundedClassRecords_val {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) :
    (copyRoundedClassRecords events).val=events.map ClassifiedJoinRecord.rounded := by
  induction events with
  | nil =>rfl
  | cons e rest ih =>simp only [copyRoundedClassRecords,Comp.bind_val',Comp.emit_val,
      Comp.emitN_val,ih,List.map_cons,ClassifiedJoinRecord.rounded]

@[simp] theorem copyRoundedClassRecords_cost {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) :
    (copyRoundedClassRecords events).cost=7*events.length := by
  induction events with
  | nil =>rfl
  | cons e rest ih =>simp only [copyRoundedClassRecords,Comp.bind_cost',Comp.emit_cost,
      Comp.emitN_cost,Comp.emit_val,Comp.emitN_val,ih,List.length_cons];omega

def strictThresholdRecordEdge {n : ℕ} (records : List (WeightedMergeRecord n)) (t : ℝ)
    (u v : Fin n) : Prop := ∃w,(u,v,w)∈records ∧w < t

private theorem base_le_of_class_le (grid : DoublingGrid) (i j : Fin grid.len) (h : i ≤ j) :
    grid.base i ≤ grid.base j := by
  by_cases he : i=j
  · rw [he]
  · have hl : i.val < j.val :=by
      have hv : i.val≠j.val :=fun hh =>he (Fin.ext hh)
      exact Nat.lt_of_le_of_ne h hv
    have hh:=grid.base_strictMono hl
    have hp:=grid.base_pos i
    linarith

private theorem rounded_class_records_sorted {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n))
    (hs : events.Pairwise (fun a b =>a.classID ≤ b.classID)) :
    (events.map ClassifiedJoinRecord.rounded).Pairwise (fun a b =>a.2.2 ≤ b.2.2) := by
  rw [List.pairwise_map]
  apply hs.imp
  intro a b h
  change a.lower ≤ b.lower
  rw [a.lower_eq,b.lower_eq]
  exact base_le_of_class_le grid _ _ h

theorem rounded_class_threshold {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) (i : Fin grid.len) :
    thresholdRecordEdge (events.map ClassifiedJoinRecord.rounded) (grid.base i)=
      strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (2*grid.base i) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨w,hm,hw⟩
    obtain ⟨e,he,heq⟩:=List.mem_map.mp hm
    have hs : e.original.1=u :=congrArg Prod.fst heq
    have hd : e.original.2.1=v :=congrArg (fun r : WeightedMergeRecord n =>r.2.1) heq
    have hh : e.lower=w :=congrArg (fun r : WeightedMergeRecord n =>r.2.2) heq
    refine ⟨e.original.2.2,List.mem_map.mpr ⟨e,he,?_⟩,(e.class_boundary i).mp (hh.trans_le hw)⟩
    exact Prod.ext hs (Prod.ext hd rfl)
  · rintro ⟨w,hm,hw⟩
    obtain ⟨e,he,heq⟩:=List.mem_map.mp hm
    have hs : e.original.1=u :=congrArg Prod.fst heq
    have hd : e.original.2.1=v :=congrArg (fun r : WeightedMergeRecord n =>r.2.1) heq
    have hh : e.original.2.2=w :=congrArg (fun r : WeightedMergeRecord n =>r.2.2) heq
    refine ⟨e.lower,List.mem_map.mpr ⟨e,he,?_⟩,(e.class_boundary i).mpr (hh.trans_lt hw)⟩
    exact Prod.ext hs (Prod.ext hd rfl)

structure ClassedJoinForest {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) where
  ordered : List (ClassifiedJoinRecord grid n)
  ordered_perm : ordered.Perm source
  class_order : ordered.Pairwise (fun a b =>a.classID ≤ b.classID)
  records : List (WeightedMergeRecord n)
  records_eq : records=ordered.map ClassifiedJoinRecord.rounded
  index : KruskalMergeIndex n (n+records.length)
  threshold : ∀i : Fin grid.len,∀u v,
    (index.query u v).val ≤ (grid.base i : WithTop ℝ) ↔
      Relation.EqvGen (strictThresholdRecordEdge (source.map ClassifiedJoinRecord.original) (2*grid.base i)) u v

noncomputable def buildClassedJoinForest {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) : Comp (ClassedJoinForest source) := by
  let ordered:=storedBucketOrder ClassifiedJoinRecord.classID source
  let records:=copyRoundedClassRecords ordered.val
  let leaves:=buildEnumeratedKruskalLeaves records.val
  let events:=enumerateKruskalEvents records.val
  have hfloor : ∀e∈events.val,∀r,(leaves.val r).val < e.node.val :=by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor records.val
  let index:=buildKruskalMergeIndex leaves.val events.val (enumerateKruskalEvents_order records.val) hfloor
  have hs:=storedBucketOrder_sorted ClassifiedJoinRecord.classID source
  have hp : ordered.val.Perm source :=storedBucketOrder_perm ClassifiedJoinRecord.classID source
  have hw : records.val.Pairwise (fun a b =>a.2.2 ≤ b.2.2) :=by
    rw [copyRoundedClassRecords_val]
    exact rounded_class_records_sorted ordered.val hs
  have hn : ∀r∈records.val,0 ≤ r.2.2 :=by
    intro r hr
    rw [copyRoundedClassRecords_val] at hr
    obtain ⟨e,he,heq⟩:=List.mem_map.mp hr
    rw [←heq]
    change 0 ≤ e.lower
    rw [e.lower_eq]
    exact (grid.base_pos e.classID).le
  have ht : ∀i : Fin grid.len,∀u v,
      (index.val.query u v).val ≤ (grid.base i : WithTop ℝ) ↔
      Relation.EqvGen (strictThresholdRecordEdge (source.map ClassifiedJoinRecord.original) (2*grid.base i)) u v :=by
    intro i u v
    have hq:=buildKruskalMergeIndex_threshold leaves.val (by
        rw [buildEnumeratedKruskalLeaves_val];exact enumeratedKruskalLeaf_injective records.val)
      events.val (enumerateKruskalEvents_order records.val)
      (enumerateKruskalEvents_weight_order records.val hw)
      (enumerateKruskalEvents_nonneg records.val hn) hfloor u v (grid.base i) (grid.base_pos i).le
    have he : (fun x y =>UFOp.union x y∈kruskalUnionOps
        (events.val.filter (fun e =>decide (e.weight ≤ grid.base i))))=
        strictThresholdRecordEdge (source.map ClassifiedJoinRecord.original) (2*grid.base i) :=by
      have hbase : thresholdRecordEdge records.val (grid.base i)=
          strictThresholdRecordEdge (source.map ClassifiedJoinRecord.original) (2*grid.base i) :=by
        rw [copyRoundedClassRecords_val,rounded_class_threshold]
        funext x y
        apply propext
        simp only [strictThresholdRecordEdge,(hp.map ClassifiedJoinRecord.original).mem_iff]
      funext x y
      exact propext ((enumerated_threshold_union_mem records.val (grid.base i) x y).trans (by rw [hbase]))
    exact hq.trans (by unfold ufEquiv;rw [he])
  exact {
    val := {
      ordered :=ordered.val
      ordered_perm :=hp
      class_order :=hs
      records :=records.val
      records_eq :=copyRoundedClassRecords_val ordered.val
      index :=index.val
      threshold :=ht }
    trace :=ordered.trace++records.trace++leaves.trace++events.trace++index.trace }

end SSSP.Local
