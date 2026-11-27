import SSSP.Local.SortedRecordedJoinForest
import SSSP.Local.ClassOrderReconstruction

/-! Actual integer-class ordering followed by the sort-free recorded-forest
builder. Its reference records are the rounded stream; original weights are
related only by the proved strict class-boundary connectivity theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem classifiedRoundedRecords_sorted {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n))
    (hs : events.Pairwise (fun a b=>a.classID≤b.classID)) :
    (events.map ClassifiedJoinRecord.rounded).Pairwise (fun a b=>a.2.2≤b.2.2) :=by
  rw [List.pairwise_map]
  apply hs.imp
  intro a b hab
  change a.lower≤b.lower
  rw [a.lower_eq,b.lower_eq]
  by_cases he : a.classID=b.classID
  · rw [he]
  · have hv : a.classID.val≠b.classID.val :=fun h=>he (Fin.ext h)
    have hl : a.classID.val<b.classID.val :=Nat.lt_of_le_of_ne hab hv
    have hh:=grid.base_strictMono hl
    have hp:=grid.base_pos a.classID
    linarith

theorem ClassifiedJoinRecord.strict_boundary {grid : DoublingGrid} {n : ℕ}
    (event : ClassifiedJoinRecord grid n) (i : Fin grid.len) :
    event.lower<grid.base i ↔event.original.2.2<grid.base i :=by
  constructor
  · intro h
    have hid : event.classID.val < i.val :=by
      by_contra hn
      by_cases he : event.classID=i
      · rw [event.lower_eq,he] at h
        exact (lt_irrefl _) h
      · have hne : event.classID.val≠i.val :=fun hh=>he (Fin.ext hh)
        have hi : i.val<event.classID.val :=by omega
        have hgap:=grid.base_strictMono hi
        have hp:=grid.base_pos i
        rw [event.lower_eq] at h
        linarith
    have hgap:=grid.base_strictMono hid
    have hu:=event.upper_lt
    rw [event.lower_eq] at hu
    exact hu.trans_le hgap
  · exact fun h=>event.lower_le.trans_lt h

theorem strict_rounded_class_threshold {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) (i : Fin grid.len) :
    strictThresholdRecordEdge (events.map ClassifiedJoinRecord.rounded) (grid.base i)=
      strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (grid.base i) :=by
  funext u v
  apply propext
  constructor
  · rintro ⟨w,hm,hw⟩
    obtain ⟨event,he,heq⟩:=List.mem_map.mp hm
    have hs : event.original.1=u :=congrArg Prod.fst heq
    have hd : event.original.2.1=v :=congrArg (fun r : WeightedMergeRecord n=>r.2.1) heq
    have hh : event.lower=w :=congrArg (fun r : WeightedMergeRecord n=>r.2.2) heq
    refine ⟨event.original.2.2,List.mem_map.mpr ⟨event,he,?_⟩,(event.strict_boundary i).mp (hh.trans_lt hw)⟩
    exact Prod.ext hs (Prod.ext hd rfl)
  · rintro ⟨w,hm,hw⟩
    obtain ⟨event,he,heq⟩:=List.mem_map.mp hm
    have hs : event.original.1=u :=congrArg Prod.fst heq
    have hd : event.original.2.1=v :=congrArg (fun r : WeightedMergeRecord n=>r.2.1) heq
    have hh : event.original.2.2=w :=congrArg (fun r : WeightedMergeRecord n=>r.2.2) heq
    refine ⟨event.lower,List.mem_map.mpr ⟨event,he,?_⟩,(event.strict_boundary i).mpr (hh.trans_lt hw)⟩
    exact Prod.ext hs (Prod.ext hd rfl)

structure ClassedRecordedJoinForest {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) where
  ordered : List (ClassifiedJoinRecord grid n)
  ordered_perm : ordered.Perm events
  class_order : ordered.Pairwise (fun a b=>a.classID≤b.classID)
  records : List (LocalJoinRecord n)
  records_eq : records=ordered.map ClassifiedJoinRecord.rounded
  raw : SortedRecordForestData records

 theorem ClassedRecordedJoinForest.records_sorted {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events) :
    output.records.Pairwise (fun a b=>a.2.2≤b.2.2) :=by
  rw [output.records_eq]
  exact classifiedRoundedRecords_sorted output.ordered output.class_order

noncomputable def ClassedRecordedJoinForest.source {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events) : RecordedJoinForest n :=
  recordedJoinForestOfOrder (sortLocalJoinRecords_eq_self output.records output.records_sorted).symm output.raw

 theorem ClassedRecordedJoinForest.source_records {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events) :
    output.source.records=output.ordered.map ClassifiedJoinRecord.rounded :=
  (recordedJoinForestOfOrder_records _ _).trans output.records_eq

theorem ClassedRecordedJoinForest.records_nonnegative {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events) :
    ∀r∈output.source.records,0≤r.2.2 :=by
  intro r hr
  rw [output.source_records] at hr
  obtain ⟨event,he,rfl⟩:=List.mem_map.mp hr
  change 0≤event.lower
  rw [event.lower_eq]
  exact (grid.base_pos _).le

noncomputable def buildClassedRecordedJoinForest {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) : Comp (ClassedRecordedJoinForest events) :=by
  let ordered:=storedBucketOrder ClassifiedJoinRecord.classID events
  let records:=copyRoundedClassRecords ordered.val
  let stored:=buildSortedRecordForestData records.val
  exact {
    val:={
      ordered:=ordered.val
      ordered_perm:=storedBucketOrder_perm ClassifiedJoinRecord.classID events
      class_order:=storedBucketOrder_sorted ClassifiedJoinRecord.classID events
      records:=records.val
      records_eq:=copyRoundedClassRecords_val ordered.val
      raw:=stored.val }
    trace:=ordered.trace++records.trace++stored.trace }

 theorem buildClassedRecordedJoinForest_cost {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) (hn : 1≤n) :
    (buildClassedRecordedJoinForest events).cost≤
      2*grid.len+119*events.length+3*n*ufB1 n+40*n+1 :=by
  let ordered:=storedBucketOrder ClassifiedJoinRecord.classID events
  let records:=copyRoundedClassRecords ordered.val
  let stored:=buildSortedRecordForestData records.val
  have ho:=storedBucketOrder_cost ClassifiedJoinRecord.classID events
  have hc:=copyRoundedClassRecords_cost ordered.val
  have hf:=buildSortedRecordForestData_cost records.val hn
  have hl : ordered.val.length=events.length :=(storedBucketOrder_perm ClassifiedJoinRecord.classID events).length_eq
  have hrl : records.val.length=events.length :=by rw [copyRoundedClassRecords_val,List.length_map,hl]
  change ordered.cost=2*grid.len+6*events.length at ho
  change records.cost=7*ordered.val.length at hc
  rw [hl] at hc
  rw [hrl] at hf
  unfold buildClassedRecordedJoinForest
  simp only [Comp.cost,List.length_append]
  change ordered.cost+records.cost+stored.cost≤_
  change stored.cost≤_ at hf
  omega

 theorem ClassedRecordedJoinForest.boundary {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (i : Fin grid.len) (u v : Fin n) :
    forestBottleneckValue output.source.forest output.source.merges.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords output.source.records).val) u v≤(grid.base i : WithTop ℝ) ↔
      Relation.ReflTransGen (fun a b=>
        strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (2*grid.base i) a b ∨
        strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (2*grid.base i) b a) u v :=by
  have hn : ∀r∈output.source.records,0≤r.2.2 :=by
    intro r hr
    rw [output.source_records] at hr
    obtain ⟨event,he,rfl⟩:=List.mem_map.mp hr
    change 0≤event.lower
    rw [event.lower_eq]
    exact (grid.base_pos _).le
  rw [output.source.threshold hn u v (grid.base i) (grid.base_pos i).le]
  have hm : strictThresholdRecordEdge (output.ordered.map ClassifiedJoinRecord.original) (2*grid.base i)=
      strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (2*grid.base i) :=by
    funext a b
    apply propext
    simp only [strictThresholdRecordEdge,(output.ordered_perm.map ClassifiedJoinRecord.original).mem_iff]
  have hbase:=rounded_class_threshold output.ordered i
  have he : symmetricThresholdRecordEdge output.source.records (grid.base i)=
      (fun a b=>strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (2*grid.base i) a b ∨
        strictThresholdRecordEdge (events.map ClassifiedJoinRecord.original) (2*grid.base i) b a) :=by
    rw [output.source_records]
    funext a b
    apply propext
    constructor
    · rintro ⟨w,(h|h),hw⟩
      · left
        have hh : thresholdRecordEdge (output.ordered.map ClassifiedJoinRecord.rounded) (grid.base i) a b :=⟨w,h,hw⟩
        rw [hbase,hm] at hh
        exact hh
      · right
        have hh : thresholdRecordEdge (output.ordered.map ClassifiedJoinRecord.rounded) (grid.base i) b a :=⟨w,h,hw⟩
        rw [hbase,hm] at hh
        exact hh
    · rintro (h|h)
      · rw [←hm,←hbase] at h
        obtain ⟨w,hw,hle⟩:=h
        exact ⟨w,Or.inl hw,hle⟩
      · rw [←hm,←hbase] at h
        obtain ⟨w,hw,hle⟩:=h
        exact ⟨w,Or.inr hw,hle⟩
  rw [he]

end SSSP.Local
