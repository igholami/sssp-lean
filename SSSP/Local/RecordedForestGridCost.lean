import SSSP.Local.RecordedForestGrid

/-! Recorded work of the concrete forest/grid/classification adapter. This
comparison-sort adapter does not claim the paper's specialized grid bound. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

 theorem gridRecordedJoinForest_cost {n : ℕ} (source : Comp (RecordedJoinForest n)) :
    (gridRecordedJoinForest source).cost≤source.cost+
      3*Nat.clog 2 (source.val.records.length+2)*source.val.records.length+20*source.val.records.length+
      (21+32*(Nat.clog 2 ((gridRecordedJoinForest source).val.grid.len+2)+1))*
        (n+(sortLocalJoinRecords source.val.records).val.length) := by
  let intervals := positiveJoinWeightIntervals source.val.records
  let grid := buildUniformWidthGrid 0 intervals.val (positiveJoinWeightIntervals_pos source.val.records)
    (positiveJoinWeightIntervals_width source.val.records)
  let classes := buildForestHeightClasses grid.val.val source.val.merges.height
  have hi := positiveJoinWeightIntervals_cost source.val.records
  have hg := buildUniformWidthGrid_cost 0 intervals.val (positiveJoinWeightIntervals_pos source.val.records)
    (positiveJoinWeightIntervals_width source.val.records)
  have hc := buildForestHeightClasses_cost grid.val.val source.val.merges.height
  have hl : intervals.val.length≤source.val.records.length := by
    rw [positiveJoinWeightIntervals_val]
    exact List.length_filterMap_le _ _
  have hlog : Nat.clog 2 (intervals.val.length+2)≤Nat.clog 2 (source.val.records.length+2) :=
    Nat.clog_mono_right 2 (by omega)
  have hsort : 3*Nat.clog 2 (intervals.val.length+2)*intervals.val.length≤
      3*Nat.clog 2 (source.val.records.length+2)*source.val.records.length :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hlog) hl
  change grid.cost≤_ at hg
  change classes.cost≤_ at hc
  simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.mul_one] at hg
  simp only [gridRecordedJoinForest,Comp.cost,List.length_append]
  change source.cost+intervals.cost+grid.cost+classes.cost≤source.cost+
    3*Nat.clog 2 (source.val.records.length+2)*source.val.records.length+20*source.val.records.length+
    (21+32*(Nat.clog 2 (grid.val.val.len+2)+1))*(n+(sortLocalJoinRecords source.val.records).val.length)
  change intervals.cost≤_ at hi
  omega

end SSSP.Local
