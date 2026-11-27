import SSSP.Local.RecordedForestGridCost

/-! Output-size bounds for the actual singleton-support forest grid. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

theorem buildUniformWidthGrid_len (width : ℕ) (xs : List (ℝ×ℝ))
    (hpos : ∀p∈xs,0<p.1 ∧ p.1≤p.2) (hw : ∀p∈xs,p.2≤p.1*(2:ℝ)^width) :
    (buildUniformWidthGrid width xs hpos hw).val.val.len≤(width+1)*xs.length := by
  let sorted:=(SSSP.Routing.mergeSortComp Prod.fst xs).val
  have hperm:=SSSP.Routing.mergeSortComp_perm Prod.fst xs
  have hp : ∀p∈sorted,0<p.1 ∧ p.1≤p.2 := fun p hp=>hpos p (hperm.mem_iff.mp hp)
  have hwidth : ∀p∈sorted,p.2≤p.1*(2:ℝ)^width := fun p hp=>hw p (hperm.mem_iff.mp hp)
  have h:=componentGridPoints_length_uniform width ((width+1)*xs.length) sorted hp hwidth
  rw [hperm.length_eq] at h
  rw [←mergeIntervalsTraced_val] at h
  exact h

theorem gridRecordedJoinForest_len {n : ℕ} (source : Comp (RecordedJoinForest n)) :
    (gridRecordedJoinForest source).val.grid.len≤source.val.records.length := by
  let intervals:=positiveJoinWeightIntervals source.val.records
  have h:=buildUniformWidthGrid_len 0 intervals.val (positiveJoinWeightIntervals_pos source.val.records)
    (positiveJoinWeightIntervals_width source.val.records)
  have hl : intervals.val.length≤source.val.records.length := by
    rw [positiveJoinWeightIntervals_val]
    exact List.length_filterMap_le _ _
  simp only [Nat.zero_add,Nat.one_mul] at h
  exact h.trans hl
end SSSP.Local
