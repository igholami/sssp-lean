import SSSP.Routing.RetainedRealSortedRuns
import SSSP.Routing.RetainedRealMergePassContents

/-! Relate the proved concrete pass contents to a list-level sorted-run
invariant. Every list operation below belongs exclusively to erased proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem realSourceSlice_clamped {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (cursor width : ℕ) :
    realSourceSlice source cursor (min (cursor+width) n)=(source.cells.toList.drop cursor).take width :=by
  have count : min (cursor+width) n-cursor=min width (n-cursor) :=by omega
  unfold realSourceSlice
  rw [count]
  simpa only [List.length_drop,Array.length_toList,source.size_eq] using
    (List.take_eq_take_min (l:=source.cells.toList.drop cursor) (i:=width)).symm

theorem realSourceDrop_clamped {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (cursor width : ℕ) :
    source.cells.toList.drop (min (cursor+width) n)=(source.cells.toList.drop cursor).drop width :=by
  rw [List.drop_drop]
  simpa only [Array.length_toList,source.size_eq] using
    (List.drop_eq_drop_min (l:=source.cells.toList) (i:=cursor+width)).symm

theorem realPassValues_listPass {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (readWeight : Fin n→Comp ℝ)
    (width : ℕ) (positiveWidth : 0<width) (cursor : ℕ) (bound : cursor≤n) :
    realPassValues source readWeight width positiveWidth cursor bound=
      realListMergePass (fun row=>(readWeight row).val) width positiveWidth (source.cells.toList.drop cursor) :=by
  by_cases done : cursor=n
  · have empty : source.cells.toList.drop cursor=[] :=List.drop_eq_nil_of_le (by rw [Array.length_toList,source.size_eq];omega)
    rw [empty,realListMergePass_nil,realPassValues]
    simp only [done,↓reduceDIte]
  · have less : cursor<n :=by omega
    let mid:=min (cursor+width) n
    let stop:=min (mid+width) n
    have middle : cursor<mid ∧mid≤n :=by dsimp only [mid];omega
    have endBounds : mid≤stop ∧stop≤n :=by dsimp only [stop];omega
    have nonempty : source.cells.toList.drop cursor≠[] :=by
      intro empty
      have length:=congrArg List.length empty
      simp only [List.length_drop,Array.length_toList,source.size_eq,List.length_nil] at length
      omega
    have tail:=realPassValues_listPass source readWeight width positiveWidth stop endBounds.2
    have left:=realSourceSlice_clamped source cursor width
    have right:=realSourceSlice_clamped source mid width
    have firstDrop:=realSourceDrop_clamped source cursor width
    have lastDrop:=realSourceDrop_clamped source mid width
    rw [realPassValues,realListMergePass]
    simp only [done,nonempty,↓reduceDIte]
    dsimp only [mid,stop] at tail right lastDrop
    rw [tail]
    unfold realMergedSlices
    rw [left,right,firstDrop,lastDrop,firstDrop]
termination_by n-cursor
decreasing_by dsimp only [mid,stop] at *;omega

theorem mergeRealPass_sorted {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (sourceOwned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (target : RetainedScalarArray capacity (Fin n) n) (targetOwned : ScalarArrayOwnership live target)
    (apart : source.span.Disjoint target.span)
    (sorted : RealSortedRuns (fun row=>(readWeight row).val) width source.cells.toList) :
    RealSortedRuns (fun row=>(readWeight row).val) (width+width)
      (mergeRealPass source sourceOwned readWeight width positiveWidth 0 (by omega) target targetOwned apart).val.val.cells.toList :=by
  rw [mergeRealPass_contents,realPassValues_listPass]
  simp only [List.drop_zero]
  exact realListMergePass_sorted _ _ _ _ sorted

end SSSP.Routing
