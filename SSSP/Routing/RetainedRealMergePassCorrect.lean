import SSSP.Routing.RetainedRealMergePass
import SSSP.Routing.RetainedRealMergePassSpec
import SSSP.Routing.RetainedRealRunMergeCorrect

/-! The concrete pass extends an initialized destination prefix by exactly
its erased merge-pass denotation. No specification list is executed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem mergeRealPass_correct {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (sourceOwned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (cursor : ℕ) (cursorBound : cursor≤n)
    (target : RetainedScalarArray capacity (Fin n) n) (targetOwned : ScalarArrayOwnership live target)
    (apart : source.span.Disjoint target.span) (spec : ℕ→Fin n)
    (old : ∀i : Fin n,i.val<cursor → target.cells[i.val]'(by rw [target.size_eq];exact i.isLt)=spec i.val)
    (pending : ∀j,j<n-cursor →
      (realPassValues source readWeight width positiveWidth cursor cursorBound)[j]?=some (spec (cursor+j))) :
    let result:=(mergeRealPass source sourceOwned readWeight width positiveWidth cursor cursorBound target targetOwned apart).val.val
    ∀i : Fin n,result.cells[i.val]'(by rw [result.size_eq];exact i.isLt)=spec i.val :=by
  by_cases done : cursor=n
  · rw [mergeRealPass]
    simp only [Comp.emit_val,done,decide_true,↓reduceDIte,Comp.pure_val]
    exact fun i=>old i (by omega)
  · have less : cursor<n :=by omega
    let mid:=addClamped cursor width n
    let stop:=addClamped mid.val.val width n
    have middle : cursor<mid.val.val ∧mid.val.val≤n :=by rw [addClamped_val];omega
    have endBounds : mid.val.val≤stop.val.val ∧stop.val.val≤n :=by have equal:=stop.val.property;omega
    have passEq : realPassValues source readWeight width positiveWidth cursor cursorBound=
        realMergedSlices source readWeight cursor mid.val.val mid.val.val stop.val.val++
          realPassValues source readWeight width positiveWidth stop.val.val endBounds.2 :=by
      rw [realPassValues]
      simp only [done,↓reduceDIte]
      simp only [mid,stop,addClamped_val]
    have mergedLength : (realMergedSlices source readWeight cursor mid.val.val mid.val.val stop.val.val).length=
        stop.val.val-cursor :=by
      rw [realMergedSlices_length source readWeight cursor mid.val.val mid.val.val stop.val.val
        (by omega) le_rfl (by omega) (by omega)]
      omega
    have segment : ∀j,j<(mid.val.val-cursor)+(stop.val.val-mid.val.val) →
        (realMergedSlices source readWeight cursor mid.val.val mid.val.val stop.val.val)[j]?=some (spec (cursor+j)) :=by
      intro j bound
      have within : j<stop.val.val-cursor :=by omega
      have prior:=pending j (by omega)
      rw [passEq,List.getElem?_append_left (by rw [mergedLength];exact within)] at prior
      exact prior
    let merged:=Comp.invoke fun _=>mergeRealRuns source sourceOwned readWeight cursor mid.val.val mid.val.val stop.val.val cursor
      (by omega) le_rfl (by omega) (by omega) (by omega) target targetOwned apart
    have filled:=mergeRealRuns_correct source sourceOwned readWeight cursor mid.val.val mid.val.val stop.val.val cursor
      (by omega) le_rfl (by omega) (by omega) (by omega) target targetOwned apart spec old segment
    have nextOwned : ScalarArrayOwnership live merged.val.val :=by
      refine ⟨?_,targetOwned.2⟩
      rw [merged.val.property]
      exact targetOwned.1
    have nextApart : source.span.Disjoint merged.val.val.span :=by rw [merged.val.property];exact apart
    have nextPending : ∀j,j<n-stop.val.val →
        (realPassValues source readWeight width positiveWidth stop.val.val endBounds.2)[j]?=some (spec (stop.val.val+j)) :=by
      intro j bound
      have prior:=pending ((stop.val.val-cursor)+j) (by omega)
      rw [passEq,List.getElem?_append_right (by rw [mergedLength];omega)] at prior
      rw [mergedLength,Nat.add_sub_cancel_left] at prior
      have indexEq : cursor+((stop.val.val-cursor)+j)=stop.val.val+j :=by omega
      simpa only [indexEq] using prior
    have tail:=mergeRealPass_correct source sourceOwned readWeight width positiveWidth stop.val.val endBounds.2
      merged.val.val nextOwned nextApart spec filled nextPending
    rw [mergeRealPass]
    simp only [Comp.emit_val,done,decide_false,Bool.false_eq_true,↓reduceDIte]
    dsimp only [mid,stop,merged] at tail
    simpa only [Comp.invoke_val] using tail
termination_by n-cursor
decreasing_by
  have first:=middle.1
  have second:=endBounds.1
  dsimp only [mid,stop] at first second
  omega

end SSSP.Routing
