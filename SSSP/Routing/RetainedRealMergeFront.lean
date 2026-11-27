import SSSP.Routing.RetainedRealMergeSlices

/-! The actual selected handle is precisely the first element of the erased
merge; its returned cursors describe the remaining merge. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem chooseRealMergeHead_front {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (owned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (left mid right stop : ℕ)
    (leftBound : left≤mid) (midBound : mid≤right) (rightBound : right≤stop) (stopBound : stop≤n)
    (nonempty : left<mid ∨right<stop) :
    let choice:=(chooseRealMergeHead source owned readWeight left mid right stop leftBound midBound rightBound stopBound nonempty).val
    realMergedSlices source readWeight left mid right stop=
      choice.row::realMergedSlices source readWeight choice.nextLeft mid choice.nextRight stop :=by
  have mapped:=congrArg
    (fun item : Fin n×ℕ×ℕ=>item.1::realMergedSlices source readWeight item.2.1 mid item.2.2 stop)
    (chooseRealMergeHead_value source owned readWeight left mid right stop leftBound midBound rightBound stopBound nonempty)
  dsimp only at mapped
  dsimp only
  rw [mapped]
  unfold realMergeChoiceSpec
  by_cases emptyLeft : left=mid
  · simp only [emptyLeft,↓reduceDIte]
    unfold realMergedSlices
    simp only [emptyLeft,realSourceSlice_self,List.nil_merge]
    exact realSourceSlice_cons source right stop (by omega) stopBound
  · simp only [emptyLeft,↓reduceDIte]
    by_cases emptyRight : right=stop
    · simp only [emptyRight,↓reduceDIte]
      unfold realMergedSlices
      simp only [emptyRight,realSourceSlice_self,List.merge_right]
      exact realSourceSlice_cons source left mid (by omega) (by omega)
    · simp only [emptyRight,↓reduceDIte]
      have leftLess : left<mid :=by omega
      have rightLess : right<stop :=by omega
      split_ifs with compared
      · unfold realMergedSlices
        simp only [realSourceSlice_cons source left mid leftLess (by omega),
          realSourceSlice_cons source right stop rightLess stopBound]
        rw [List.merge]
        simp only [compared,decide_true,↓reduceIte]
      · unfold realMergedSlices
        simp only [realSourceSlice_cons source left mid leftLess (by omega),
          realSourceSlice_cons source right stop rightLess stopBound]
        rw [List.merge]
        simp only [compared,decide_false,Bool.false_eq_true,↓reduceIte]

end SSSP.Routing
