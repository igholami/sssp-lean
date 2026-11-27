import SSSP.Routing.RetainedRealMergeChoice

/-! Erased denotation of one actual merge choice. Source array indexing and
weight denotations here are used exclusively in value-correctness theorems. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def realMergeChoiceSpec {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (readWeight : Fin n→Comp ℝ)
    (left mid right stop : ℕ) (leftBound : left≤mid) (midBound : mid≤right)
    (rightBound : right≤stop) (stopBound : stop≤n) (nonempty : left<mid ∨right<stop) : Fin n×ℕ×ℕ :=
  if emptyLeft : left=mid then
    (source.cells[right]'(by rw [source.size_eq];omega),left,right+1)
  else if emptyRight : right=stop then
    (source.cells[left]'(by rw [source.size_eq];omega),left+1,right)
  else
    let a:=source.cells[left]'(by rw [source.size_eq];omega)
    let b:=source.cells[right]'(by rw [source.size_eq];omega)
    if (readWeight a).val≤(readWeight b).val then (a,left+1,right) else (b,left,right+1)

theorem chooseRealMergeHead_value {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (owned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (left mid right stop : ℕ)
    (leftBound : left≤mid) (midBound : mid≤right) (rightBound : right≤stop) (stopBound : stop≤n)
    (nonempty : left<mid ∨right<stop) :
    let run:=(chooseRealMergeHead source owned readWeight left mid right stop leftBound midBound rightBound stopBound nonempty).val
    (run.row,run.nextLeft,run.nextRight)=
      realMergeChoiceSpec source readWeight left mid right stop leftBound midBound rightBound stopBound nonempty :=by
  unfold chooseRealMergeHead realMergeChoiceSpec
  dsimp only [id]
  simp only [Comp.emit_val,readRetainedScalar_val,Comp.invoke_val,Comp.realLe]
  by_cases emptyLeft : left=mid
  · simp only [emptyLeft,decide_true,↓reduceDIte]
  · simp only [emptyLeft,decide_false,Bool.false_eq_true,↓reduceDIte]
    by_cases emptyRight : right=stop
    · simp only [emptyRight,decide_true,↓reduceDIte]
    · simp only [emptyRight,decide_false,Bool.false_eq_true,↓reduceDIte]
      split_ifs <;> simp_all

end SSSP.Routing
