import SSSP.Routing.RetainedRealMergePassCorrect

/-! Full-array value and permutation certificates for a concrete pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem mergeRealPass_contents {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (sourceOwned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (target : RetainedScalarArray capacity (Fin n) n) (targetOwned : ScalarArrayOwnership live target)
    (apart : source.span.Disjoint target.span) :
    (mergeRealPass source sourceOwned readWeight width positiveWidth 0 (by omega) target targetOwned apart).val.val.cells.toList=
      realPassValues source readWeight width positiveWidth 0 (by omega) :=by
  let values:=realPassValues source readWeight width positiveWidth 0 (by omega)
  have length : values.length=n :=by simpa only [Nat.sub_zero] using realPassValues_length source readWeight width positiveWidth 0 (by omega)
  apply List.ext_getElem
  · simpa only [Array.length_toList,RetainedScalarArray.size_eq] using length.symm
  · intro index left right
    let position : Fin n:=⟨index,by simpa only [Array.length_toList,RetainedScalarArray.size_eq] using left⟩
    let spec : ℕ→Fin n:=fun j=>(values[j]?).getD position
    have pending : ∀j,j<n-0 → values[j]?=some (spec (0+j)) :=by
      intro j bound
      have inside : j<values.length :=by omega
      simp only [spec,Nat.zero_add,List.getElem?_eq_getElem inside,Option.getD_some]
    have correct:=mergeRealPass_correct source sourceOwned readWeight width positiveWidth 0 (by omega)
      target targetOwned apart spec (by intro i impossible;omega) pending
    have selected:=correct position
    dsimp only [position,spec,values] at selected
    simpa only [Array.getElem_toList,List.getElem?_eq_getElem right,Option.getD_some] using selected

theorem mergeRealPass_perm {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (sourceOwned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (target : RetainedScalarArray capacity (Fin n) n) (targetOwned : ScalarArrayOwnership live target)
    (apart : source.span.Disjoint target.span) :
    (mergeRealPass source sourceOwned readWeight width positiveWidth 0 (by omega) target targetOwned apart).val.val.cells.toList.Perm
      source.cells.toList :=by
  rw [mergeRealPass_contents]
  have perm:=realPassValues_perm source readWeight width positiveWidth 0 (by omega)
  simpa only [realSourceSlice,List.drop_zero,Nat.sub_zero,←source.size_eq,←Array.length_toList,List.take_length] using perm

end SSSP.Routing
