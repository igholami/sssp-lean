import SSSP.Routing.RetainedRealMergeChoiceSpec

/-! Erased source-range lists for proving the retained merge. These values
are never constructed or traversed by the RAM algorithm. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def realSourceRange {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (lo hi : ℕ) (_ordered : lo≤hi) (bound : hi≤n) : List (Fin n) :=
  List.ofFn fun i : Fin (hi-lo)=>source.cells[lo+i.val]'(by rw [source.size_eq];have:=i.isLt;omega)

@[simp] theorem realSourceRange_length {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (lo hi : ℕ) (ordered : lo≤hi) (bound : hi≤n) :
    (realSourceRange source lo hi ordered bound).length=hi-lo :=by simp only [realSourceRange,List.length_ofFn]

@[simp] theorem realSourceRange_empty {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (i : ℕ) (bound : i≤n) :
    realSourceRange source i i le_rfl bound=[] :=by simp only [realSourceRange,Nat.sub_self,List.ofFn_zero]

theorem realSourceRange_cons {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (lo hi : ℕ) (ordered : lo<hi) (bound : hi≤n) :
    realSourceRange source lo hi (by omega) bound=
      source.cells[lo]'(by rw [source.size_eq];omega)::realSourceRange source (lo+1) hi (by omega) bound :=by
  apply List.ext_getElem
  · simp only [realSourceRange_length,List.length_cons]
    omega
  · intro i left right
    cases i with
    | zero=>simp only [realSourceRange,List.getElem_ofFn,List.getElem_cons_zero,Fin.val_mk,Nat.add_zero]
    | succ j=>
      simp only [realSourceRange,List.getElem_ofFn,List.getElem_cons_succ,Fin.val_mk]
      congr 1
      omega

end SSSP.Routing
