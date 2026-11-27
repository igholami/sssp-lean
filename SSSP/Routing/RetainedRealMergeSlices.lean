import SSSP.Routing.RetainedRealMergeRanges

/-! Total erased list specifications avoid dependent proof arguments when
reasoning about moving runtime cursors. They do not occur in the algorithm. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def realSourceSlice {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (lo hi : ℕ) : List (Fin n) :=
  (source.cells.toList.drop lo).take (hi-lo)

theorem realSourceRange_eq_slice {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (lo hi : ℕ) (ordered : lo≤hi) (bound : hi≤n) :
    realSourceRange source lo hi ordered bound=realSourceSlice source lo hi :=by
  apply List.ext_getElem
  · simp only [realSourceRange_length,realSourceSlice,List.length_take,List.length_drop,Array.length_toList,source.size_eq]
    omega
  · intro i left right
    simp only [realSourceRange,realSourceSlice,List.getElem_ofFn,List.getElem_take,List.getElem_drop,
      Array.getElem_toList,Fin.val_mk]

@[simp] theorem realSourceSlice_self {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (i : ℕ) : realSourceSlice source i i=[] :=by
  simp only [realSourceSlice,Nat.sub_self,List.take_zero]

theorem realSourceSlice_cons {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (lo hi : ℕ) (ordered : lo<hi) (bound : hi≤n) :
    realSourceSlice source lo hi=
      source.cells[lo]'(by rw [source.size_eq];omega)::realSourceSlice source (lo+1) hi :=by
  rw [←realSourceRange_eq_slice source lo hi (by omega) bound,
    realSourceRange_cons source lo hi ordered bound,realSourceRange_eq_slice]

noncomputable def realMergedSlices {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (readWeight : Fin n→Comp ℝ)
    (left mid right stop : ℕ) : List (Fin n) :=
  List.merge (realSourceSlice source left mid) (realSourceSlice source right stop)
    (fun a b=>decide ((readWeight a).val≤(readWeight b).val))

@[simp] theorem realMergedSlices_length {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (readWeight : Fin n→Comp ℝ)
    (left mid right stop : ℕ) (leftBound : left≤mid) (midBound : mid≤right)
    (rightBound : right≤stop) (stopBound : stop≤n) :
    (realMergedSlices source readWeight left mid right stop).length=(mid-left)+(stop-right) :=by
  unfold realMergedSlices
  rw [List.length_merge,←realSourceRange_eq_slice source left mid leftBound (by omega),
    ←realSourceRange_eq_slice source right stop rightBound stopBound]
  simp only [realSourceRange_length]

end SSSP.Routing
