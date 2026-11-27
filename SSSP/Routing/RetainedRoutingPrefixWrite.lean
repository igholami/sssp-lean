import SSSP.Primitives.RetainedScalarArray

/-! Erased initialized-prefix equation for one actual indexed scalar write. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingPrefixWrite {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (owned : ScalarArrayOwnership live table)
    (index : Fin n) (value : α) :
    ((writeRetainedScalar table owned index value).val.cells.toList.take (index.val+1))=
      table.cells.toList.take index.val++[value] :=by
  have upper : index.val+1≤ n :=by omega
  have filled : (writeRetainedScalar table owned index value).val.cells.toList.length=n :=by
    rw [Array.length_toList,(writeRetainedScalar table owned index value).val.size_eq]
  have oldLength : (table.cells.toList.take index.val).length=index.val :=by
    simp only [List.length_take,Array.length_toList,table.size_eq,Nat.min_eq_left (le_of_lt index.isLt)]
  apply List.ext_getElem
  · simp only [List.length_take,filled,Nat.min_eq_left upper,List.length_append,oldLength,List.length_singleton]
  · intro i hi hj
    have lastBound : i< index.val+1 :=by
      simpa only [List.length_take,filled,Nat.min_eq_left upper] using hi
    by_cases before : i< index.val
    · simp only [List.getElem_take,List.getElem_append,oldLength,before,↓reduceDIte,
        Array.getElem_toList]
      let j : Fin n:=⟨i,by omega⟩
      have ne : index≠j :=by intro same;have eq:=congrArg Fin.val same;change index.val=i at eq;omega
      exact writeRetainedScalar_other table owned index j value ne
    · have same : i=index.val :=by omega
      subst i
      simp only [List.getElem_take,List.getElem_append,oldLength,Nat.lt_irrefl,↓reduceDIte,
        Nat.sub_self,List.getElem_singleton,Array.getElem_toList]
      exact (writeRetainedScalar_at table owned index index value).trans (by simp)

end SSSP.Routing
