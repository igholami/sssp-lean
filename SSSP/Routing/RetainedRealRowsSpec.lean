import SSSP.Routing.RetainedRealRowPrefixes

/-! Erased flattened-array specification. None of these list traversals are
called by the retained copy/concatenation algorithms. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Primitives

namespace RetainedRealRows
variable {capacity B : ℕ} {live : List (ScalarSpan capacity)}

def flattened (rows : RetainedRealRows capacity B live) : List ℝ :=
  (List.finRange B).flatMap (fun i=>(rows.row i).cells.toList)

@[simp] theorem flattened_length (rows : RetainedRealRows capacity B live) :
    rows.flattened.length=((List.finRange B).map rows.length).sum :=by
  unfold flattened
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i member
  simpa only [Array.length_toList] using (rows.row i).size_eq

theorem flattened_prefix_length (rows : RetainedRealRows capacity B live) (cursor : ℕ) :
    (((List.finRange B).take cursor).flatMap (fun i=>(rows.row i).cells.toList)).length=
      realRowPrefix rows cursor :=by
  unfold realRowPrefix
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i member
  simpa only [Array.length_toList] using (rows.row i).size_eq

theorem flattened_decomposition (rows : RetainedRealRows capacity B live) (i : Fin B) :
    rows.flattened=
      (((List.finRange B).take i.val).flatMap (fun i=>(rows.row i).cells.toList))++
      (rows.row i).cells.toList++
      (((List.finRange B).drop (i.val+1)).flatMap (fun i=>(rows.row i).cells.toList)) :=by
  have selected : (List.finRange B)[i.val]'(by simpa using i.isLt)=i :=by
    apply Fin.ext
    simp
  unfold flattened
  conv_lhs=>rw [←List.take_append_drop i.val (List.finRange B)]
  rw [List.flatMap_append,List.drop_eq_getElem_cons (by simpa using i.isLt)]
  simp only [selected,List.flatMap_cons,List.append_assoc]

/-- The segment copied at the stored prefix offset is exactly this row. -/
theorem flattened_cell (rows : RetainedRealRows capacity B live) (i : Fin B) (j : Fin (rows.length i)) :
    (rows.flattened[realRowPrefix rows i.val+j.val]?).getD 0=
      (rows.row i).cells[j.val]'(by rw [(rows.row i).size_eq];exact j.isLt) :=by
  rw [flattened_decomposition rows i,List.append_assoc]
  have prefixLength:=flattened_prefix_length rows i.val
  rw [List.getElem?_append_right (by omega)]
  rw [prefixLength,Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa only [Array.length_toList,(rows.row i).size_eq] using j.isLt)]
  simp only [Array.getElem?_toList,Array.getElem?_eq_getElem (by rw [(rows.row i).size_eq];exact j.isLt),Option.getD_some]

theorem prefix_row_le_total (rows : RetainedRealRows capacity B live) (i : Fin B) :
    realRowPrefix rows i.val+rows.length i≤rows.flattened.length :=by
  have decomposition:=congrArg List.length (flattened_decomposition rows i)
  simp only [List.length_append,Array.length_toList,(rows.row i).size_eq,flattened_prefix_length] at decomposition
  omega

end RetainedRealRows
end SSSP.Routing
