import SSSP.Primitives.SFMDescriptorCorrectness

/-! Proof-only sequence view of the initialized node-ID words. The actual
constructor appends scalar cells; these lists are never used by execution. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace SFMNodePrefixColumn

def words {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live) : List ℕ :=
  column.table.cells.toList.take column.table.written

theorem words_length {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live) :
    column.words.length=column.table.written := by
  rw [words,List.length_take,Array.length_toList,column.table.size_eq,Nat.min_eq_left column.table.written_le]

theorem append_words {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live) (node : Fin nodes)
    (room : column.table.written<reserved) :
    (column.append node room).val.words=column.words++[node.val] := by
  unfold words
  change (appendRetainedScalarPrefix column.table column.owned node.val room).val.cells.toList.take
    (appendRetainedScalarPrefix column.table column.owned node.val room).val.written=_
  rw [appendRetainedScalarPrefix_written,appendRetainedScalarPrefix_cells,Array.toList_set]
  have hi : column.table.written<column.table.cells.toList.length := by
    rw [Array.length_toList,column.table.size_eq];exact room
  rw [List.take_succ_eq_append_getElem (by simpa only [List.length_set] using hi),List.take_set,List.getElem_set_self]
  rw [List.set_eq_of_length_le (by rw [List.length_take];exact Nat.min_le_left _ _)]

theorem appendChecked_words {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column updated : SFMNodePrefixColumn capacity reserved nodes live) (node : Fin nodes)
    (success : (column.appendChecked node).val=some updated) : updated.words=column.words++[node.val] := by
  by_cases room : column.table.written<reserved
  · have he : (column.appendChecked node).val=some (column.append node room).val := by
      simp only [appendChecked,SSSP.Model.Comp.bindCertified_val,SSSP.Model.Comp.wordLt_val,
        SSSP.Model.Comp.branchValue_val,decide_eq_true room,dite_true,SSSP.Model.Comp.bind_val',
        SSSP.Model.Comp.invoke_val,SSSP.Model.Comp.pure_val]
    rw [he] at success
    have hs:=Option.some.inj success
    subst updated
    exact append_words column node room
  · simp only [appendChecked,SSSP.Model.Comp.bindCertified_val,SSSP.Model.Comp.wordLt_val,
      SSSP.Model.Comp.branchValue_val,decide_eq_false room,Bool.false_eq_true,dite_false,
      SSSP.Model.Comp.pure_val,reduceCtorEq] at success

end SFMNodePrefixColumn

theorem appendDescriptorReference_words {capacity reserved nodes : ℕ}
    {live : List (ScalarSpan capacity)} (column updated : SFMNodePrefixColumn capacity reserved nodes live)
    (ids : List (Fin nodes)) (success : appendDescriptorReference column ids=some updated) :
    updated.words=column.words++ids.map Fin.val := by
  induction ids generalizing column with
  | nil =>
    have he:=Option.some.inj success
    subst updated
    simp
  | cons node rest ih =>
    simp only [appendDescriptorReference] at success
    cases first : (column.appendChecked node).val with
    | none => simp only [first,reduceCtorEq] at success
    | some next =>
      rw [first] at success
      have tail:=ih next success
      have head:=SFMNodePrefixColumn.appendChecked_words column next node first
      rw [tail,head]
      simp only [List.map_cons,List.append_assoc,List.singleton_append]

end SSSP.Primitives
