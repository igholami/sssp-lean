import SSSP.Primitives.SFMDescriptorWords

/-! The proof-only word list observes exactly the cells read by execution. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace SFMNodePrefixColumn

theorem words_get {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live) (j : ℕ)
    (readable : j<column.table.written) :
    column.words[j]'(by rw [words_length];exact readable)=
      (column.read ⟨j,lt_of_lt_of_le readable column.table.written_le⟩ readable).val.val := by
  change (column.table.cells.toList.take column.table.written)[j]'_= _
  rw [List.getElem_take,Array.getElem_toList]
  exact (readRetainedScalarPrefix_val column.table column.owned ⟨j,lt_of_lt_of_le readable column.table.written_le⟩ readable).symm

/-- Every word read from a suffix appended by the actual builder denotes a
member of its produced node stream. -/
theorem appended_read_member {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (before after : SFMNodePrefixColumn capacity reserved nodes live) (nodesAdded : List (Fin nodes))
    (words : after.words=before.words++nodesAdded.map Fin.val) (j : ℕ)
    (start : before.table.written≤j) (readable : j<after.table.written) :
    (after.read ⟨j,lt_of_lt_of_le readable after.table.written_le⟩ readable).val∈nodesAdded := by
  have hj : before.words.length≤j := by rw [words_length];exact start
  have position : j<after.words.length := by rw [words_length];exact readable
  have value := after.words_get j readable
  have atPosition : after.words[j]?=some
      (after.read ⟨j,lt_of_lt_of_le readable after.table.written_le⟩ readable).val.val := by
    rw [List.getElem?_eq_getElem position,value]
  rw [words,List.getElem?_append_right hj] at atPosition
  have mapped : (after.read ⟨j,lt_of_lt_of_le readable after.table.written_le⟩ readable).val.val ∈ nodesAdded.map Fin.val :=
    List.mem_of_getElem? atPosition
  obtain ⟨node,member,equal⟩ := List.mem_map.mp mapped
  have same : node=(after.read ⟨j,lt_of_lt_of_le readable after.table.written_le⟩ readable).val := Fin.ext equal
  simpa only [same] using member

end SFMNodePrefixColumn
end SSSP.Primitives
