import SSSP.Primitives.SFMDescriptorRefreshCost
import SSSP.Primitives.SFMDescriptorWordInvariant
import SSSP.Primitives.SFMDescriptorReadWords

/-! Relate actual wordPrefix reads to the paper's disjoint-interval width sum.
The list here is a proof witness for an already-written stream, never a
runtime decomposition or an extra traversal performed by the algorithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace RegisterDyadicState

noncomputable def clippedNodeWidth {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper : ℕ)
    (node : Fin state.layout.nodes) : ℕ :=
  if clipLower≤(state.layout.lower.view node).val ∧ (state.layout.upper.view node).val≤clipUpper
  then (state.layout.upper.view node).val-(state.layout.lower.view node).val else 0

theorem descriptorRefreshWork_stream {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor : ℕ)
    (nodes : List (Fin state.layout.nodes)) (bounded : cursor+nodes.length≤state.arena.contents.table.written)
    (reads : ∀ j (inside : j<nodes.length),descriptorNodeWord state (cursor+j)=(nodes[j]'inside).val) :
    descriptorRefreshWork state clipLower clipUpper cursor nodes.length=
      (nodes.map (clippedNodeWidth state clipLower clipUpper)).sum := by
  induction nodes generalizing cursor with
  | nil => rfl
  | cons node nodes ih =>
    have readable : cursor<state.arena.contents.table.written := by simp only [List.length_cons] at bounded;omega
    have atHead : descriptorNodeAt state cursor readable=node := by
      apply Fin.ext
      have first := reads 0 (by simp)
      change descriptorNodeWord state (cursor+0)=node.val at first
      simpa only [Nat.add_zero,descriptorNodeWord,dif_pos readable] using first
    have atTail : ∀ j (inside : j<nodes.length),descriptorNodeWord state (cursor+1+j)=(nodes[j]'inside).val := by
      intro j inside
      have h:=reads (j+1) (by simp only [List.length_cons];omega)
      simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    have tailBound : cursor+1+nodes.length≤state.arena.contents.table.written := by simp only [List.length_cons] at bounded;omega
    simp only [List.length_cons,descriptorRefreshWork,List.map_cons,List.sum_cons]
    rw [ih (cursor+1) tailBound atTail]
    simp only [exposedDescriptorWidth,dif_pos readable,atHead,clippedNodeWidth]

/-- Appended words give the exact node-ID observations used by the width
charge. No materialized list is read by execution. -/
theorem descriptorNodeWord_appended {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (wordPrefix : List ℕ)
    (nodes : List (Fin state.layout.nodes))
    (words : state.arena.contents.words=wordPrefix++nodes.map Fin.val)
    (j : ℕ) (inside : j<nodes.length) :
    descriptorNodeWord state (wordPrefix.length+j)=(nodes[j]'inside).val := by
  have lengths := congrArg List.length words
  simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
  have readable : wordPrefix.length+j<state.arena.contents.table.written := by omega
  have value := state.arena.contents.words_get (wordPrefix.length+j) readable
  have positionBound : wordPrefix.length+j<state.arena.contents.words.length := by
    rw [SFMNodePrefixColumn.words_length]
    exact readable
  have observed : state.arena.contents.words[wordPrefix.length+j]?=some
      (state.arena.contents.read ⟨wordPrefix.length+j,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩ readable).val.val := by
    rw [List.getElem?_eq_getElem positionBound,value]
  rw [words,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at observed
  simp only [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at observed
  simpa only [descriptorNodeWord,dif_pos readable,descriptorNodeAt] using (Option.some.inj observed).symm

end RegisterDyadicState
end SSSP.Primitives
