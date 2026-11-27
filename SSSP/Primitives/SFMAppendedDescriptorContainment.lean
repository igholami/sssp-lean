import SSSP.Primitives.SFMStoredPreorderBounds
import SSSP.Primitives.SFMAppendedDescriptorWork
import SSSP.Primitives.SFMDescriptorOwnerInvariant

/-! A handle in the newly appended physical descriptor belongs to the exact
reference visit stream, hence lies in that routing tree's preorder interval.
The reference list and all witnesses in this module are erased proofs only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace RegisterDyadicState

theorem descriptorContains_appended {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (updated : RegisterDyadicState capacity slots k live) (prefixWords : List ℕ)
    (nodes : List (Fin updated.layout.nodes))
    (words : updated.arena.contents.words=prefixWords++nodes.map Fin.val)
    (target : ℕ) (contains : DescriptorContains updated prefixWords.length nodes.length target) :
    ∃node∈nodes,node.val=target := by
  obtain ⟨j,lower,upper,atWord⟩:=contains
  have offset : j-prefixWords.length<nodes.length := by omega
  have read:=descriptorNodeWord_appended updated prefixWords nodes words (j-prefixWords.length) offset
  rw [Nat.add_sub_of_le lower] at read
  exact ⟨nodes[j-prefixWords.length]'offset,List.getElem_mem offset,read.symm.trans atWord⟩

theorem descriptorContains_preorder {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (updated : RegisterDyadicState capacity slots k live) (prefixWords : List ℕ)
    (root : Fin updated.layout.nodes) (lower upper base height target : ℕ)
    (tree : updated.layout.routing.CompleteTree root base height)
    (words : updated.arena.contents.words=prefixWords++
      (descriptorNodesReference updated.layout.routing lower upper height root).map Fin.val)
    (contains : DescriptorContains updated prefixWords.length
      (descriptorNodesReference updated.layout.routing lower upper height root).length target) :
    root.val≤ target ∧ target<root.val+(2*2^height-1) := by
  obtain ⟨node,member,same⟩:=descriptorContains_appended updated prefixWords _ words target contains
  rw [←same]
  exact updated.layout.routing.descriptorNodes_preorder root node lower upper base height tree member

theorem appendedDescriptor_contains_preorder {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state updated : RegisterDyadicState capacity slots k live) (frame : ArenaOnlyUpdate state updated)
    (root : Fin state.layout.nodes) (lower upper base height target : ℕ)
    (tree : state.layout.routing.CompleteTree root base height)
    (words : updated.arena.contents.words=state.arena.contents.words++
      (descriptorNodesReference state.layout.routing lower upper height root).map Fin.val)
    (contains : DescriptorContains updated state.arena.contents.table.written
      (descriptorNodesReference state.layout.routing lower upper height root).length target) :
    root.val≤ target ∧ target<root.val+(2*2^height-1) := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  apply descriptorContains_preorder (state.withArena arena hc hb hf) state.arena.contents.words
    root lower upper base height target tree words
  simpa only [SFMNodePrefixColumn.words_length,withArena] using contains

end RegisterDyadicState
end SSSP.Primitives
