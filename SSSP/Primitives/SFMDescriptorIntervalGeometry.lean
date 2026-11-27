import SSSP.Primitives.SFMAppendedDescriptorWork

/-! Interval containment and coverage of the physical appended descriptor.
The witness list certifies stored IDs only; the implementation reads its own
prefix cells. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace RegisterDyadicState

def DescriptorRangeCovers {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (lower upper cursor count : ℕ)
    (bounded : cursor+count ≤ state.arena.contents.table.written) : Prop :=
  ∀ i : Fin slots,lower ≤ i.val → i.val < upper →
    ∃ j,∃ hj : cursor ≤ j,∃ hi : j < cursor+count,
      (state.layout.lower.view (descriptorNodeAt state j (by omega))).val ≤ i.val ∧
      i.val < (state.layout.upper.view (descriptorNodeAt state j (by omega))).val

theorem NodeColumnsUpdate.rangeCovers {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after)
    (lower upper cursor count : ℕ) (beforeBound : cursor+count ≤ before.arena.contents.table.written)
    (afterBound : cursor+count ≤ after.arena.contents.table.written)
    (covers : DescriptorRangeCovers before lower upper cursor count beforeBound) :
    DescriptorRangeCovers after lower upper cursor count afterBound := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  exact covers

theorem appendedDescriptor_geometry {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state extended : RegisterDyadicState capacity slots k live)
    (frame : ArenaOnlyUpdate state extended) (root : Fin state.layout.nodes)
    (lower upper height base : ℕ) (tree : state.layout.routing.CompleteTree root base height)
    (starts : base ≤ lower) (ends : upper ≤ base+2^height)
    (words : extended.arena.contents.words=state.arena.contents.words++
      (descriptorNodesReference state.layout.routing lower upper height root).map Fin.val) :
    ∃ bound : state.arena.contents.table.written+
        (descriptorNodesReference state.layout.routing lower upper height root).length ≤ extended.arena.contents.table.written,
      DescriptorRangeInside extended lower upper state.arena.contents.table.written
        (descriptorNodesReference state.layout.routing lower upper height root).length bound ∧
      DescriptorRangeCovers extended lower upper state.arena.contents.table.written
        (descriptorNodesReference state.layout.routing lower upper height root).length bound := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  let after := state.withArena arena hc hb hf
  let nodes := descriptorNodesReference state.layout.routing lower upper height root
  have lengths := congrArg List.length words
  simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
  change after.arena.contents.table.written=state.arena.contents.table.written+nodes.length at lengths
  have bound : state.arena.contents.table.written+nodes.length ≤ after.arena.contents.table.written := by omega
  have readAt : ∀ j (inside : j < nodes.length),
      descriptorNodeAt after (state.arena.contents.table.written+j) (by omega)=nodes[j]'inside := by
    intro j inside
    apply Fin.ext
    have read := descriptorNodeWord_appended after state.arena.contents.words nodes words j inside
    rw [SFMNodePrefixColumn.words_length] at read
    rw [descriptorNodeWord,dif_pos (show state.arena.contents.table.written+j < after.arena.contents.table.written by omega)] at read
    exact read
  refine ⟨bound,?_,?_⟩
  · intro j hj hi
    change j<state.arena.contents.table.written+nodes.length at hi
    have offset : j-state.arena.contents.table.written < nodes.length := by omega
    have observed := descriptorNodeWord_appended after state.arena.contents.words nodes words
      (j-state.arena.contents.table.written) offset
    rw [SFMNodePrefixColumn.words_length,Nat.add_sub_of_le hj] at observed
    have atWord : descriptorNodeAt after j (by omega)=nodes[j-state.arena.contents.table.written]'offset := by
      apply Fin.ext
      rw [descriptorNodeWord,dif_pos (show j<after.arena.contents.table.written by omega)] at observed
      exact observed
    have member := List.getElem_mem offset
    obtain ⟨start,depth,hd,complete,hl,hu,hbase,hend⟩ := descriptorNodes_members
      state.layout.routing lower upper height root base tree (nodes[j-state.arena.contents.table.written]'offset) member
    have hb := complete.bounds
    change lower ≤ (state.layout.lower.view (descriptorNodeAt after j (by omega))).val ∧
      (state.layout.upper.view (descriptorNodeAt after j (by omega))).val ≤ upper
    rw [atWord]
    simp only [RegisterDyadicLayout.lower,RegisterDyadicLayout.upper]
    omega
  · intro i hil hiu
    obtain ⟨node,member,hl,hu⟩ := (descriptorNodes_cover state.layout.routing lower upper height root base i.val tree).mpr
      ⟨hil,hiu,by omega,by omega⟩
    obtain ⟨j,inside,atNode⟩ := List.mem_iff_getElem.mp member
    change j<nodes.length at inside
    have same : descriptorNodeAt after (state.arena.contents.table.written+j) (by omega)=node :=
      (readAt j inside).trans atNode
    refine ⟨state.arena.contents.table.written+j,by omega,
      (show state.arena.contents.table.written+j<state.arena.contents.table.written+nodes.length from Nat.add_lt_add_left inside _),?_,?_⟩
    · change (state.layout.lower.view (descriptorNodeAt after (state.arena.contents.table.written+j) (by omega))).val ≤ i.val
      rw [same]
      exact hl
    · change i.val < (state.layout.upper.view (descriptorNodeAt after (state.arena.contents.table.written+j) (by omega))).val
      rw [same]
      exact hu

end RegisterDyadicState
end SSSP.Primitives
