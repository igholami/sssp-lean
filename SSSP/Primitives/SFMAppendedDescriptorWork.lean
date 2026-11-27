import SSSP.Primitives.SFMDescriptorWorkStream
import SSSP.Primitives.SFMDescriptorScanBound
import SSSP.Primitives.SFMStateDescriptorCorrectness

/-! The executed clipped refresh of an appended descriptor scans at most the
clip interval's width. This connects physical prefix observations to the
paper's disjoint dyadic intervals, rather than postulating scan work. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace RegisterDyadicState

theorem clippedNodeWidths_sum_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper : ℕ)
    (nodes : List (Fin state.layout.nodes)) :
    (nodes.map (clippedNodeWidth state clipLower clipUpper)).sum=
      ((nodes.filter (fun node=>decide (clipLower≤(state.layout.lower.view node).val ∧
        (state.layout.upper.view node).val≤clipUpper))).map
        (fun node=>(state.layout.upper.view node).val-(state.layout.lower.view node).val)).sum := by
  induction nodes with
  | nil=>rfl
  | cons node nodes ih=>
    by_cases selected : clipLower≤(state.layout.lower.view node).val ∧ (state.layout.upper.view node).val≤clipUpper
    · simp only [List.map_cons,List.sum_cons,clippedNodeWidth,if_pos selected,List.filter_cons,
        decide_eq_true selected,ite_true,ih]
    · simp only [List.map_cons,List.sum_cons,clippedNodeWidth,if_neg selected,List.filter_cons,
        decide_eq_false selected,Bool.false_eq_true,ite_false,Nat.zero_add,ih]

theorem appendedDescriptorWork_le {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state extended : RegisterDyadicState capacity slots k live)
    (frame : ArenaOnlyUpdate state extended) (root : Fin state.layout.nodes)
    (lower upper height base clipLower clipUpper : ℕ)
    (tree : state.layout.routing.CompleteTree root base height)
    (words : extended.arena.contents.words=state.arena.contents.words++
      (descriptorNodesReference state.layout.routing lower upper height root).map Fin.val) :
    descriptorRefreshWork extended clipLower clipUpper state.arena.contents.table.written
      (descriptorNodesReference state.layout.routing lower upper height root).length≤clipUpper-clipLower := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  let nodes := descriptorNodesReference state.layout.routing lower upper height root
  have lengths := congrArg List.length words
  simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
  have bounded : state.arena.contents.table.written+nodes.length≤
      (state.withArena arena hc hb hf).arena.contents.table.written := by dsimp only [nodes];omega
  have reads : ∀ j (inside : j<nodes.length),
      descriptorNodeWord (state.withArena arena hc hb hf) (state.arena.contents.table.written+j)=(nodes[j]'inside).val := by
    intro j inside
    have read := descriptorNodeWord_appended (state.withArena arena hc hb hf) state.arena.contents.words nodes words j inside
    rw [SFMNodePrefixColumn.words_length] at read
    exact read
  have stream := descriptorRefreshWork_stream (state.withArena arena hc hb hf) clipLower clipUpper
    state.arena.contents.table.written nodes bounded reads
  rw [stream,clippedNodeWidths_sum_eq]
  exact descriptorFilteredWidths_le state.layout.routing lower upper height root base clipLower clipUpper tree

end RegisterDyadicState
end SSSP.Primitives
