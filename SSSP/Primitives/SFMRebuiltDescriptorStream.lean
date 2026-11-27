import SSSP.Primitives.SFMComponentRebuildStages
import SSSP.Primitives.SFMComponentPrefixGrowth

/-! The descriptor slice of a returned physical component is exactly the
stream appended by its executed traversal. Lists in these statements are
only erased views of the retained scalar prefix, never runtime replacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem NodeColumnsUpdate.descriptor_words {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state updated : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate state updated) :
    updated.arena.contents.words=state.arena.contents.words := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

theorem NodeColumnsUpdate.descriptor_begin_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state updated : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate state updated) (id : Fin slots) :
    (updated.arena.begin.view id).val=(state.arena.begin.view id).val := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

theorem NodeColumnsUpdate.descriptor_finish_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state updated : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate state updated) (id : Fin slots) :
    (updated.arena.finish.view id).val=(state.arena.finish.view id).val := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

theorem DescriptorFinishUpdate.descriptor_words {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state updated : RegisterDyadicState capacity slots k live} {id : Fin slots} {high : Fin (slots+1)}
    (frame : DescriptorFinishUpdate state updated id high) :
    updated.arena.contents.words=state.arena.contents.words := by
  rcases frame with ⟨owned,owners,best,rfl⟩
  rcases owners with ⟨ownerColumn,span,rfl⟩
  rfl

theorem DescriptorFinishUpdate.descriptor_begin_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state updated : RegisterDyadicState capacity slots k live} {id : Fin slots} {high : Fin (slots+1)}
    (frame : DescriptorFinishUpdate state updated id high) (other : Fin slots) :
    (updated.arena.begin.view other).val=(state.arena.begin.view other).val := by
  rcases frame with ⟨owned,owners,best,rfl⟩
  rcases owners with ⟨ownerColumn,span,rfl⟩
  rfl

theorem DescriptorFinishUpdate.descriptor_finish_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {state updated : RegisterDyadicState capacity slots k live} {id : Fin slots} {high : Fin (slots+1)}
    (frame : DescriptorFinishUpdate state updated id high) (other : Fin slots) :
    (updated.arena.finish.view other).val=(state.arena.finish.view other).val := by
  rcases frame with ⟨owned,owners,best,rfl⟩
  rcases owners with ⟨ownerColumn,span,rfl⟩
  rfl

theorem rebuildComponent_descriptor_stream {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+(2*height+1)≤ state.arenaCapacity)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).val=some updated) :
    (updated.arena.contents.words.drop (updated.arena.begin.view id).val).take
        ((updated.arena.finish.view id).val-(updated.arena.begin.view id).val)=
      (descriptorNodesReference state.layout.routing id.val high.val height root).map Fin.val := by
  obtain ⟨stages⟩:=state.rebuildComponent_stages id high root fuel tree fuel_eq clipLower clipUpper space updated run
  have finalFrame:=stages.refreshed.finishDescriptor_frame id high updated stages.finish_run
  have words:=finalFrame.descriptor_words.trans (stages.refresh_frame.descriptor_words.trans stages.words)
  have beginAt:=(finalFrame.descriptor_begin_word id).trans
    ((stages.refresh_frame.descriptor_begin_word id).trans stages.begin_eq)
  have finishAt:=(finalFrame.descriptor_finish_word id).trans
    ((stages.refresh_frame.descriptor_finish_word id).trans stages.finish_eq)
  have lengths:=congrArg List.length stages.words
  simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
  have count : stages.extended.arena.contents.table.written-state.arena.contents.table.written=
      (descriptorNodesReference state.layout.routing id.val high.val height root).length := by omega
  rw [words,beginAt,finishAt,count,←SFMNodePrefixColumn.words_length state.arena.contents,List.drop_append_length]
  simpa only [List.length_map] using
    List.take_length (l:=((descriptorNodesReference state.layout.routing id.val high.val height root).map Fin.val))

end RegisterDyadicState
end SSSP.Primitives
