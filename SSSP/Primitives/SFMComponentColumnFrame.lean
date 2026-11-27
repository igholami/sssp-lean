import SSSP.Primitives.SFMComponentCorrectness
import SSSP.Primitives.SFMDescriptorRefreshBefore

/-! Transfer the complete component invariant through actual column writes.
For an earlier component, clipping keeps its physical member pointers fixed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem ArenaOnlyUpdate.component_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : ArenaOnlyUpdate before after)
    {id : Fin slots} {high : Fin (slots+1)} (correct : ComponentCorrect before id high) :
    ComponentCorrect after id high := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  exact ⟨correct.high_eq,correct.member,correct.owner,correct.attained,correct.minimum⟩

theorem NodeColumnsUpdate.component_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after)
    {id : Fin slots} {high : Fin (slots+1)} (correct : ComponentCorrect before id high)
    (members : ∀i : Fin slots,id.val≤ i.val→ i.val<high.val→ NodeMemberCorrect after i)
    (pointers : ∀i : Fin slots,id.val≤ i.val→ i.val<high.val→
      (after.nodeOf.view i).val=(before.nodeOf.view i).val) :
    ComponentCorrect after id high := by
  rcases frame with ⟨minimum,memberColumn,hf,hp,hn,hi,hm,rfl⟩
  refine ⟨correct.high_eq,members,?_,correct.attained,correct.minimum⟩
  intro i lower upper
  have same : memberColumn.view i=before.nodeOf.view i:=Fin.ext (pointers i lower upper)
  rw [descId_val]
  change before.nodeOwner.view (memberColumn.view i)=id
  rw [same]
  simpa only [descId_val] using correct.owner i lower upper

theorem NodeColumnsUpdate.written_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after) :
    after.arena.contents.table.written=before.arena.contents.table.written := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

theorem NodeColumnsUpdate.begin_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after) (i : Fin slots) :
    (after.arena.begin.view i).val=(before.arena.begin.view i).val := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

theorem NodeColumnsUpdate.finish_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after) (i : Fin slots) :
    (after.arena.finish.view i).val=(before.arena.finish.view i).val := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

theorem refreshDescriptorNodes_component_before {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor remaining : ℕ)
    (bounded : cursor+remaining≤ state.arena.contents.table.written)
    (id : Fin slots) (high : Fin (slots+1)) (correct : ComponentCorrect state id high)
    (earlier : high.val≤ clipLower)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.refreshDescriptorNodes clipLower clipUpper cursor remaining bounded).val=some updated) :
    ComponentCorrect updated id high := by
  apply (state.refreshDescriptorNodes_update clipLower clipUpper cursor remaining bounded updated run).component_correct correct
  · intro i lower upper
    exact state.refreshDescriptorNodes_preserves_member clipLower clipUpper cursor remaining bounded i updated run
      (correct.member i lower upper)
  · intro i lower upper
    exact state.refreshDescriptorNodes_member_before clipLower clipUpper cursor remaining bounded i (by omega) updated run

end RegisterDyadicState
end SSSP.Primitives
