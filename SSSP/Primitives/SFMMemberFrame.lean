import SSSP.Primitives.SFMDescriptorFinishFrame
import SSSP.Primitives.SFMNodeMemberCorrectness

/-! Descriptor-prefix, owner and component-cache writes preserve physical
member pointers and their node minima. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace RegisterDyadicState

theorem ArenaOnlyUpdate.member_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : ArenaOnlyUpdate before after)
    (i : Fin slots) (correct : NodeMemberCorrect before i) : NodeMemberCorrect after i := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  exact correct

theorem OwnerOnlyUpdate.member_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : OwnerOnlyUpdate before after)
    (i : Fin slots) (correct : NodeMemberCorrect before i) : NodeMemberCorrect after i := by
  rcases frame with ⟨owners,span,rfl⟩
  exact correct

theorem DescriptorFinishUpdate.member_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} {id : Fin slots} {high : Fin (slots+1)}
    (frame : DescriptorFinishUpdate before after id high)
    (i : Fin slots) (correct : NodeMemberCorrect before i) : NodeMemberCorrect after i := by
  rcases frame with ⟨owned,owners,best,rfl⟩
  have middle := owners.member_correct i correct
  exact middle


theorem DescriptorFinishUpdate.member_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} {id : Fin slots} {high : Fin (slots+1)}
    (frame : DescriptorFinishUpdate before after id high) (i : Fin slots) :
    (after.nodeOf.view i).val=(before.nodeOf.view i).val := by
  rcases frame with ⟨owned,owners,best,rfl⟩
  rcases owners with ⟨column,span,rfl⟩
  rfl

end RegisterDyadicState
end SSSP.Primitives
