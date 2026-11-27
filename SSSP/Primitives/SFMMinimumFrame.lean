import SSSP.Primitives.SFMDescriptorFinishFrame
import SSSP.Primitives.SFMNodeMinimumWord

/-! Readonly-key/cache frame facts for descriptor metadata updates. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace RegisterDyadicState

theorem ArenaOnlyUpdate.minimum_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : ArenaOnlyUpdate before after)
    (target : ℕ) (correct : NodeMinimumWordCorrect before target) : NodeMinimumWordCorrect after target := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  exact correct

theorem OwnerOnlyUpdate.minimum_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : OwnerOnlyUpdate before after)
    (target : ℕ) (correct : NodeMinimumWordCorrect before target) : NodeMinimumWordCorrect after target := by
  rcases frame with ⟨owners,span,rfl⟩
  exact correct

theorem DescriptorFinishUpdate.minimum_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} {id : Fin slots} {high : Fin (slots+1)}
    (frame : DescriptorFinishUpdate before after id high)
    (target : ℕ) (correct : NodeMinimumWordCorrect before target) : NodeMinimumWordCorrect after target := by
  rcases frame with ⟨owned,owners,best,rfl⟩
  exact owners.minimum_correct target correct

end RegisterDyadicState
end SSSP.Primitives
