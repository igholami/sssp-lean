import SSSP.Primitives.SFMStateDescriptorCorrectness
import SSSP.Primitives.SFMOwnerFoldCorrectness
import SSSP.Primitives.SFMNodeMinimumCorrectness
import SSSP.Primitives.SFMDescriptorCacheCorrectness

/-! Proof-only layout equalities for the physical frame mutations. Root and
node handles can be transported through these equalities without recomputing
routing or allocating another tree. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace RegisterDyadicState

theorem ArenaOnlyUpdate.layout_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : ArenaOnlyUpdate before after) :
    after.layout=before.layout := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  rfl

theorem OwnerOnlyUpdate.layout_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : OwnerOnlyUpdate before after) :
    after.layout=before.layout := by
  rcases frame with ⟨owners,span,rfl⟩
  rfl

theorem NodeColumnsUpdate.layout_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after) :
    after.layout=before.layout := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

theorem storeDescriptorCache_layout {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (best : RegisterKeyEntry k) :
    (state.storeDescriptorCache id high best).val.layout=state.layout := rfl

end RegisterDyadicState
end SSSP.Primitives
