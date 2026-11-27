import SSSP.Primitives.SFMDescriptorMinimumPreservation
import SSSP.Primitives.SFMDescriptorRefreshSuccess

/-! Total word views and interval predicates for the retained descriptor loop.
They occur only in proofs and never construct executable lookup callbacks. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace RegisterDyadicState

noncomputable def descriptorNodeWord {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : ℕ) : ℕ :=
  if readable : position<state.arena.contents.table.written then
    (descriptorNodeAt state position readable).val else 0

theorem NodeColumnsUpdate.descriptorNodeWord {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after)
    (position : ℕ) : descriptorNodeWord after position=descriptorNodeWord before position := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

def DescriptorRangeInside {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor remaining : ℕ)
    (bounded : cursor+remaining≤state.arena.contents.table.written) : Prop :=
  ∀ j (hj : cursor≤j) (hi : j<cursor+remaining),
    clipLower≤(state.layout.lower.view (descriptorNodeAt state j (by omega))).val ∧
    (state.layout.upper.view (descriptorNodeAt state j (by omega))).val≤clipUpper

theorem NodeColumnsUpdate.rangeInside {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after)
    (clipLower clipUpper cursor count : ℕ) (beforeBound : cursor+count≤before.arena.contents.table.written)
    (afterBound : cursor+count≤after.arena.contents.table.written)
    (valid : DescriptorRangeInside before clipLower clipUpper cursor count beforeBound) :
    DescriptorRangeInside after clipLower clipUpper cursor count afterBound := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  exact valid

end RegisterDyadicState
end SSSP.Primitives
