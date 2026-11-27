import SSSP.Primitives.SFMPackedComponentParameters
import SSSP.Primitives.SFMComponentRoutingFrame
import SSSP.Primitives.SFMRebuildComponentFrame
import SSSP.Primitives.SFMInitializedComponentNodeBounds
import SSSP.Primitives.SFMComponentPrefixFrame

/-! Complete semantic invariant for the initialized prefix of actual packed
components. Its words, products and endpoints are proof-only observations. -/
set_option autoImplicit false
namespace SSSP.Primitives

structure PackedComponentPrefix {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (parameters : SFMPackedComponentParameters) (count : ℕ) : Prop where
  components : ∀q : ℕ,q<count→ ∃id : Fin slots,∃high : Fin (slots+1),
    id.val=q*parameters.width ∧ high.val=min (q*parameters.width+parameters.width) slots ∧
    state.ComponentCorrect id high ∧
    ∀i : Fin slots,id.val≤ i.val→ i.val<high.val→
      q*parameters.nodeCount≤ (state.nodeOf.view i).val ∧
      (state.nodeOf.view i).val<(q+1)*parameters.nodeCount

namespace PackedComponentPrefix

theorem empty {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (parameters : SFMPackedComponentParameters) :
    PackedComponentPrefix state parameters 0 :=
  ⟨fun q h=>False.elim (Nat.not_lt_zero q h)⟩

end PackedComponentPrefix
end SSSP.Primitives
