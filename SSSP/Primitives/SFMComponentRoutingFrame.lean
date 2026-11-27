import SSSP.Primitives.SFMMemberRoutingFrame
import SSSP.Primitives.SFMComponentCorrectness

/-! Fresh preorder population preserves the complete prior component cache,
owner and member invariant. The structural separation premise is discharged
by the packed initializer's numeric member bounds. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem populateRouting_preserves_component_before {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (root : Fin state.layout.nodes)
    (lower width : ℕ) (positive : 0<width) (power : ∃ height,width=2^height)
    (interval : lower+width≤ state.layout.padded) (room : root.val+(2*width-1)≤ state.layout.nodes)
    (id : Fin slots) (high : Fin (slots+1)) (correct : ComponentCorrect state id high)
    (earlier : ∀ i : Fin slots,id.val≤ i.val→ i.val<high.val→ (state.nodeOf.view i).val<root.val) :
    ComponentCorrect (state.populateRouting root lower width positive power interval room).val id high := by
  refine ⟨correct.high_eq,?_,correct.owner,correct.attained,correct.minimum⟩
  intro i start finish
  exact state.populateRouting_preserves_member_before root lower width positive power interval room i
    (correct.member i start finish) (earlier i start finish)

end RegisterDyadicState
end SSSP.Primitives
