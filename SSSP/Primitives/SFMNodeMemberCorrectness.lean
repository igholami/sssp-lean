import SSSP.Primitives.SFMNodeMemberUpdate
import SSSP.Primitives.SFMNodeMinimumCorrectness

/-! A position's physical node pointer covers that position and names a
correct stored node minimum. Refresh establishes this by actual range stores
and preserves it for every other position. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace RegisterDyadicState

def NodeMemberCorrect {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (i : Fin slots) : Prop :=
  (state.layout.lower.view (state.nodeOf.view i)).val ≤ i.val ∧
  i.val < (state.layout.upper.view (state.nodeOf.view i)).val ∧
  NodeMinimumCorrect state (state.nodeOf.view i)

theorem refreshNode_member_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val < (state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val ≤ slots) (i : Fin slots)
    (inside : (state.layout.lower.view node).val ≤ i.val ∧ i.val < (state.layout.upper.view node).val) :
    NodeMemberCorrect (state.refreshNode node proper bounded).val i := by
  unfold NodeMemberCorrect
  rw [refreshNode_member,if_pos inside]
  refine ⟨inside.1,inside.2,?_⟩
  exact state.refreshNode_correct node proper bounded

theorem refreshNode_preserves_member {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val < (state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val ≤ slots) (i : Fin slots)
    (correct : NodeMemberCorrect state i) :
    NodeMemberCorrect (state.refreshNode node proper bounded).val i := by
  by_cases inside : (state.layout.lower.view node).val ≤ i.val ∧ i.val < (state.layout.upper.view node).val
  · exact state.refreshNode_member_correct node proper bounded i inside
  · unfold NodeMemberCorrect
    rw [refreshNode_member,if_neg inside]
    refine ⟨correct.1,correct.2.1,?_⟩
    by_cases same : node=state.nodeOf.view i
    · rw [←same]
      exact state.refreshNode_correct node proper bounded
    · exact state.refreshNode_preserves_minimum node (state.nodeOf.view i) same proper bounded correct.2.2

end RegisterDyadicState
end SSSP.Primitives
