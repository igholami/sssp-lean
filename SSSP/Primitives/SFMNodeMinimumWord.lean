import SSSP.Primitives.SFMNodeMinimumCorrectness

/-! Nat-indexed semantic invariants avoid recomputing or re-enumerating routing
handles when physical frame updates preserve the node domain. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

def NodeMinimumWordCorrect {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : ℕ) : Prop :=
  ∀ bound : node<state.layout.nodes,NodeMinimumCorrect state ⟨node,bound⟩

theorem refreshNode_word_correct {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    NodeMinimumWordCorrect (state.refreshNode node proper bounded).val node.val := by
  intro bound
  exact state.refreshNode_correct node proper bounded

theorem refreshNode_preserves_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) (target : ℕ)
    (correct : NodeMinimumWordCorrect state target) :
    NodeMinimumWordCorrect (state.refreshNode node proper bounded).val target := by
  intro bound
  let other : Fin state.layout.nodes := ⟨target,bound⟩
  by_cases same : node=other
  · change NodeMinimumCorrect (state.refreshNode node proper bounded).val other
    exact Eq.mp (congrArg (fun queried : Fin state.layout.nodes =>
      NodeMinimumCorrect (state.refreshNode node proper bounded).val queried) same)
      (state.refreshNode_correct node proper bounded)
  · exact state.refreshNode_preserves_minimum node other same proper bounded (correct bound)

end RegisterDyadicState
end SSSP.Primitives
