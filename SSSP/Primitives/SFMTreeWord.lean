import SSSP.Primitives.SFMStateRouting

/-! Proof-only routing geometry indexed by stored node words. Unlike a Fin
parameter outside the predicate, this view transports directly through layout
preservation without reconstructing or computing any root at runtime. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace RegisterDyadicLayout

def CompleteTreeWord {capacity slots : ℕ} {live : List (ScalarSpan capacity)}
    (layout : RegisterDyadicLayout capacity slots live) (root base height : ℕ) : Prop :=
  ∀ bound : root<layout.nodes,layout.routing.CompleteTree ⟨root,bound⟩ base height

theorem completeTreeWord_of_tree {capacity slots : ℕ} {live : List (ScalarSpan capacity)}
    (layout : RegisterDyadicLayout capacity slots live) (root : Fin layout.nodes) (base height : ℕ)
    (tree : layout.routing.CompleteTree root base height) : layout.CompleteTreeWord root.val base height := by
  intro bound
  exact tree

end RegisterDyadicLayout
end SSSP.Primitives
