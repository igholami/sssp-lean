import SSSP.Primitives.SFMStoredSubtree

/-! Numeric separation of the actual retained preorder node handles. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace DyadicRoutingColumns

theorem storedDescendant_preorder {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root node : Fin nodes) (base height : ℕ)
    (tree : routing.CompleteTree root base height) (descendant : routing.StoredDescendant root height node) :
    root.val≤node.val ∧ node.val<root.val+(2*2^height-1) := by
  induction height generalizing root base with
  | zero =>
    change node=root at descendant
    subst node
    simp
  | succ height ih =>
    change node=root ∨ _ ∨ _ at descendant
    have positive:=Nat.two_pow_pos height
    have split : 2^(height+1)=2*2^height := by rw [pow_succ];omega
    rcases descendant with same|left|right
    · subst node
      rw [split]
      omega
    · have bounds:=ih (routing.left.view root) base tree.2.2.2.2.1 left
      have position:=tree.2.2.1
      rw [split]
      omega
    · have bounds:=ih (routing.right.view root) (base+2^height) tree.2.2.2.2.2 right
      have position:=tree.2.2.2.1
      rw [split] at position ⊢
      omega

theorem descriptorNodes_preorder {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root node : Fin nodes)
    (lower upper base height : ℕ) (tree : routing.CompleteTree root base height)
    (member : node∈descriptorNodesReference routing lower upper height root) :
    root.val≤node.val ∧ node.val<root.val+(2*2^height-1) :=
  routing.storedDescendant_preorder root node base height tree
    (routing.descriptorNodes_descendant root node lower upper height member)

end DyadicRoutingColumns
end SSSP.Primitives
