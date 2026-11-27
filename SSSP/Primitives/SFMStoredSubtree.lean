import SSSP.Primitives.SFMDescriptorCoverage

/-! Mathematical ancestry in a completed stored binary routing tree.
Traversal never evaluates this relation; it certifies uniqueness of the
physical node representing an interval. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace DyadicRoutingColumns

def StoredDescendant {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root : Fin nodes) : ℕ→Fin nodes→Prop
  | 0,node=>node=root
  | height+1,node=>node=root ∨ StoredDescendant routing (routing.left.view root) height node ∨
      StoredDescendant routing (routing.right.view root) height node

theorem storedDescendant_bounds {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root node : Fin nodes) (base height : ℕ)
    (tree : routing.CompleteTree root base height) (descendant : routing.StoredDescendant root height node) :
    base ≤ (routing.lower.view node).val ∧ (routing.lower.view node).val < (routing.upper.view node).val ∧
      (routing.upper.view node).val ≤ base+2^height := by
  induction height generalizing root base with
  | zero=>
    change node=root at descendant
    subst node
    have bounds:=tree.bounds
    have positive:=Nat.two_pow_pos 0
    omega
  | succ height ih=>
    change node=root ∨ _ ∨ _ at descendant
    have positive:=Nat.two_pow_pos height
    have split : 2^(height+1)=2*2^height := by rw [pow_succ];omega
    rcases descendant with rfl|left|right
    · have bounds:=tree.bounds
      omega
    · have bounds:=ih (routing.left.view root) base tree.2.2.2.2.1 left
      omega
    · have bounds:=ih (routing.right.view root) (base+2^height) tree.2.2.2.2.2 right
      omega

theorem descriptorNodes_descendant {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root node : Fin nodes)
    (lower upper height : ℕ) (member : node∈descriptorNodesReference routing lower upper height root) :
    routing.StoredDescendant root height node := by
  induction height generalizing root with
  | zero=>
    rw [descriptorNodesReference] at member
    split_ifs at member
    · simp at member
    · simp at member
    · exact List.mem_singleton.mp member
  | succ height ih=>
    rw [descriptorNodesReference] at member
    split_ifs at member
    · simp at member
    · simp at member
    · exact Or.inl (List.mem_singleton.mp member)
    · rcases List.mem_append.mp member with left|right
      · exact Or.inr (Or.inl (ih (routing.left.view root) left))
      · exact Or.inr (Or.inr (ih (routing.right.view root) right))

theorem storedDescendant_interval_injective {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root u v : Fin nodes) (base height : ℕ)
    (tree : routing.CompleteTree root base height)
    (uReach : routing.StoredDescendant root height u) (vReach : routing.StoredDescendant root height v)
    (lowerEq : routing.lower.view u=routing.lower.view v)
    (upperEq : routing.upper.view u=routing.upper.view v) : u=v := by
  induction height generalizing root base with
  | zero=>exact uReach.trans vReach.symm
  | succ height ih=>
    change u=root ∨ _ ∨ _ at uReach
    change v=root ∨ _ ∨ _ at vReach
    have positive:=Nat.two_pow_pos height
    have split : 2^(height+1)=2*2^height := by rw [pow_succ];omega
    have lows:=congrArg Fin.val lowerEq
    have highs:=congrArg Fin.val upperEq
    rcases uReach with uRoot|uLeft|uRight
    · subst u
      rcases vReach with vRoot|vLeft|vRight
      · subst v
        rfl
      · have child:=routing.storedDescendant_bounds (routing.left.view root) v base height tree.2.2.2.2.1 vLeft
        have parent:=tree.bounds
        omega
      · have child:=routing.storedDescendant_bounds (routing.right.view root) v (base+2^height) height tree.2.2.2.2.2 vRight
        have parent:=tree.bounds
        omega
    · rcases vReach with vRoot|vLeft|vRight
      · subst v
        have child:=routing.storedDescendant_bounds (routing.left.view root) u base height tree.2.2.2.2.1 uLeft
        have parent:=tree.bounds
        omega
      · exact ih (routing.left.view root) base tree.2.2.2.2.1 uLeft vLeft
      · have first:=routing.storedDescendant_bounds (routing.left.view root) u base height tree.2.2.2.2.1 uLeft
        have second:=routing.storedDescendant_bounds (routing.right.view root) v (base+2^height) height tree.2.2.2.2.2 vRight
        omega
    · rcases vReach with vRoot|vLeft|vRight
      · subst v
        have child:=routing.storedDescendant_bounds (routing.right.view root) u (base+2^height) height tree.2.2.2.2.2 uRight
        have parent:=tree.bounds
        omega
      · have first:=routing.storedDescendant_bounds (routing.right.view root) u (base+2^height) height tree.2.2.2.2.2 uRight
        have second:=routing.storedDescendant_bounds (routing.left.view root) v base height tree.2.2.2.2.1 vLeft
        omega
      · exact ih (routing.right.view root) (base+2^height) tree.2.2.2.2.2 uRight vRight

end DyadicRoutingColumns
end SSSP.Primitives
