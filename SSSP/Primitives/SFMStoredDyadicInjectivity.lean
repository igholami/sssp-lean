import SSSP.Primitives.SFMStoredDyadicGeometry
import SSSP.Primitives.SFMStoredSubtree

/-! A stored interval has one physical node in a completed routing tree.
This lets the paper's decomposition reuse statement transfer back to cached
physical node IDs, rather than identifying nodes by real-weight equality. -/
set_option autoImplicit false
namespace SSSP.Primitives

private theorem alignedGhost_bounds {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (node : Fin nodes) (height idx : ℕ)
    (tree : routing.CompleteTree node (idx*2^height) height) :
    (storedDyadicNode routing node).lo=(routing.lower.view node).val ∧
      (storedDyadicNode routing node).hi=(routing.upper.view node).val := by
  rw [storedDyadicNode_aligned routing node height idx tree]
  have bounds:=tree.bounds
  constructor
  · exact bounds.1.symm
  · change (idx+1)*2^height=(routing.upper.view node).val
    rw [bounds.2]
    ring

theorem storedDescendant_ghost_bounds {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root node : Fin nodes) (height idx : ℕ)
    (tree : routing.CompleteTree root (idx*2^height) height)
    (descendant : routing.StoredDescendant root height node) :
    (storedDyadicNode routing node).lo=(routing.lower.view node).val ∧
      (storedDyadicNode routing node).hi=(routing.upper.view node).val := by
  induction height generalizing root idx with
  | zero=>
    change node=root at descendant
    subst node
    exact alignedGhost_bounds routing root 0 idx tree
  | succ height ih=>
    change node=root ∨ _ ∨ _ at descendant
    rcases descendant with same|left|right
    · subst node
      exact alignedGhost_bounds routing root (height+1) idx tree
    · have child:=tree.2.2.2.2.1
      have aligned : idx*2^(height+1)=(2*idx)*2^height := by rw [pow_succ];ring
      rw [aligned] at child
      exact ih (routing.left.view root) (2*idx) child left
    · have child:=tree.2.2.2.2.2
      have aligned : idx*2^(height+1)+2^height=(2*idx+1)*2^height := by rw [pow_succ];ring
      rw [aligned] at child
      exact ih (routing.right.view root) (2*idx+1) child right

theorem storedDescriptorNodes_injective {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root u v : Fin nodes)
    (height idx lower₁ upper₁ lower₂ upper₂ : ℕ)
    (tree : routing.CompleteTree root (idx*2^height) height)
    (uMember : u∈descriptorNodesReference routing lower₁ upper₁ height root)
    (vMember : v∈descriptorNodesReference routing lower₂ upper₂ height root)
    (same : storedDyadicNode routing u=storedDyadicNode routing v) : u=v := by
  have uReach:=routing.descriptorNodes_descendant root u lower₁ upper₁ height uMember
  have vReach:=routing.descriptorNodes_descendant root v lower₂ upper₂ height vMember
  have uBounds:=storedDescendant_ghost_bounds routing root u height idx tree uReach
  have vBounds:=storedDescendant_ghost_bounds routing root v height idx tree vReach
  have lowerEq : routing.lower.view u=routing.lower.view v := by
    apply Fin.ext
    exact uBounds.1.symm.trans ((congrArg DyadicNode.lo same).trans vBounds.1)
  have upperEq : routing.upper.view u=routing.upper.view v := by
    apply Fin.ext
    exact uBounds.2.symm.trans ((congrArg DyadicNode.hi same).trans vBounds.2)
  exact routing.storedDescendant_interval_injective root u v (idx*2^height) height tree uReach vReach lowerEq upperEq

end SSSP.Primitives
