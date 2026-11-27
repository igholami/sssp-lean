import SSSP.Primitives.SFMStoredRoutingTree

/-! Routing-handle transport is erased type conversion, not a runtime tree
reconstruction or integer conversion. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace RegisterDyadicLayout

@[inline] def castNode {capacity slots : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicLayout capacity slots live} (eq : after=before)
    (root : Fin before.nodes) : Fin after.nodes :=
  ⟨root.val,by rw [eq];exact root.isLt⟩

theorem castNode_tree {capacity slots : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicLayout capacity slots live} (eq : after=before)
    (root : Fin before.nodes) (base height : ℕ)
    (tree : before.routing.CompleteTree root base height) :
    after.routing.CompleteTree (castNode eq root) base height := by
  subst after
  exact tree

end RegisterDyadicLayout
end SSSP.Primitives
