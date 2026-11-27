import SSSP.Primitives.RetainedAugmentedEuler

/-! Arena accounting after releasing the private Euler stack columns. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedAugmentedEuler
variable {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    {tree : RetainedAugmentedTree forest before live}

theorem tour_cursor (traversal : RetainedAugmentedEuler tree) :
    traversal.tour.after.cursor=tree.after.cursor+4*tree.sizeWord+9 :=by
  rw [traversal.tour.cursor_eq,traversal.tour.column.span.limit_eq,
    traversal.tour.column.span.payload_eq,traversal.tour.header_eq,
    traversal.childLists.cursor_eq,traversal.childLists.keyCount_eq,
    traversal.tour.column.span_length_eq,traversal.tour.total_eq]
  have positive : 0<tree.sizeWord :=by rw [tree.size_eq];omega
  omega
end SSSP.Primitives.RetainedAugmentedEuler
