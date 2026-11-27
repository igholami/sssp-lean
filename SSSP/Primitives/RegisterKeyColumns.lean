import SSSP.Primitives.RegisterKeyEntry
import SSSP.Primitives.RetainedScalarArray

/-! Retained scalar-column storage for signed split--findmin keys.
Each table has an actual arena span and an ownership permission in the ambient
live inventory. Semantic interpretation is a proof view, never a lookup callback.
-/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure RegisterKeyColumns (capacity slots k : ℕ) (live : List (ScalarSpan capacity)) where
  finite : RetainedScalarArray capacity Bool slots
  positive : RetainedScalarArray capacity ℝ slots
  negative : RetainedScalarArray capacity ℝ slots
  index : RetainedScalarArray capacity ℕ slots
  finite_owned : ScalarArrayOwnership live finite
  positive_owned : ScalarArrayOwnership live positive
  negative_owned : ScalarArrayOwnership live negative
  index_owned : ScalarArrayOwnership live index
  disjoint : [finite.span, positive.span, negative.span, index.span].Pairwise ScalarSpan.Disjoint
  index_bound : ∀ i (hi : i < slots), index.cells[i]'(by rw [index.size_eq]; exact hi) < k

namespace RegisterKeyColumns

/-- Specification-only view of four already retained scalar cells. -/
def entry {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (i : Fin slots) : RegisterKeyEntry k := {
  value := if columns.finite.cells[i.val]'(by rw [columns.finite.size_eq]; exact i.isLt) then
      some (columns.positive.cells[i.val]'(by rw [columns.positive.size_eq]; exact i.isLt),
        columns.negative.cells[i.val]'(by rw [columns.negative.size_eq]; exact i.isLt))
    else none
  idx := ⟨columns.index.cells[i.val]'(by rw [columns.index.size_eq]; exact i.isLt),
    columns.index_bound i.val i.isLt⟩ }

theorem index_polynomial_bound {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (columns : RegisterKeyColumns capacity slots k live) (i : Fin slots) :
    (columns.entry i).idx.val < k := (columns.entry i).idx.isLt

end RegisterKeyColumns
end SSSP.Primitives
