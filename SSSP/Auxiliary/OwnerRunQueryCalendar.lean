import SSSP.Auxiliary.OwnerCalendarCounting
import SSSP.Evaluation.SlotDefs
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Evaluation

/-- A real upper offer bounds the right endpoint of an unsuccessful genuine
query, once the unopened-run frontier has been established. -/
theorem owner_failed_query_lease (left right offer : ℝ) (key : WithTop ℝ)
    (hlower : (left : WithTop ℝ) ≤ key) (hupper : key ≤ (offer : WithTop ℝ))
    (hfailed : (checkDue left right ⊤ key).val = none) : right ≤ offer := by
  by_contra hnot
  have hlt : offer < right := lt_of_not_ge hnot
  cases key with
  | top => exact (WithTop.coe_ne_top : (offer : WithTop ℝ) ≠ ⊤) (top_unique hupper)
  | coe value =>
    have hd := ((checkDue_spec left right ⊤ (value : WithTop ℝ)).1 value).mpr
      ⟨rfl,WithTop.coe_le_coe.mp hlower,
        (WithTop.coe_le_coe.mp hupper).trans_lt hlt,le_top⟩
    rw [hfailed] at hd
    cases hd

/-- Distinct unsuccessful queries of a split run consume only the calendar
cells covered by its genuine boundary offer. The keys are the values actually
queried and may decrease between calls. -/
theorem owner_failed_run_queries_card_le (cells : Finset ℕ) (q z L gap : ℝ)
    (hq : 0 < q) (hL : 0 ≤ L) (hg : 0 ≤ gap) (base : ℕ)
    (hz : z ≤ ((base : ℝ) + 1) * q) (key : ℕ → WithTop ℝ)
    (hlower : ∀ j ∈ cells, base ≤ j)
    (hfrontier : ∀ j ∈ cells, ((j : ℝ) * q : WithTop ℝ) ≤ key j)
    (hbound : ∀ j ∈ cells,
      key j ≤ (max (((base : ℝ) + 1) * q) (z + L + gap) : WithTop ℝ))
    (hfailed : ∀ j ∈ cells,
      (checkDue ((j : ℝ) * q) (((j : ℝ) + 1) * q) ⊤ (key j)).val = none) :
    cells.card ≤ Nat.floor ((L + gap) / q) + 1 := by
  apply owner_failed_run_cells_card_le cells q z L gap hq hL hg base hz hlower
  intro j hj
  exact owner_failed_query_lease _ _ _ (key j) (hfrontier j hj) (hbound j hj) (hfailed j hj)

end SSSP.Auxiliary
