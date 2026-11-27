import Mathlib.Tactic
set_option autoImplicit false
namespace SSSP.Auxiliary

/-- A cell reached while an inclusive deadline is live lies at most one
cell beyond the whole-width portion of the registered lifetime. -/
theorem owner_live_cell_index_le (q z L : ℝ) (hq : 0 < q) (hL : 0 ≤ L)
    (base j : ℕ) (hz : z < ((base : ℝ) + 1) * q)
    (hj : (j : ℝ) * q ≤ z + L) :
    j ≤ base + Nat.floor (L / q) + 1 := by
  have hr : (j : ℝ) < (base : ℝ) + L / q + 1 := by
    have hd : L / q * q = L := div_mul_cancel₀ L (ne_of_gt hq)
    nlinarith
  have hu := Nat.lt_floor_add_one (L / q)
  have hcast : (j : ℝ) < ((base + Nat.floor (L / q) + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hn : j < base + Nat.floor (L / q) + 2 := by exact_mod_cast hcast
  omega

/-- Distinct grid cells processed by one registered atom have the paper's
`floor(L/q)+2` bound, provided each reached cell starts before its deadline. -/
theorem owner_live_cells_card_le (cells : Finset ℕ) (q z L : ℝ)
    (hq : 0 < q) (hL : 0 ≤ L) (base : ℕ)
    (hz : z < ((base : ℝ) + 1) * q)
    (hlower : ∀ j ∈ cells, base ≤ j)
    (hlive : ∀ j ∈ cells, (j : ℝ) * q ≤ z + L) :
    cells.card ≤ Nat.floor (L / q) + 2 := by
  have hsub : cells ⊆ Finset.Icc base (base + Nat.floor (L / q) + 1) := by
    intro j hj
    exact Finset.mem_Icc.mpr ⟨hlower j hj,
      owner_live_cell_index_le q z L hq hL base j hz (hlive j hj)⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  omega

/-- The finite lease supplied by a genuine split boundary offer. This bound
uses the offered value itself, not a cost assumption about future queries. -/
theorem owner_run_lease_upper (q z L gap : ℝ) (hq : 0 < q)
    (hL : 0 ≤ L) (hg : 0 ≤ gap) (base : ℕ)
    (hz : z ≤ ((base : ℝ) + 1) * q) :
    max (((base : ℝ) + 1) * q) (z + L + gap) ≤
      ((base : ℝ) + 1) * q + L + gap := by
  apply max_le
  · linarith
  · linarith

/-- Any failed query before a split-run lease expires is contained in a
bounded interval of width-calendar indices. -/
theorem owner_failed_run_index_le (q z L gap : ℝ) (hq : 0 < q)
    (hL : 0 ≤ L) (hg : 0 ≤ gap) (base j : ℕ)
    (hz : z ≤ ((base : ℝ) + 1) * q)
    (hlease : ((j : ℝ) + 1) * q ≤ max (((base : ℝ) + 1) * q) (z + L + gap)) :
    j ≤ base + Nat.floor ((L + gap) / q) := by
  have hu := owner_run_lease_upper q z L gap hq hL hg base hz
  have hr : (j : ℝ) ≤ (base : ℝ) + (L + gap) / q := by
    have hd : (L + gap) / q * q = L + gap := div_mul_cancel₀ _ (ne_of_gt hq)
    nlinarith
  have hn := Nat.le_floor hr
  rw [add_comm, Nat.floor_add_natCast (div_nonneg (by linarith) hq.le)] at hn
  omega

theorem owner_failed_run_cells_card_le (cells : Finset ℕ) (q z L gap : ℝ)
    (hq : 0 < q) (hL : 0 ≤ L) (hg : 0 ≤ gap) (base : ℕ)
    (hz : z ≤ ((base : ℝ) + 1) * q)
    (hlower : ∀ j ∈ cells, base ≤ j)
    (hlease : ∀ j ∈ cells,
      ((j : ℝ) + 1) * q ≤ max (((base : ℝ) + 1) * q) (z + L + gap)) :
    cells.card ≤ Nat.floor ((L + gap) / q) + 1 := by
  have hsub : cells ⊆ Finset.Icc base (base + Nat.floor ((L + gap) / q)) := by
    intro j hj
    exact Finset.mem_Icc.mpr ⟨hlower j hj,
      owner_failed_run_index_le q z L gap hq hL hg base j hz (hlease j hj)⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  omega

end SSSP.Auxiliary
