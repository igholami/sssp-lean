import SSSP.Model.CostModel

namespace SSSP.Primitives
open SSSP.Model

/-- Correctness of the traced lower-bound search on a certified bracket.
The threshold is used only in the proof; runtime branches use `step`. -/
theorem binarySearchAux_correct (step : ℕ → Comp Bool) (target : ℕ)
    (htest : ∀ i, (step i).val = decide (target ≤ i)) :
    ∀ fuel lo hi, lo ≤ target → target ≤ hi → hi - lo < 2 ^ fuel →
      (Comp.binarySearchAux step fuel lo hi).val = target := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo hhi hwidth
    simp only [pow_zero] at hwidth
    simp only [Comp.binarySearchAux, Comp.pure_val]
    omega
  | succ fuel ih =>
    intro lo hi hlo hhi hwidth
    simp only [pow_succ] at hwidth
    simp only [Comp.binarySearchAux, Comp.bind_val', Comp.emit_val]
    by_cases hdone : hi ≤ lo
    · simp only [hdone, decide_true, ↓reduceIte, Comp.pure_val]
      omega
    · simp only [hdone, decide_false, Bool.false_eq_true, ↓reduceIte]
      let mid := (lo + hi) / 2
      have hmidlo : lo ≤ mid := by dsimp [mid]; omega
      have hmidhi : mid < hi := by dsimp [mid]; omega
      have hleft : mid - lo < 2 ^ fuel := by dsimp [mid]; omega
      have hright : hi - (mid + 1) < 2 ^ fuel := by dsimp [mid]; omega
      change (if (step mid).val then Comp.binarySearchAux step fuel lo mid
        else Comp.binarySearchAux step fuel (mid + 1) hi).val = target
      rw [htest mid]
      by_cases hcase : target ≤ mid
      · simp only [hcase, decide_true, ↓reduceIte]
        exact ih lo mid hlo hcase hleft
      · simp only [hcase, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (mid + 1) hi (by omega) hhi hright

/-- Search a certified neighborhood of a previously found index. The runtime
uses the finger, radius and upper bound, and never evaluates the proof target. -/
noncomputable def fingerSearch (step : ℕ → Comp Bool)
    (finger radius limit : ℕ) : Comp ℕ :=
  Comp.bind (Comp.emit .wordSub (finger - radius)) fun lo =>
  Comp.bind (Comp.emit .wordAdd (finger + radius)) fun top =>
  Comp.bind (Comp.emit .wordCmp (min limit top)) fun hi =>
    Comp.binarySearchAux step (Nat.clog 2 (2 * radius + 1) + 1) lo hi

theorem fingerSearch_correct (step : ℕ → Comp Bool) (target finger radius limit : ℕ)
    (htest : ∀ i, (step i).val = decide (target ≤ i))
    (hlo : finger ≤ target + radius) (hhi : target ≤ finger + radius)
    (hlimit : target ≤ limit) :
    (fingerSearch step finger radius limit).val = target := by
  simp only [fingerSearch, Comp.bind_val', Comp.emit_val]
  apply binarySearchAux_correct step target htest
  · omega
  · omega
  · have hpow := Nat.le_pow_clog (by omega : 1 < 2) (2 * radius + 1)
    rw [pow_succ]
    omega

theorem fingerSearch_cost (step : ℕ → Comp Bool) (c finger radius limit : ℕ)
    (hc : ∀ i, (step i).cost ≤ c) :
    (fingerSearch step finger radius limit).cost ≤
      3 + (Nat.clog 2 (2 * radius + 1) + 1) * (c + 2) := by
  simp only [fingerSearch, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  have h := Comp.binarySearchAux_cost_le step c hc
    (Nat.clog 2 (2 * radius + 1) + 1) (finger - radius) (min limit (finger + radius))
  omega

end SSSP.Primitives
