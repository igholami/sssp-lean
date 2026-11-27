import SSSP.Model.CostModel
import SSSP.Primitives.WordClog

set_option backward.isDefEq.respectTransparency false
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
    simp only [Comp.binarySearchAux, Comp.bind_val', Comp.emit_val, Comp.pure_val]
    omega
  | succ fuel ih =>
    intro lo hi hlo hhi hwidth
    simp only [pow_succ] at hwidth
    simp only [Comp.binarySearchAux, Comp.bind_val', Comp.emit_bindProduced_val, Comp.emit_val]
    by_cases hdone : hi ≤ lo
    · simp only [hdone, decide_true, ↓reduceIte, Comp.pure_val]
      omega
    · simp only [hdone, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_bindProduced_val, Comp.emit_val]
      let mid := (lo + hi) / 2
      have hmidlo : lo ≤ mid := by dsimp [mid]; omega
      have hmidhi : mid < hi := by dsimp [mid]; omega
      have hleft : mid - lo < 2 ^ fuel := by dsimp [mid]; omega
      have hright : hi - (mid + 1) < 2 ^ fuel := by dsimp [mid]; omega
      simp only [htest]
      by_cases hcase : target ≤ mid
      · simp only [show target ≤ (lo+hi)/2 from hcase, decide_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        exact ih lo mid hlo hcase hleft
      · simp only [show ¬target ≤ (lo+hi)/2 from hcase, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        exact ih (mid + 1) hi (by omega) hhi hright

/-- Compute the bracket width and logarithmic iteration budget with counted
word arithmetic, then execute lower-bound search. No native logarithm produces
an execution-time value. -/
noncomputable def binarySearch (step : ℕ→Comp Bool) (lo hi : ℕ) : Comp ℕ :=
  Comp.bind (Comp.emit .wordSub (hi-lo)) fun width =>
  Comp.bind (Comp.emit .wordAdd (width+2)) fun padded =>
  Comp.bind (Comp.emit .call ()) fun _ =>
  Comp.bind (wordClog padded) fun logarithm =>
  Comp.bind (Comp.emit .wordAdd (logarithm+1)) fun fuel =>
  Comp.bind (Comp.emit .call ()) fun _ =>
    Comp.binarySearchAux step fuel lo hi

@[simp] theorem binarySearch_val (step : ℕ→Comp Bool) (lo hi : ℕ) :
    (binarySearch step lo hi).val=
      (Comp.binarySearchAux step (Nat.clog 2 (hi-lo+2)+1) lo hi).val := by
  simp [binarySearch,wordClog_correct]

theorem binarySearch_correct (step : ℕ→Comp Bool) (target lo hi : ℕ)
    (htest : ∀ i, (step i).val = decide (target ≤ i))
    (lower : lo≤target) (upper : target≤hi) :
    (binarySearch step lo hi).val=target := by
  rw [binarySearch_val]
  apply binarySearchAux_correct step target htest _ _ _ lower upper
  have h := Nat.le_pow_clog (by decide : 1<2) (hi-lo+2)
  rw [pow_succ]
  omega

theorem binarySearch_cost (step : ℕ→Comp Bool) (c lo hi : ℕ)
    (cost : ∀i,(step i).cost≤c) :
    (binarySearch step lo hi).cost≤
      (Nat.clog 2 (hi-lo+2)+1)*(c+19)+11 := by
  simp only [binarySearch,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,wordClog_correct]
  have logarithm := wordClog_cost (hi-lo+2)
  have search := Comp.binarySearchAux_cost_le step c cost
    (Nat.clog 2 (hi-lo+2)+1) lo hi
  nlinarith

/-- Search a certified neighborhood of a previously found index. Both interval
clamping and the logarithmic search budget are computed by charged operations. -/
noncomputable def fingerSearch (step : ℕ → Comp Bool)
    (finger radius limit : ℕ) : Comp ℕ :=
  Comp.bind (Comp.emit .wordSub (finger-radius)) fun lo =>
  Comp.bind (Comp.emit .wordAdd (finger+radius)) fun top =>
  Comp.bind (Comp.emit .wordCmp (decide (limit≤top))) fun within =>
  Comp.bind (Comp.emit .branch within) fun selected =>
  Comp.bind (Comp.emit .wordAdd (if selected then limit else top)) fun hi =>
  Comp.bind (Comp.emit .call ()) fun _ => binarySearch step lo hi

@[simp] theorem fingerSearch_val (step : ℕ→Comp Bool) (finger radius limit : ℕ) :
    (fingerSearch step finger radius limit).val=
      (binarySearch step (finger-radius) (min limit (finger+radius))).val := by
  simp only [fingerSearch,Comp.bind_val',Comp.emit_val]
  by_cases h : limit≤finger+radius <;> simp [h,min_eq_left,min_eq_right,le_of_not_ge]

theorem fingerSearch_correct (step : ℕ → Comp Bool) (target finger radius limit : ℕ)
    (htest : ∀ i, (step i).val = decide (target ≤ i))
    (hlo : finger ≤ target + radius) (hhi : target ≤ finger + radius)
    (hlimit : target ≤ limit) :
    (fingerSearch step finger radius limit).val = target := by
  rw [fingerSearch_val]
  apply binarySearch_correct step target _ _ htest <;> omega

theorem fingerSearch_cost (step : ℕ → Comp Bool) (c finger radius limit : ℕ)
    (hc : ∀ i, (step i).cost ≤ c) :
    (fingerSearch step finger radius limit).cost ≤
      (Nat.clog 2 (2*radius+2)+1)*(c+19)+17 := by
  have width : min limit (finger+radius)-(finger-radius)+2≤2*radius+2 :=by omega
  have logs := Nat.clog_mono_right 2 width
  have h := binarySearch_cost step c (finger-radius) (min limit (finger+radius)) hc
  simp only [fingerSearch,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  by_cases selected : limit≤finger+radius
  · simp only [selected,decide_true,↓reduceIte]
    rw [min_eq_left selected] at h logs
    nlinarith
  · simp only [selected,decide_false,Bool.false_eq_true,↓reduceIte]
    rw [min_eq_right (by omega)] at h logs
    nlinarith

end SSSP.Primitives
