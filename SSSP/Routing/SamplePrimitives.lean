import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.CountedRejection
import SSSP.Primitives.SearchSelect
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic

/-!
# Sample Estimator Primitives (Section 6.2)

Parameters (`uParam`, `TParam`, `HParam`, `ellParam`, `harmonicReal`),
binary scaling and comparison merge sort (`mergeSortComp`), `LVComp`
value-distribution lemmas (`valPMF`), uniform draws (`uniformFinLV`),
and uniform permutation sampling (`uniformPerm`).
-/

set_option autoImplicit false

namespace SSSP.Routing

open SSSP.Model SSSP.Primitives
open scoped Classical

/-! ## Section 1: Parameters and Harmonic Numbers -/

/-- `u(t) = ⌈log₂(t + 2)⌉`. -/
def uParam (t : ℕ) : ℕ := Nat.clog 2 (t + 2)

/-- Band ratio `T(t) = 2 ^ ⌈log₂(4 * t)⌉` (`4 * t ≤ T < 8 * t` for `t ≥ 2`). -/
def TParam (t : ℕ) : ℕ := 2 ^ Nat.clog 2 (4 * t)

/-- Radius discretization `H(t) = 2 ^ ⌈log₂((16 * t)^5)⌉`. -/
def HParam (t : ℕ) : ℕ := 2 ^ Nat.clog 2 ((16 * t) ^ 5)

/-- Top scale exponent `ℓ_a(t) = ⌈log₂(t * T(t)^2)⌉`. -/
def ellParam (t : ℕ) : ℕ := Nat.clog 2 (t * (TParam t) ^ 2)

/-- Harmonic number `H_n = ∑_{i=1}^n 1/i`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)

theorem uParam_ge_one (t : ℕ) : 1 ≤ uParam t :=
  Nat.clog_pos (by norm_num) (by omega)

theorem uParam_ge_two {t : ℕ} (ht : 2 ≤ t) : 2 ≤ uParam t := by
  unfold uParam
  have h1 : 1 < Nat.clog 2 (t + 2) := by
    rw [Nat.lt_clog_iff_pow_lt (by norm_num)]; omega
  omega

theorem TParam_ge {t : ℕ} : 4 * t ≤ TParam t :=
  Nat.le_pow_clog (by norm_num) (4 * t)

theorem TParam_pos (t : ℕ) : 0 < TParam t :=
  pow_pos (by norm_num) _

theorem TParam_lt {t : ℕ} (ht : 1 ≤ t) : TParam t < 8 * t := by
  unfold TParam
  have hpos : 0 < Nat.clog 2 (4 * t) := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (4 * t) - 1) < 4 * t :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  have heq : 2 ^ Nat.clog 2 (4 * t) = 2 * 2 ^ (Nat.clog 2 (4 * t) - 1) := by
    conv_lhs => rw [show Nat.clog 2 (4 * t) = (Nat.clog 2 (4 * t) - 1) + 1 by omega, pow_succ]
    ring
  omega

theorem clog_TParam_le {t : ℕ} (ht : 2 ≤ t) : Nat.clog 2 (4 * t) ≤ uParam t + 2 := by
  apply Nat.clog_le_of_le_pow
  have h1 : t + 2 ≤ 2 ^ uParam t := Nat.le_pow_clog (by norm_num) (t + 2)
  have h2 : 2 ^ (uParam t + 2) = 4 * 2 ^ uParam t := by rw [pow_add]; ring
  omega

theorem HParam_ge (t : ℕ) : (16 * t) ^ 5 ≤ HParam t :=
  Nat.le_pow_clog (by norm_num) ((16 * t) ^ 5)

theorem HParam_pos (t : ℕ) : 0 < HParam t :=
  pow_pos (by norm_num) _

theorem clog_HParam_le {t : ℕ} (ht : 2 ≤ t) : Nat.clog 2 ((16 * t) ^ 5) ≤ 5 * (uParam t + 4) := by
  apply Nat.clog_le_of_le_pow
  have h1 : t + 2 ≤ 2 ^ uParam t := Nat.le_pow_clog (by norm_num) (t + 2)
  have h2 : 16 * t ≤ 2 ^ (uParam t + 4) := by
    have : 2 ^ (uParam t + 4) = 16 * 2 ^ uParam t := by rw [pow_add]; ring
    omega
  calc (16 * t) ^ 5 ≤ (2 ^ (uParam t + 4)) ^ 5 := Nat.pow_le_pow_left h2 5
    _ = 2 ^ (5 * (uParam t + 4)) := by rw [← pow_mul, mul_comm]

theorem ellParam_ge_pow (t : ℕ) : t * (TParam t) ^ 2 ≤ 2 ^ ellParam t :=
  Nat.le_pow_clog (by norm_num) _

theorem ellParam_add_one_le {t : ℕ} (ht : 2 ≤ t) : ellParam t + 1 ≤ 7 * uParam t := by
  have hu2 : 2 ≤ uParam t := uParam_ge_two ht
  have hpow : t + 2 ≤ 2 ^ uParam t := Nat.le_pow_clog (by norm_num) (t + 2)
  have hT : TParam t < 8 * t := TParam_lt (by omega)
  have hbound : t * (TParam t) ^ 2 ≤ 2 ^ (3 * uParam t + 6) := by
    have h1 : TParam t ≤ 2 ^ (uParam t + 3) := by
      have : 2 ^ (uParam t + 3) = 8 * 2 ^ uParam t := by rw [pow_add]; ring
      omega
    have h2 : (TParam t) ^ 2 ≤ 2 ^ (2 * uParam t + 6) := by
      calc (TParam t) ^ 2 ≤ (2 ^ (uParam t + 3)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 2 ^ (2 * uParam t + 6) := by rw [← pow_mul]; ring_nf
    calc t * (TParam t) ^ 2 ≤ 2 ^ uParam t * 2 ^ (2 * uParam t + 6) :=
          Nat.mul_le_mul (by omega) h2
      _ = 2 ^ (3 * uParam t + 6) := by rw [← pow_add]; ring_nf
  have hell : ellParam t ≤ 3 * uParam t + 6 := Nat.clog_le_of_le_pow hbound
  omega

theorem sum_scales_le_HParam {t : ℕ} (ht : 2 ≤ t) :
    (∑ i ∈ Finset.range (ellParam t + 1), 2 ^ i) ≤ HParam t := by
  have hgeom : (∑ i ∈ Finset.range (ellParam t + 1), 2 ^ i) + 1 = 2 ^ (ellParam t + 1) := by
    induction (ellParam t + 1) with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hT4 : 4 * t ≤ TParam t := TParam_ge
  have hT8 : TParam t < 8 * t := TParam_lt (by omega)
  have hpos : 1 < t * (TParam t) ^ 2 := by
    have : 8 ≤ TParam t := by omega
    nlinarith
  have hell_pos : 0 < ellParam t := Nat.clog_pos (by norm_num) hpos
  have hlt : 2 ^ (ellParam t - 1) < t * (TParam t) ^ 2 :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by unfold ellParam at hell_pos ⊢; omega)
  have hpow : 2 ^ (ellParam t + 1) = 4 * 2 ^ (ellParam t - 1) := by
    conv_lhs => rw [show ellParam t + 1 = (ellParam t - 1) + 2 by omega, pow_add]
    ring
  have hupper : 2 ^ (ellParam t + 1) ≤ 4 * t * (8 * t) ^ 2 := by
    have hsq : (TParam t) ^ 2 ≤ (8 * t) ^ 2 := Nat.pow_le_pow_left (le_of_lt hT8) 2
    nlinarith
  have hH : (16 * t) ^ 5 ≤ HParam t := HParam_ge t
  have hcomp : 4 * t * (8 * t) ^ 2 ≤ (16 * t) ^ 5 := by
    have h1 : 4 * t * (8 * t) ^ 2 = 256 * t ^ 3 := by ring
    have h2 : (16 * t) ^ 5 = 1048576 * t ^ 5 := by ring
    have ht3 : t ^ 3 ≤ t ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  omega

theorem harmonicReal_nonneg (n : ℕ) : 0 ≤ harmonicReal n :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem harmonicReal_mono {m n : ℕ} (h : m ≤ n) : harmonicReal m ≤ harmonicReal n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity

theorem harmonicReal_pow_two_sub_one_le (k : ℕ) : harmonicReal (2 ^ k - 1) ≤ (k : ℝ) := by
  induction k with
  | zero => simp [harmonicReal]
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hsplit : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [pow_succ]; omega
    unfold harmonicReal at ih ⊢
    rw [hsplit, Finset.sum_range_add]
    have hblock : (∑ x ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k - 1 + x : ℕ) : ℝ) + 1)) ≤ 1 := by
      calc ∑ x ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k - 1 + x : ℕ) : ℝ) + 1)
          ≤ ∑ _x ∈ Finset.range (2 ^ k), (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hle : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ k - 1 + x : ℕ) : ℝ) + 1 := by
              have : 2 ^ k ≤ 2 ^ k - 1 + x + 1 := by omega
              exact_mod_cast this
            exact one_div_le_one_div_of_le (by positivity) hle
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact add_le_add ih hblock

theorem harmonicReal_le_uParam (t : ℕ) : harmonicReal t ≤ (uParam t : ℝ) := by
  have h1 : t ≤ 2 ^ uParam t - 1 := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (t + 2)
    unfold uParam; omega
  exact (harmonicReal_mono h1).trans (harmonicReal_pow_two_sub_one_le (uParam t))

theorem harmonicReal_le_two_uParam (t : ℕ) : harmonicReal t ≤ 2 * (uParam t : ℝ) := by
  have h := harmonicReal_le_uParam t
  have hnn : (0 : ℝ) ≤ (uParam t : ℝ) := Nat.cast_nonneg _
  linarith

/-! ## Section 2: Binary Scaling and Comparison Merge Sort in `Comp` -/

/-- Compute `m * x` for a natural number `m` using binary doubling/addition (`O(log(m + 2))` ops). -/
noncomputable def scaleNatRealAux : ℕ → ℕ → ℝ → Comp ℝ
  | 0, _, _ => Comp.emit .realZero 0
  | fuel + 1, m, x =>
    if m = 0 then Comp.emit .realZero 0
    else
      Comp.bind (Comp.emit .wordShift (m / 2)) fun half =>
      Comp.bind (scaleNatRealAux fuel half x) fun y =>
      Comp.bind (Comp.realAdd y y) fun dbl =>
      Comp.bind (Comp.emit .wordBit (m % 2)) fun bit =>
      if bit = 1 then Comp.realAdd dbl x else Comp.pure dbl

theorem scaleNatRealAux_val :
    ∀ fuel m (x : ℝ), m < 2 ^ fuel → (scaleNatRealAux fuel m x).val = (m : ℝ) * x := by
  intro fuel
  induction fuel with
  | zero =>
    intro m x hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; simp [scaleNatRealAux]
  | succ fuel ih =>
    intro m x hm
    unfold scaleNatRealAux
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [hm0, ↓reduceIte, Comp.bind_val', Comp.emit_val, Comp.realAdd_val]
      have hhalf : m / 2 < 2 ^ fuel := by rw [pow_succ] at hm; omega
      rw [ih (m / 2) x hhalf]
      have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
      rcases hmod with h0 | h1
      · simp only [h0, zero_ne_one, ↓reduceIte, Comp.pure_val]
        have hm2 : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
          have : m = 2 * (m / 2) := by omega
          exact_mod_cast this
        rw [hm2]; ring
      · simp only [h1, ↓reduceIte, Comp.realAdd_val]
        have hm2 : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
          have : m = 2 * (m / 2) + 1 := by omega
          exact_mod_cast this
        rw [hm2]; ring

theorem scaleNatRealAux_cost_le :
    ∀ fuel m (x : ℝ), (scaleNatRealAux fuel m x).cost ≤ 4 * fuel + 1 := by
  intro fuel
  induction fuel with
  | zero => intro m x; simp [scaleNatRealAux]
  | succ fuel ih =>
    intro m x
    unfold scaleNatRealAux
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp only [hm0, ↓reduceIte, Comp.bind_cost', Comp.emit_cost, Comp.realAdd_cost]
      have h1 := ih (m / 2) x
      split_ifs <;> simp <;> omega

/-- Once adequate, scaling fuel affects neither the returned register nor any
operation in the trace. -/
theorem scaleNatRealAux_fuel_eq (f₁ f₂ m : ℕ) (x : ℝ)
    (h₁ : m<2^f₁) (h₂ : m<2^f₂) :
    scaleNatRealAux f₁ m x=scaleNatRealAux f₂ m x := by
  induction f₁ generalizing f₂ m with
  | zero=>
    have hm : m=0 := by simpa using h₁
    subst m
    cases f₂ <;> simp [scaleNatRealAux]
  | succ f₁ ih=>
    cases f₂ with
    | zero=>
      have hm : m=0 := by simpa using h₂
      subst m
      simp [scaleNatRealAux]
    | succ f₂=>
      by_cases hm : m=0
      · subst m;simp [scaleNatRealAux]
      · have hh₁ : m/2<2^f₁ := by rw [pow_succ] at h₁;omega
        have hh₂ : m/2<2^f₂ := by rw [pow_succ] at h₂;omega
        have he := ih f₂ (m/2) hh₁ hh₂
        simp only [scaleNatRealAux,hm,↓reduceIte,Comp.bind,Comp.emit]
        rw [he]

/-- Compute `m * x` in `≤ 4 * Nat.clog 2 (m + 1) + 1` real/word operations. -/
noncomputable def scaleNatReal (m : ℕ) (x : ℝ) : Comp ℝ :=
  scaleNatRealAux m m x

/-- The logarithmic recursion depth is a proof reference, never initialization. -/
theorem scaleNatReal_eq_clog (m : ℕ) (x : ℝ) :
    scaleNatReal m x=scaleNatRealAux (Nat.clog 2 (m+1)) m x := by
  apply scaleNatRealAux_fuel_eq
  · exact Nat.lt_two_pow_self
  · have h := Nat.le_pow_clog (by norm_num : 1<2) (m+1);omega

theorem scaleNatReal_val (m : ℕ) (x : ℝ) : (scaleNatReal m x).val = (m : ℝ) * x := by
  exact scaleNatRealAux_val m m x Nat.lt_two_pow_self

theorem scaleNatReal_cost_le (m : ℕ) (x : ℝ) :
    (scaleNatReal m x).cost ≤ 4 * Nat.clog 2 (m + 1) + 1 := by
  rw [scaleNatReal_eq_clog]
  exact scaleNatRealAux_cost_le _ m x

/-- Merge two lists sorted by `key : α → ℝ` in linear time. -/
noncomputable def mergeComp {α : Type} (key : α → ℝ) : List α → List α → Comp (List α)
  | [], ys => Comp.pure ys
  | xs, [] => Comp.pure xs
  | x :: xs, y :: ys =>
    Comp.bind (Comp.realLe (key x) (key y)) fun le =>
      if le then
        Comp.bind (mergeComp key xs (y :: ys)) fun rest =>
          Comp.emit .arrayWrite (x :: rest)
      else
        Comp.bind (mergeComp key (x :: xs) ys) fun rest =>
          Comp.emit .arrayWrite (y :: rest)

theorem mergeComp_perm {α : Type} (key : α → ℝ) :
    ∀ xs ys : List α, (mergeComp key xs ys).val.Perm (xs ++ ys)
  | [], ys => by simp [mergeComp]
  | x :: xs, [] => by simp [mergeComp]
  | x :: xs, y :: ys => by
    unfold mergeComp
    simp only [Comp.bind_val']
    split_ifs
    · simp only [Comp.bind_val', Comp.emit_val]
      exact List.Perm.cons x (mergeComp_perm key xs (y :: ys))
    · simp only [Comp.bind_val', Comp.emit_val]
      have ih := mergeComp_perm key (x :: xs) ys
      exact (List.Perm.cons y ih).trans (List.perm_middle (l₁ := x :: xs) (a := y) (l₂ := ys)).symm

theorem mergeComp_sorted {α : Type} (key : α → ℝ) :
    ∀ xs ys : List α,
      xs.Pairwise (fun a b => key a ≤ key b) →
      ys.Pairwise (fun a b => key a ≤ key b) →
      (mergeComp key xs ys).val.Pairwise (fun a b => key a ≤ key b)
  | [], ys, _, hys => by simpa [mergeComp] using hys
  | x :: xs, [], hxs, _ => by simpa [mergeComp] using hxs
  | x :: xs, y :: ys, hxs, hys => by
    unfold mergeComp
    simp only [Comp.bind_val']
    obtain ⟨hx_le, hxs'⟩ := List.pairwise_cons.mp hxs
    obtain ⟨hy_le, hys'⟩ := List.pairwise_cons.mp hys
    by_cases hxy : key x ≤ key y
    · have hdec : (Comp.realLe (key x) (key y)).val = true := by simp [Comp.realLe, hxy]
      simp only [hdec, ↓reduceIte, Comp.bind_val', Comp.emit_val]
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, mergeComp_sorted key xs (y :: ys) hxs' hys⟩
      have hmem : z ∈ xs ++ y :: ys := (mergeComp_perm key xs (y :: ys)).subset hz
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hzx | rfl | hzy
      · exact hx_le z hzx
      · exact hxy
      · exact le_trans hxy (hy_le z hzy)
    · have hdec : (Comp.realLe (key x) (key y)).val = false := by simp [Comp.realLe, hxy]
      have hyx : key y ≤ key x := le_of_not_ge hxy
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, mergeComp_sorted key (x :: xs) ys hxs hys'⟩
      have hmem : z ∈ (x :: xs) ++ ys := (mergeComp_perm key (x :: xs) ys).subset hz
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with (rfl | hzx) | hzy
      · exact hyx
      · exact le_trans hyx (hx_le z hzx)
      · exact hy_le z hzy

theorem mergeComp_cost_le {α : Type} (key : α → ℝ) :
    ∀ xs ys : List α, (mergeComp key xs ys).cost ≤ 2 * (xs.length + ys.length)
  | [], ys => by simp [mergeComp]
  | x :: xs, [] => by simp [mergeComp]
  | x :: xs, y :: ys => by
    unfold mergeComp
    simp only [Comp.bind_cost', Comp.realLe_cost, List.length_cons]
    split_ifs
    · simp only [Comp.bind_cost', Comp.emit_cost]
      have ih := mergeComp_cost_le key xs (y :: ys)
      simp only [List.length_cons] at ih; omega
    · simp only [Comp.bind_cost', Comp.emit_cost]
      have ih := mergeComp_cost_le key (x :: xs) ys
      simp only [List.length_cons] at ih; omega

/-- Top-down comparison merge sort with explicit fuel `O(n * log(n + 2))`. -/
noncomputable def mergeSortAux {α : Type} (key : α → ℝ) : ℕ → List α → Comp (List α)
  | 0, xs => Comp.pure xs
  | fuel + 1, xs =>
    if xs.length ≤ 1 then Comp.pure xs
    else
      let mid := xs.length / 2
      Comp.bind (Comp.emitN .arrayRead xs.length (xs.take mid, xs.drop mid)) fun split =>
      Comp.bind (mergeSortAux key fuel split.1) fun left =>
      Comp.bind (mergeSortAux key fuel split.2) fun right =>
      mergeComp key left right

theorem mergeSortAux_spec {α : Type} (key : α → ℝ) :
    ∀ fuel (xs : List α), xs.length ≤ 2 ^ fuel →
      (mergeSortAux key fuel xs).val.Perm xs ∧
      (mergeSortAux key fuel xs).val.Pairwise (fun a b => key a ≤ key b) ∧
      (mergeSortAux key fuel xs).cost ≤ 3 * fuel * xs.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hlen
    simp only [mergeSortAux, Comp.pure_val, Comp.pure_cost, zero_mul, Nat.zero_le, and_true]
    refine ⟨List.Perm.refl xs, ?_⟩
    cases xs with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b _ => simp at hlen
  | succ fuel ih =>
    intro xs hlen
    unfold mergeSortAux
    by_cases h1 : xs.length ≤ 1
    · simp only [h1, ↓reduceIte, Comp.pure_val, Comp.pure_cost, Nat.zero_le, and_true]
      refine ⟨List.Perm.refl xs, ?_⟩
      cases xs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b _ => simp at h1
    · simp only [h1, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
      set mid := xs.length / 2
      have hlen_l : (xs.take mid).length ≤ 2 ^ fuel := by
        rw [List.length_take]; rw [pow_succ] at hlen; omega
      have hlen_r : (xs.drop mid).length ≤ 2 ^ fuel := by
        rw [List.length_drop]; rw [pow_succ] at hlen; omega
      have hih_l := ih (xs.take mid) hlen_l
      have hih_r := ih (xs.drop mid) hlen_r
      have hperm := (mergeComp_perm key _ _).trans
        ((List.Perm.append hih_l.1 hih_r.1).trans (by rw [List.take_append_drop]))
      have hsort := mergeComp_sorted key _ _ hih_l.2.1 hih_r.2.1
      have hmc := mergeComp_cost_le key (mergeSortAux key fuel (xs.take mid)).val
        (mergeSortAux key fuel (xs.drop mid)).val
      have hl_len : (mergeSortAux key fuel (xs.take mid)).val.length = (xs.take mid).length :=
        hih_l.1.length_eq
      have hr_len : (mergeSortAux key fuel (xs.drop mid)).val.length = (xs.drop mid).length :=
        hih_r.1.length_eq
      have hsum_len : (xs.take mid).length + (xs.drop mid).length = xs.length := by
        rw [List.length_take, List.length_drop]; omega
      refine ⟨hperm, hsort, ?_⟩
      have h1' := hih_l.2.2
      have h2' := hih_r.2.2
      have hmul : 3 * fuel * (xs.take mid).length + 3 * fuel * (xs.drop mid).length =
          3 * fuel * xs.length := by rw [← Nat.mul_add, hsum_len]
      have hmul2 : 3 * (fuel + 1) * xs.length = 3 * fuel * xs.length + 3 * xs.length := by ring
      omega

/-- Adequate merge-sort fuels produce exactly the same computation, including
split reads, recursive traces, and all comparison decisions. -/
theorem mergeSortAux_fuel_eq {α : Type} (key : α→ℝ) (f₁ f₂ : ℕ) (xs : List α)
    (h₁ : xs.length≤2^f₁) (h₂ : xs.length≤2^f₂) :
    mergeSortAux key f₁ xs=mergeSortAux key f₂ xs := by
  induction f₁ generalizing f₂ xs with
  | zero=>
    have hs : xs.length≤1 := by simpa using h₁
    cases f₂ <;> simp [mergeSortAux,hs]
  | succ f₁ ih=>
    cases f₂ with
    | zero=>
      have hs : xs.length≤1 := by simpa using h₂
      simp [mergeSortAux,hs]
    | succ f₂=>
      by_cases hs : xs.length≤1
      · simp [mergeSortAux,hs]
      · have hl₁ : (xs.take (xs.length/2)).length≤2^f₁ := by
          rw [List.length_take];rw [pow_succ] at h₁;omega
        have hl₂ : (xs.take (xs.length/2)).length≤2^f₂ := by
          rw [List.length_take];rw [pow_succ] at h₂;omega
        have hr₁ : (xs.drop (xs.length/2)).length≤2^f₁ := by
          rw [List.length_drop];rw [pow_succ] at h₁;omega
        have hr₂ : (xs.drop (xs.length/2)).length≤2^f₂ := by
          rw [List.length_drop];rw [pow_succ] at h₂;omega
        have hl := ih f₂ (xs.take (xs.length/2)) hl₁ hl₂
        have hr := ih f₂ (xs.drop (xs.length/2)) hr₁ hr₂
        simp only [mergeSortAux,hs,↓reduceIte,Comp.bind,Comp.emitN]
        rw [hl,hr]

/-- Comparison merge sort in `Comp`: returns a sorted permutation in `≤ 3 * n * ⌈log₂(n + 2)⌉` ops. -/
noncomputable def mergeSortComp {α : Type} (key : α → ℝ) (xs : List α) : Comp (List α) :=
  mergeSortAux key (xs.length+2) xs

/-- Full computation equality with the logarithmic-depth proof reference. -/
theorem mergeSortComp_eq_clog {α : Type} (key : α→ℝ) (xs : List α) :
    mergeSortComp key xs=mergeSortAux key (Nat.clog 2 (xs.length+2)) xs := by
  apply mergeSortAux_fuel_eq
  · have h : xs.length+2<2^(xs.length+2) := Nat.lt_two_pow_self
    omega
  · have h := Nat.le_pow_clog (by norm_num : 1<2) (xs.length+2);omega

theorem mergeSortComp_perm {α : Type} (key : α → ℝ) (xs : List α) :
    (mergeSortComp key xs).val.Perm xs := by
  rw [mergeSortComp_eq_clog]
  exact (mergeSortAux_spec key _ xs
    (by have := Nat.le_pow_clog (by norm_num : 1<2) (xs.length+2);omega)).1

theorem mergeSortComp_sorted {α : Type} (key : α → ℝ) (xs : List α) :
    (mergeSortComp key xs).val.Pairwise (fun a b => key a ≤ key b) := by
  rw [mergeSortComp_eq_clog]
  exact (mergeSortAux_spec key _ xs
    (by have := Nat.le_pow_clog (by norm_num : 1<2) (xs.length+2);omega)).2.1

theorem mergeSortComp_cost_le {α : Type} (key : α → ℝ) (xs : List α) :
    (mergeSortComp key xs).cost ≤ 3 * Nat.clog 2 (xs.length + 2) * xs.length := by
  rw [mergeSortComp_eq_clog]
  exact (mergeSortAux_spec key _ xs
    (by have := Nat.le_pow_clog (by norm_num : 1<2) (xs.length+2);omega)).2.2

/-! ## Section 3: `LVComp` Value-Distribution Helpers and Uniform Permutations -/

/-- The distribution of return values of an `LVComp` (forgetting operation traces). -/
noncomputable def valPMF {α : Type} (p : LVComp α) : PMF α :=
  LVComp.pmfMap (fun c : Comp α => c.val) p

theorem valPMF_ofComp {α : Type} (c : Comp α) :
    valPMF (LVComp.ofComp c) = PMF.pure c.val := by
  ext a
  unfold valPMF LVComp.pmfMap LVComp.ofComp
  rw [PMF.bind_apply, tsum_eq_single c]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem valPMF_seq {α β : Type} (p : LVComp α) (f : α → LVComp β) :
    valPMF (LVComp.seq p f) = (valPMF p).bind (fun a => valPMF (f a)) := by
  ext b
  unfold valPMF LVComp.pmfMap LVComp.seq
  simp only [PMF.bind_apply]
  calc ∑' c : Comp β, (∑' ca : Comp α, p ca * ∑' cb : Comp β,
          (f ca.val) cb * PMF.pure (⟨cb.val, ca.trace ++ cb.trace⟩ : Comp β) c) *
          PMF.pure c.val b
      = ∑' c : Comp β, ∑' ca : Comp α, p ca * ∑' cb : Comp β,
          (f ca.val) cb * (PMF.pure (⟨cb.val, ca.trace ++ cb.trace⟩ : Comp β) c * PMF.pure c.val b) := by
        congr 1; ext c
        rw [← ENNReal.tsum_mul_right]
        congr 1; ext ca
        rw [mul_assoc, ← ENNReal.tsum_mul_right]
        congr 1; congr 1; ext cb; ring
    _ = ∑' ca : Comp α, p ca * ∑' cb : Comp β, (f ca.val) cb *
          ∑' c : Comp β, PMF.pure (⟨cb.val, ca.trace ++ cb.trace⟩ : Comp β) c * PMF.pure c.val b := by
        rw [ENNReal.tsum_comm]
        congr 1; ext ca
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        congr 1; congr 1; ext cb
        rw [ENNReal.tsum_mul_left]
    _ = ∑' ca : Comp α, p ca * ∑' cb : Comp β, (f ca.val) cb * PMF.pure cb.val b := by
        congr 1; ext ca; congr 1; congr 1; ext cb; congr 1
        rw [tsum_eq_single (⟨cb.val, ca.trace ++ cb.trace⟩ : Comp β)]
        · simp
        · intro c hc; simp [PMF.pure_apply, hc]
    _ = ∑' a : α, (∑' ca : Comp α, p ca * PMF.pure ca.val a) *
          ∑' cb : Comp β, (f a) cb * PMF.pure cb.val b := by
        symm
        calc ∑' a : α, (∑' ca : Comp α, p ca * PMF.pure ca.val a) *
                ∑' cb : Comp β, (f a) cb * PMF.pure cb.val b
            = ∑' a : α, ∑' ca : Comp α, p ca * (PMF.pure ca.val a *
                ∑' cb : Comp β, (f a) cb * PMF.pure cb.val b) := by
              congr 1; ext a; rw [← ENNReal.tsum_mul_right]
              congr 1; ext ca; ring
          _ = ∑' ca : Comp α, p ca * ∑' a : α, PMF.pure ca.val a *
                ∑' cb : Comp β, (f a) cb * PMF.pure cb.val b := by
              rw [ENNReal.tsum_comm]
              congr 1; ext ca; rw [ENNReal.tsum_mul_left]
          _ = ∑' ca : Comp α, p ca * ∑' cb : Comp β, (f ca.val) cb * PMF.pure cb.val b := by
              congr 1; ext ca; congr 1
              rw [tsum_eq_single ca.val]
              · simp
              · intro a ha; simp [PMF.pure_apply, ha]

theorem valPMF_repeatUntil {α : Type} (trial : LVComp (Option α))
    (hpos : 0 < LVComp.successProb trial) :
    valPMF (LVComp.repeatUntil trial hpos) = valPMF (LVComp.condSuccess trial hpos) := by
  unfold LVComp.repeatUntil
  split_ifs with hf
  · ext a
    unfold valPMF LVComp.pmfMap
    simp only [PMF.bind_apply]
    calc ∑' c : Comp α, (∑' k : ℕ, (LVComp.geomPMF _ _ hpos _ k) *
            (LVComp.seq (LVComp.repeatFailK trial hf k) (fun _ => LVComp.condSuccess trial hpos)) c) *
            PMF.pure c.val a
        = ∑' k : ℕ, (LVComp.geomPMF _ _ hpos (LVComp.successProb_add_failProb trial) k) *
            (valPMF (LVComp.seq (LVComp.repeatFailK trial hf k)
              (fun _ => LVComp.condSuccess trial hpos)) a) := by
          have h1 : ∀ c : Comp α,
              (∑' k : ℕ, (LVComp.geomPMF _ _ hpos (LVComp.successProb_add_failProb trial) k) *
                (LVComp.seq (LVComp.repeatFailK trial hf k)
                  (fun _ => LVComp.condSuccess trial hpos)) c) * PMF.pure c.val a =
              ∑' k : ℕ, (LVComp.geomPMF _ _ hpos (LVComp.successProb_add_failProb trial) k) *
                ((LVComp.seq (LVComp.repeatFailK trial hf k)
                  (fun _ => LVComp.condSuccess trial hpos)) c * PMF.pure c.val a) := by
            intro c; rw [← ENNReal.tsum_mul_right]; congr 1; ext k; ring
          simp_rw [h1]
          rw [ENNReal.tsum_comm]
          congr 1; ext k
          rw [ENNReal.tsum_mul_left]; rfl
      _ = ∑' k : ℕ, (LVComp.geomPMF _ _ hpos (LVComp.successProb_add_failProb trial) k) *
            valPMF (LVComp.condSuccess trial hpos) a := by
          congr 1; ext k; congr 1
          rw [valPMF_seq, PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ = valPMF (LVComp.condSuccess trial hpos) a := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · rfl

theorem tsum_valPMF_mul {α : Type} (p : LVComp α) (g : α → ENNReal) :
    (∑' c : Comp α, p c * g c.val) = ∑' a : α, valPMF p a * g a := by
  unfold valPMF LVComp.pmfMap
  calc (∑' c : Comp α, p c * g c.val)
      = ∑' c : Comp α, p c * ∑' a : α, PMF.pure c.val a * g a := by
        congr 1; ext c; congr 1
        rw [tsum_eq_single c.val]
        · simp
        · intro a ha; simp [PMF.pure_apply, ha]
    _ = ∑' a : α, ∑' c : Comp α, p c * (PMF.pure c.val a * g a) := by
        rw [← ENNReal.tsum_comm]
        congr 1; ext c; rw [ENNReal.tsum_mul_left]
    _ = ∑' a : α, (∑' c : Comp α, p c * PMF.pure c.val a) * g a := by
        congr 1; ext a
        rw [← ENNReal.tsum_mul_right]
        congr 1; ext c; ring
    _ = ∑' a : α, (p.bind (fun c => PMF.pure c.val)) a * g a := by
        simp_rw [PMF.bind_apply]

theorem seq_expectedCost_exact {α β : Type} (p : LVComp α) (f : α → LVComp β) :
    LVComp.expectedCost (LVComp.seq p f) =
      LVComp.expectedCost p + ∑' a : α, valPMF p a * LVComp.expectedCost (f a) := by
  rw [← tsum_valPMF_mul p (fun a => LVComp.expectedCost (f a))]
  unfold LVComp.expectedCost LVComp.seq
  simp only [PMF.bind_apply, LVComp.pmfMap_apply]
  calc ∑' c : Comp β, (∑' ca : Comp α, p ca * ∑' cb : Comp β,
          if c = ⟨cb.val, ca.trace ++ cb.trace⟩ then (f ca.val) cb else 0) * (c.cost : ENNReal)
      = ∑' c : Comp β, ∑' ca : Comp α, p ca * (∑' cb : Comp β,
          if c = ⟨cb.val, ca.trace ++ cb.trace⟩ then (f ca.val) cb * (c.cost : ENNReal) else 0) := by
        congr 1; ext c
        rw [← ENNReal.tsum_mul_right]
        congr 1; ext ca
        rw [mul_assoc, ← ENNReal.tsum_mul_right]
        congr 1; congr 1; ext cb
        split_ifs <;> simp
    _ = ∑' ca : Comp α, p ca * ∑' c : Comp β, ∑' cb : Comp β,
          if c = ⟨cb.val, ca.trace ++ cb.trace⟩ then (f ca.val) cb * (c.cost : ENNReal) else 0 := by
        rw [ENNReal.tsum_comm]
        congr 1; ext ca; rw [ENNReal.tsum_mul_left]
    _ = ∑' ca : Comp α, p ca * ∑' cb : Comp β,
          (f ca.val) cb * ((ca.cost : ENNReal) + (cb.cost : ENNReal)) := by
        congr 1; ext ca; congr 1
        rw [ENNReal.tsum_comm]
        congr 1; ext cb
        rw [tsum_eq_single (⟨cb.val, ca.trace ++ cb.trace⟩ : Comp β)]
        · simp [Comp.cost]
        · intro c hc; simp [hc]
    _ = ∑' ca : Comp α, (p ca * (ca.cost : ENNReal) +
          p ca * ∑' cb : Comp β, (f ca.val) cb * (cb.cost : ENNReal)) := by
        congr 1; ext ca
        have hsum : ∑' cb : Comp β, (f ca.val) cb * ((ca.cost : ENNReal) + (cb.cost : ENNReal))
            = (ca.cost : ENNReal) + ∑' cb : Comp β, (f ca.val) cb * (cb.cost : ENNReal) := by
          simp_rw [mul_add]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [hsum, mul_add]
    _ = (∑' ca : Comp α, p ca * (ca.cost : ENNReal)) +
        (∑' ca : Comp α, p ca * ∑' cb : Comp β, (f ca.val) cb * (cb.cost : ENNReal)) :=
      ENNReal.tsum_add

private theorem routing_tsum_reindex {ι κ : Type} (f : ι→κ) (hf : Function.Injective f)
    (g : κ→ENNReal) (zero : ∀k,k∉Set.range f→g k=0) :
    (∑'i,g (f i))=∑'k,g k :=by
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun i=>f i.1) ?_ ?_ ?_
  · intro i j h;ext;exact hf h
  · intro k hk
    by_contra missing
    have outside : k∉Set.range f :=by
      rintro ⟨i,rfl⟩
      exact missing ⟨⟨i,hk⟩,rfl⟩
    exact hk (zero k outside)
  · intro i;rfl

theorem valPMF_condSuccess_apply {α : Type} (trial : LVComp (Option α))
    (positive : 0<LVComp.successProb trial) (a : α) :
    valPMF (LVComp.condSuccess trial positive) a=
      valPMF trial (some a)/LVComp.successProb trial :=by
  let lift : Comp α→Comp (Option α):=fun c=>⟨some c.val,c.trace⟩
  have injective : Function.Injective lift :=by
    intro x y h
    cases x;cases y
    simp only [lift,Comp.mk.injEq,Option.some.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  have sumEq:=routing_tsum_reindex lift injective
    (fun c : Comp (Option α)=>trial c*PMF.pure c.val (some a)) (by
      intro c outside
      cases c with | mk value trace =>
      cases value with
      | none=>simp
      | some b=>exact False.elim (outside ⟨⟨b,trace⟩,rfl⟩))
  have keys : ∀c : Comp α,PMF.pure (lift c).val (some a)=PMF.pure c.val a :=by
    intro c
    simp only [lift,PMF.pure_apply,Option.some.injEq]
  simp_rw [keys] at sumEq
  simp only [valPMF,LVComp.pmfMap,PMF.bind_apply]
  change (∑'c : Comp α,(trial (lift c)/LVComp.successProb trial)*PMF.pure c.val a)=_
  calc _=(∑'c : Comp α,trial (lift c)*PMF.pure c.val a)*(LVComp.successProb trial)⁻¹ :=by
          rw [←ENNReal.tsum_mul_right]
          congr 1
          funext c
          rw [div_eq_mul_inv]
          ac_rfl
       _=(∑'c : Comp (Option α),trial c*PMF.pure c.val (some a))*(LVComp.successProb trial)⁻¹ :=by rw [sumEq]
       _=_:=by rw [div_eq_mul_inv]

theorem valPMF_countedTrial {α : Type} (trial : LVComp (Option α)) :
    valPMF (LVComp.countedTrial trial)=valPMF trial :=by
  ext a
  simp only [valPMF,LVComp.pmfMap,PMF.bind_apply]
  change (∑'c,LVComp.pmfMap Comp.rejectionAttempt trial c*PMF.pure c.val a)=_
  rw [LVComp.tsum_pmfMap_mul]
  simp only [Comp.rejectionAttempt_val]

theorem valPMF_countedRepeatUntil_eq_repeatUntil {α : Type} (trial : LVComp (Option α))
    (positive : 0<LVComp.successProb trial) :
    valPMF (LVComp.countedRepeatUntil trial positive)=valPMF (LVComp.repeatUntil trial positive) :=by
  unfold LVComp.countedRepeatUntil
  rw [valPMF_repeatUntil,valPMF_repeatUntil]
  ext a
  rw [valPMF_condSuccess_apply,valPMF_condSuccess_apply,LVComp.countedTrial_successProb,valPMF_countedTrial]

/-- Rejection-sampling trial for `uniformFinLV` (same model as `LVComp.uniformFin`, with
explicit exact `valPMF` characterization). -/
noncomputable def uniformTrialLV (h : ℕ) (hh : 0 < h) : LVComp (Option (Fin h)) :=
  let B := 2 ^ Nat.clog 2 h
  LVComp.pmfMap (fun r : Fin B =>
    if hr : r.val < h then (⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp, .branch]⟩ : Comp (Option (Fin h)))
    else ⟨none, [.randWord, .wordCmp, .branch]⟩)
    (LVComp.uniformFinPMF B (pow_pos (by norm_num) _))

private theorem uniformTrialLV_successProb_eq (h : ℕ) (hh : 0 < h) :
    LVComp.successProb (uniformTrialLV h hh) = (h : ENNReal) / ((2 ^ Nat.clog 2 h : ℕ) : ENNReal) := by
  set B := 2 ^ Nat.clog 2 h
  have hB_pos : 0 < B := pow_pos (by norm_num) _
  have hh_le_B : h ≤ B := Nat.le_pow_clog (by norm_num) h
  unfold LVComp.successProb uniformTrialLV
  have hmap : ∀ c : Comp (Option (Fin h)),
      (if c.val.isSome then
        LVComp.pmfMap (fun r : Fin B =>
          if hr : r.val < h then (⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp, .branch]⟩ : Comp (Option (Fin h)))
          else ⟨none, [.randWord, .wordCmp, .branch]⟩) (LVComp.uniformFinPMF B hB_pos) c else 0)
      = ∑' r : Fin B, if hr : r.val < h then
          if c = ⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp, .branch]⟩ then (B : ENNReal)⁻¹ else 0
        else 0 := by
    intro c; rw [LVComp.pmfMap_apply]
    by_cases hs : c.val.isSome
    · simp only [hs, ↓reduceIte]; congr 1; ext r
      by_cases hr : r.val < h
      · simp only [hr, ↓reduceDIte, LVComp.uniformFinPMF_apply]
      · simp only [hr, ↓reduceDIte]
        split_ifs with heq
        · exfalso; subst heq; simp at hs
        · rfl
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      symm; simp only [ENNReal.tsum_eq_zero]; intro r
      by_cases hr : r.val < h
      · simp only [hr, ↓reduceDIte]
        split_ifs with heq
        · exfalso; subst heq; simp at hs
        · rfl
      · simp only [hr, ↓reduceDIte]
  rw [tsum_congr hmap, ENNReal.tsum_comm]
  have hinner : ∀ r : Fin B,
      (∑' c : Comp (Option (Fin h)),
        if hr : r.val < h then
          if c = ⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp, .branch]⟩ then (B : ENNReal)⁻¹ else 0
        else 0) = if r.val < h then (B : ENNReal)⁻¹ else 0 := by
    intro r; split_ifs with hr
    · rw [tsum_eq_single (⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp, .branch]⟩ : Comp (Option (Fin h)))]
      · simp
      · intro c hc; simp [hc]
    · simp
  simp_rw [hinner]
  rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun r : Fin B => r.val < h)).card = h := by
    have : Finset.univ.filter (fun r : Fin B => r.val < h) =
        Finset.image (fun x : Fin h => (⟨x.val, lt_of_lt_of_le x.isLt hh_le_B⟩ : Fin B)) Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hr; exact ⟨⟨r.val, hr⟩, by ext; rfl⟩
      · rintro ⟨x, rfl⟩; exact x.isLt
    rw [this, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; ext; exact congrArg (fun z : Fin B => z.val) hxy
  rw [hcard, nsmul_eq_mul, div_eq_mul_inv]

private theorem uniformTrialLV_successProb_ge_half (h : ℕ) (hh : 0 < h) :
    (1 : ENNReal) / 2 ≤ LVComp.successProb (uniformTrialLV h hh) := by
  rw [uniformTrialLV_successProb_eq]
  set B := 2 ^ Nat.clog 2 h
  have hB_pos : 0 < B := pow_pos (by norm_num) _
  have hB_lt : B < 2 * h := by
    by_cases h1 : h = 1
    · subst h1; simp [B, Nat.clog]
    · have hpos : 0 < Nat.clog 2 h := Nat.clog_pos (by norm_num) (by omega)
      have hlt : 2 ^ (Nat.clog 2 h - 1) < h :=
        (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
      have : B = 2 * 2 ^ (Nat.clog 2 h - 1) := by
        dsimp only [B]
        conv_lhs => rw [show Nat.clog 2 h = (Nat.clog 2 h - 1) + 1 by omega, pow_succ]
        ring
      omega
  have hBne0 : (B : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB_pos)
  have hBnetop : (B : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top B
  rw [ENNReal.le_div_iff_mul_le (Or.inl hBne0) (Or.inl hBnetop)]
  rw [div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  exact_mod_cast (show B ≤ h * 2 by omega)

/-- Exact uniform draw from `Fin h` (`h > 0`) in `LVComp` with expected cost `≤ 4` and
exact value distribution `uniformFinPMF h hh`. -/
noncomputable def uniformFinReferenceLV (h : ℕ) (hh : 0 < h) : LVComp (Fin h) :=
  LVComp.repeatUntil (uniformTrialLV h hh)
    (lt_of_lt_of_le (by norm_num) (uniformTrialLV_successProb_ge_half h hh))

theorem uniformFinReferenceLV_expectedCost_le (h : ℕ) (hh : 0 < h) :
    LVComp.expectedCost (uniformFinReferenceLV h hh) ≤ 6 := by
  unfold uniformFinReferenceLV
  have htrial_cost : LVComp.expectedCost (uniformTrialLV h hh) ≤ 3 := by
    unfold LVComp.expectedCost
    have h2 : ∀ c : Comp (Option (Fin h)),
        (uniformTrialLV h hh) c * (c.cost : ENNReal) ≤ (uniformTrialLV h hh) c * 3 := by
      intro c
      by_cases hc : c ∈ (uniformTrialLV h hh).support
      · unfold uniformTrialLV at hc
        rw [LVComp.mem_support_pmfMap_iff] at hc
        obtain ⟨r, _, rfl⟩ := hc
        split_ifs <;> simp [Comp.cost]
      · rw [PMF.mem_support_iff, not_not] at hc; simp [hc]
    calc ∑' c, (uniformTrialLV h hh) c * (c.cost : ENNReal)
        ≤ ∑' c, (uniformTrialLV h hh) c * 3 := ENNReal.tsum_le_tsum h2
      _ = (∑' c, (uniformTrialLV h hh) c) * 3 := ENNReal.tsum_mul_right
      _ = 3 := by rw [PMF.tsum_coe, one_mul]
  calc LVComp.expectedCost (LVComp.repeatUntil (uniformTrialLV h hh) _)
      ≤ LVComp.expectedCost (uniformTrialLV h hh) / LVComp.successProb (uniformTrialLV h hh) :=
        LVComp.repeatUntil_expectedCost_le (uniformTrialLV h hh) _
    _ ≤ 3 / ((1 : ENNReal) / 2) :=
        ENNReal.div_le_div htrial_cost (uniformTrialLV_successProb_ge_half h hh)
    _ = 6 := by rw [div_eq_mul_inv, one_div, inv_inv]; norm_num

theorem valPMF_uniformFinReferenceLV (h : ℕ) (hh : 0 < h) :
    valPMF (uniformFinReferenceLV h hh) = LVComp.uniformFinPMF h hh := by
  unfold uniformFinReferenceLV
  rw [valPMF_repeatUntil]
  set B := 2 ^ Nat.clog 2 h
  have hB_pos : 0 < B := pow_pos (by norm_num) _
  have hh_le_B : h ≤ B := Nat.le_pow_clog (by norm_num) h
  ext a
  rw [LVComp.uniformFinPMF_apply]
  unfold valPMF LVComp.pmfMap
  rw [PMF.bind_apply]
  have hpos : 0 < LVComp.successProb (uniformTrialLV h hh) :=
    lt_of_lt_of_le (by norm_num) (uniformTrialLV_successProb_ge_half h hh)
  have hsingle : ∀ c : Comp (Fin h),
      (LVComp.condSuccess (uniformTrialLV h hh) hpos) c * PMF.pure c.val a =
        if c = ⟨a, [.randWord, .wordCmp, .branch]⟩ then (h : ENNReal)⁻¹ else 0 := by
    intro c
    by_cases hca : c = ⟨a, [.randWord, .wordCmp, .branch]⟩
    · subst hca
      simp only [↓reduceIte, PMF.pure_apply_self, mul_one]
      change (uniformTrialLV h hh) ⟨some a, [.randWord, .wordCmp, .branch]⟩ /
        LVComp.successProb (uniformTrialLV h hh) = (h : ENNReal)⁻¹
      rw [uniformTrialLV_successProb_eq]
      have hnum : (uniformTrialLV h hh) ⟨some a, [.randWord, .wordCmp, .branch]⟩ = (B : ENNReal)⁻¹ := by
        unfold uniformTrialLV
        rw [LVComp.pmfMap_apply]
        have haB : a.val < B := lt_of_lt_of_le a.isLt hh_le_B
        rw [tsum_eq_single (⟨a.val, haB⟩ : Fin B)]
        · simp [a.isLt, LVComp.uniformFinPMF_apply, B]
        · intro r hr
          by_cases hrh : r.val < h
          · simp only [hrh, ↓reduceDIte]
            split_ifs with heq
            · exfalso; apply hr; ext
              have := congrArg (fun x : Comp (Option (Fin h)) => x.val) heq
              simp only [Option.some.injEq] at this
              exact (congrArg Fin.val this).symm
            · rfl
          · simp only [hrh, ↓reduceDIte]
            split_ifs with heq
            · exfalso; have h1 := congrArg Comp.val heq; simp at h1
            · rfl
      rw [hnum]
      have hBne0 : (B : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB_pos)
      have hBnetop : (B : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top B
      have hhne0 : (h : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hh)
      have hhnetop : (h : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top h
      rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl hBnetop) (Or.inl hBne0),
          div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hBne0 hBnetop, one_mul]
    · simp only [hca, ↓reduceIte]
      by_cases hval : c.val = a
      · have htr : c.trace ≠ [.randWord, .wordCmp, .branch] := by
          intro ht; apply hca; cases c; simp_all
        have hzero : (uniformTrialLV h hh) ⟨some c.val, c.trace⟩ = 0 := by
          unfold uniformTrialLV
          rw [LVComp.pmfMap_apply]
          simp only [ENNReal.tsum_eq_zero]
          intro r
          by_cases hr : r.val < h
          · simp only [hr, ↓reduceDIte]
            split_ifs with heq
            · exfalso; apply htr; exact congrArg Comp.trace heq
            · rfl
          · simp only [hr, ↓reduceDIte]
            split_ifs with heq
            · exfalso; have h1 := congrArg Comp.val heq; simp at h1
            · rfl
        change ((uniformTrialLV h hh) ⟨some c.val, c.trace⟩ / _) * _ = 0
        rw [hzero, ENNReal.zero_div, zero_mul]
      · simp [PMF.pure_apply, Ne.symm hval]
  simp_rw [hsingle]
  rw [tsum_eq_single (⟨a, [.randWord, .wordCmp, .branch]⟩ : Comp (Fin h))]
  · simp
  · intro c hc; simp [hc]

/-- Mathematical range preparation is reference-only. The active sampler
receives its two already computed registers through PreparedUniformRange. -/
noncomputable def uniformFinLV (h : ℕ) (hh : 0<h) : LVComp (Fin h) :=
  LVComp.countedRepeatUntil (uniformTrialLV h hh)
    (lt_of_lt_of_le (by norm_num) (uniformTrialLV_successProb_ge_half h hh))

private theorem uniformTrialLV_expectedCost_le (h : ℕ) (hh : 0<h) :
    LVComp.expectedCost (uniformTrialLV h hh)≤3 :=by
  unfold LVComp.expectedCost
  have bound : ∀c : Comp (Option (Fin h)),
      (uniformTrialLV h hh) c*(c.cost:ENNReal)≤(uniformTrialLV h hh) c*3 :=by
    intro c
    by_cases member : c∈(uniformTrialLV h hh).support
    · obtain ⟨r,_,rfl⟩:= (LVComp.mem_support_pmfMap_iff _ _ _).mp member
      split_ifs <;>simp [Comp.cost]
    · rw [PMF.mem_support_iff,not_not] at member
      simp [member]
  calc _≤∑' c,(uniformTrialLV h hh) c*3:=ENNReal.tsum_le_tsum bound
       _=3:=by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem uniformFinLV_expectedCost_le (h : ℕ) (hh : 0<h) :
    LVComp.expectedCost (uniformFinLV h hh)≤14 :=by
  have trialCost:=uniformTrialLV_expectedCost_le h hh
  have run:=LVComp.countedRepeatUntil_expectedCost_le (uniformTrialLV h hh)
    (lt_of_lt_of_le (by norm_num) (uniformTrialLV_successProb_ge_half h hh))
  have division : (LVComp.expectedCost (uniformTrialLV h hh)+3)/
      LVComp.successProb (uniformTrialLV h hh)≤12 :=by
    calc _≤(3+3)/((1:ENNReal)/2):=ENNReal.div_le_div (by gcongr) (uniformTrialLV_successProb_ge_half h hh)
         _=12:=by rw [div_eq_mul_inv,one_div,inv_inv];norm_num
  unfold uniformFinLV
  exact (run.trans division).trans (by norm_num)

set_option backward.isDefEq.respectTransparency true in
theorem valPMF_uniformFinLV (h : ℕ) (hh : 0<h) :
    valPMF (uniformFinLV h hh)=LVComp.uniformFinPMF h hh :=by
  unfold uniformFinLV
  rw [valPMF_countedRepeatUntil_eq_repeatUntil]
  exact valPMF_uniformFinReferenceLV h hh

/-- Uniform probability mass function on `Equiv.Perm (Fin v)`. -/
noncomputable def uniformPermPMF (v : ℕ) : PMF (Equiv.Perm (Fin v)) :=
  ⟨fun _ => (Fintype.card (Equiv.Perm (Fin v)) : ENNReal)⁻¹, by
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin v)) := Fintype.card_pos
    rw [ENNReal.summable.hasSum_iff, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hpos)) (ENNReal.natCast_ne_top _)⟩

@[simp] theorem uniformPermPMF_apply (v : ℕ) (π : Equiv.Perm (Fin v)) :
    uniformPermPMF v π = (Fintype.card (Equiv.Perm (Fin v)) : ENNReal)⁻¹ := rfl

/-- Fisher-Yates shuffle on the prefix `0 .. k-1` of `Fin v`. -/
noncomputable def fisherYatesDown (v : ℕ) : (k : ℕ) → k ≤ v → LVComp (Equiv.Perm (Fin v))
  | 0, _ => LVComp.ofComp (Comp.pure 1)
  | k + 1, hk =>
    LVComp.seq (uniformFinLV (k + 1) (Nat.succ_pos k)) fun r =>
      LVComp.seq (fisherYatesDown v k (by omega)) fun σ =>
        LVComp.ofComp (Comp.emitN .arrayWrite 4
          (Equiv.swap (⟨k, hk⟩ : Fin v) ⟨r.val, by omega⟩ * σ))

theorem fisherYatesDown_expectedCost_le (v : ℕ) :
    ∀ k (hk : k ≤ v), LVComp.expectedCost (fisherYatesDown v k hk) ≤ 18 * (k : ENNReal) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [fisherYatesDown, LVComp.ofComp_expectedCost]
  | succ k ih =>
    intro hk
    unfold fisherYatesDown
    refine (LVComp.seq_expectedCost_le _ _ (fun _ => True) 14 (18 * (k : ENNReal) + 4)
      (fun _ _ => trivial) (uniformFinLV_expectedCost_le (k + 1) (Nat.succ_pos k)) ?_).trans ?_
    · intro r _
      exact LVComp.seq_expectedCost_le _ _ (fun _ => True) (18 * (k : ENNReal)) 4
        (fun _ _ => trivial) (ih (by omega)) (fun σ _ => by simp [LVComp.ofComp_expectedCost])
    · push_cast; ring_nf; exact le_refl _

theorem valPMF_fisherYatesDown (v : ℕ) :
    ∀ k (hk : k ≤ v) (π : Equiv.Perm (Fin v)),
      valPMF (fisherYatesDown v k hk) π =
        if ∀ i : Fin v, k ≤ i.val → π i = i then (Nat.factorial k : ENNReal)⁻¹ else 0 := by
  intro k
  induction k with
  | zero =>
    intro hk π
    unfold fisherYatesDown
    rw [valPMF_ofComp, PMF.pure_apply]
    have hiff : π = 1 ↔ ∀ i : Fin v, 0 ≤ i.val → π i = i := by
      constructor
      · intro h i _; subst h; rfl
      · intro h; ext i; exact congrArg Fin.val (h i (Nat.zero_le _))
    by_cases h1 : π = 1
    · simp [h1]
    · have h2 : ¬ ∀ i : Fin v, 0 ≤ i.val → π i = i := fun hx => h1 (hiff.mpr hx)
      simp only [Comp.pure_val]
      split_ifs <;> simp_all
  | succ k ih =>
    intro hk π
    unfold fisherYatesDown
    rw [valPMF_seq, valPMF_uniformFinLV, PMF.bind_apply]
    simp_rw [valPMF_seq, valPMF_ofComp, PMF.bind_apply]
    simp only [Comp.emitN_val]
    have hinner : ∀ r : Fin (k + 1),
        (∑' σ : Equiv.Perm (Fin v), valPMF (fisherYatesDown v k (by omega)) σ *
          PMF.pure (Equiv.swap (⟨k, hk⟩ : Fin v) ⟨r.val, by omega⟩ * σ) π) =
        valPMF (fisherYatesDown v k (by omega))
          (Equiv.swap (⟨k, hk⟩ : Fin v) ⟨r.val, by omega⟩ * π) := by
      intro r
      let sw : Equiv.Perm (Fin v) := Equiv.swap (⟨k, hk⟩ : Fin v) ⟨r.val, by omega⟩
      have hsw2 : sw * sw = 1 := Equiv.swap_mul_self _ _
      rw [tsum_eq_single (sw * π)]
      · have hmul : sw * (sw * π) = π := by rw [← mul_assoc, hsw2, one_mul]
        change valPMF (fisherYatesDown v k (by omega)) (sw * π) * PMF.pure (sw * (sw * π)) π = _
        rw [hmul, PMF.pure_apply_self, mul_one]
      · intro σ hσ
        have hne : π ≠ sw * σ := by
          intro h; apply hσ; rw [h, ← mul_assoc, hsw2, one_mul]
        change valPMF (fisherYatesDown v k (by omega)) σ * PMF.pure (sw * σ) π = 0
        rw [PMF.pure_apply_of_ne _ _ hne, mul_zero]
    simp_rw [hinner, ih (by omega), LVComp.uniformFinPMF_apply]
    by_cases hfix : ∀ i : Fin v, k + 1 ≤ i.val → π i = i
    · rw [if_pos hfix]
      have hpk_lt : (π ⟨k, hk⟩).val < k + 1 := by
        by_contra hge
        push Not at hge
        have heq := hfix (π ⟨k, hk⟩) hge
        have hinj : (⟨k, hk⟩ : Fin v) = π ⟨k, hk⟩ := π.injective heq.symm
        have hval := congrArg Fin.val hinj
        dsimp at hval; omega
      let r0 : Fin (k + 1) := ⟨(π ⟨k, hk⟩).val, hpk_lt⟩
      rw [tsum_eq_single r0]
      · have hr0_eq : (⟨r0.val, by omega⟩ : Fin v) = π ⟨k, hk⟩ := by ext; rfl
        have hcond : ∀ i : Fin v, k ≤ i.val →
            (Equiv.swap (⟨k, hk⟩ : Fin v) ⟨r0.val, by omega⟩) (π i) = i := by
          intro i hi
          rw [hr0_eq]
          by_cases hik : i = ⟨k, hk⟩
          · subst hik; simp
          · have hgt : k + 1 ≤ i.val := by
              have : i.val ≠ k := fun h => hik (by ext; exact h)
              omega
            rw [hfix i hgt]
            have hne1 : i ≠ ⟨k, hk⟩ := hik
            have hne2 : i ≠ π ⟨k, hk⟩ := fun h => by
              have := congrArg Fin.val h; omega
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        rw [if_pos (by simpa [Equiv.Perm.mul_apply] using hcond)]
        rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by positivity))
            (Or.inl (ENNReal.natCast_ne_top _))]
      · intro r hr
        have hnot : ¬ ∀ i : Fin v, k ≤ i.val →
            (Equiv.swap (⟨k, hk⟩ : Fin v) ⟨r.val, by omega⟩) (π i) = i := by
          intro h
          have hk_fix := h ⟨k, hk⟩ (le_refl k)
          have hpi : π ⟨k, hk⟩ = ⟨r.val, by omega⟩ := by
            have := congrArg (Equiv.swap (⟨k, hk⟩ : Fin v) ⟨r.val, by omega⟩) hk_fix
            simpa using this
          apply hr; ext; exact (congrArg Fin.val hpi).symm
        rw [if_neg (by simpa [Equiv.Perm.mul_apply] using hnot), mul_zero]
    · simp only [hfix, ↓reduceIte]
      simp only [ENNReal.tsum_eq_zero]
      intro r
      have hnot : ¬ ∀ i : Fin v, k ≤ i.val →
          (Equiv.swap (⟨k, hk⟩ : Fin v) ⟨r.val, by omega⟩) (π i) = i := by
        intro h
        apply hfix
        intro i hi
        have h1 := h i (by omega)
        have hne1 : i ≠ ⟨k, hk⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
        have hne2 : i ≠ ⟨r.val, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq; simp at this; omega
        have hinv := congrArg (Equiv.swap (⟨k, hk⟩ : Fin v) ⟨r.val, by omega⟩) h1
        simpa [Equiv.swap_apply_of_ne_of_ne hne1 hne2] using hinv
      rw [if_neg (by simpa [Equiv.Perm.mul_apply] using hnot), mul_zero]

/-- Uniform random permutation of `Fin v` via Fisher-Yates, with exact uniform distribution
and expected cost `≤ 8 * v`. -/
noncomputable def uniformPerm (v : ℕ) : LVComp (Equiv.Perm (Fin v)) :=
  fisherYatesDown v v (le_refl v)

theorem uniformPerm_expectedCost_le (v : ℕ) :
    LVComp.expectedCost (uniformPerm v) ≤ 18 * (v : ENNReal) :=
  fisherYatesDown_expectedCost_le v v (le_refl v)

theorem valPMF_uniformPerm (v : ℕ) : valPMF (uniformPerm v) = uniformPermPMF v := by
  ext π
  rw [uniformPerm, valPMF_fisherYatesDown, uniformPermPMF_apply]
  have hvac : ∀ i : Fin v, v ≤ i.val → π i = i := fun i hi => absurd hi (not_le_of_gt i.isLt)
  simp [hvac, Fintype.card_perm]

/-- Public rejection-trial bound for samplers with retained range parameters. -/
theorem uniformTrialLV_successProb_bound (h : ℕ) (hh : 0<h) :
    (1 : ENNReal)/2≤LVComp.successProb (uniformTrialLV h hh) :=
  uniformTrialLV_successProb_ge_half h hh

end SSSP.Routing
