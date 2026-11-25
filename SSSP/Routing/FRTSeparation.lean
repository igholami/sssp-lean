import SSSP.Routing.SamplePrimitives
import Mathlib.Tactic

/-!
# FRT Random Partitions and Lemma 6.5 (`lem:separate`)

Formalizes `firstCoveringCenter`, permutation symmetry lemmas, and
**Lemma 6.5 (`lem_separate`)**: separation probability at scale `Δ` is
at most `H_t * (d / Δ + 1 / H)`.
-/

set_option autoImplicit false

namespace SSSP.Routing

open SSSP.Model SSSP.Primitives
open scoped Classical

/-! ## Section 5: FRT Random Partitions and Lemma 6.5 (`lem:separate`) -/

/-- First center in permutation `π` within distance `R` of `x` (defaults to `x` if none). -/
noncomputable def firstCoveringCenter {v : ℕ} (dist : Fin v → Fin v → WithTop ℝ)
    (R : ℝ) (π : Equiv.Perm (Fin v)) (x : Fin v) : Fin v :=
  let S := Finset.univ.filter fun k : Fin v => dist (π k) x ≤ (R : WithTop ℝ)
  if h : S.Nonempty then π (S.min' h) else x

theorem firstCoveringCenter_spec {v : ℕ} (dist : Fin v → Fin v → WithTop ℝ)
    (hself : ∀ z, dist z z = (0 : ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (π : Equiv.Perm (Fin v)) (x : Fin v) :
    ∃ k : Fin v,
      firstCoveringCenter dist R π x = π k ∧
      dist (π k) x ≤ (R : WithTop ℝ) ∧
      ∀ j : Fin v, j.val < k.val → (R : WithTop ℝ) < dist (π j) x := by
  let S := Finset.univ.filter fun k : Fin v => dist (π k) x ≤ (R : WithTop ℝ)
  have hmem_inv : π.symm x ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, hself x]
    exact WithTop.coe_le_coe.mpr hR
  have hne : S.Nonempty := ⟨π.symm x, hmem_inv⟩
  let k := S.min' hne
  have hk_mem : k ∈ S := Finset.min'_mem S hne
  refine ⟨k, by unfold firstCoveringCenter; simp [S, hne, k],
    (Finset.mem_filter.mp hk_mem).2, fun j hj => ?_⟩
  by_contra hle
  push Not at hle
  have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
  have hkj : k ≤ j := Finset.min'_le S j hj_mem
  have : k.val ≤ j.val := hkj
  omega

theorem firstCoveringCenter_eq_of_first {v : ℕ} (dist : Fin v → Fin v → WithTop ℝ)
    {R : ℝ} (π : Equiv.Perm (Fin v)) (x : Fin v) (k : Fin v)
    (hcov : dist (π k) x ≤ (R : WithTop ℝ))
    (hfirst : ∀ j : Fin v, j.val < k.val → (R : WithTop ℝ) < dist (π j) x) :
    firstCoveringCenter dist R π x = π k := by
  let S := Finset.univ.filter fun i : Fin v => dist (π i) x ≤ (R : WithTop ℝ)
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hcov⟩
  have hne : S.Nonempty := ⟨k, hk_mem⟩
  unfold firstCoveringCenter
  simp only [S, hne, ↓reduceDIte]
  congr 1
  apply le_antisymm (Finset.min'_le S k hk_mem)
  by_contra hlt
  push Not at hlt
  have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  exact not_lt_of_ge hmin_mem (hfirst (S.min' hne) hlt)

/-- **Shared Symmetry Lemma A (Record-Minimum Bound)**:
For any function `f : Fin v → WithTop ℝ` and position `k : Fin v`, at most `v! / (k + 1)`
permutations `π : Equiv.Perm (Fin v)` have `f (π k)` strictly smaller than all `f (π j)` for `j < k`. -/
theorem card_perm_strict_min_le {v : ℕ} (f : Fin v → WithTop ℝ) (k : Fin v) :
    (k.val + 1) * (Finset.univ.filter fun π : Equiv.Perm (Fin v) =>
      ∀ j : Fin v, j.val < k.val → f (π k) < f (π j)).card ≤
      Fintype.card (Equiv.Perm (Fin v)) := by
  set Good := Finset.univ.filter fun π : Equiv.Perm (Fin v) =>
    ∀ j : Fin v, j.val < k.val → f (π k) < f (π j)
  let dom := (Finset.univ : Finset (Fin (k.val + 1))) ×ˢ Good
  let Φ : Fin (k.val + 1) × Equiv.Perm (Fin v) → Equiv.Perm (Fin v) :=
    fun p => p.2 * Equiv.swap k ⟨p.1.val, by omega⟩
  have hinj : Set.InjOn Φ (dom : Set (Fin (k.val + 1) × Equiv.Perm (Fin v))) := by
    rintro ⟨j₁, π₁⟩ h1 ⟨j₂, π₂⟩ h2 heq
    simp only [Finset.mem_coe, dom, Finset.mem_product, Finset.mem_univ, true_and, Good,
      Finset.mem_filter] at h1 h2
    have h1_min : ∀ r : Fin v, r.val ≤ k.val → r ≠ ⟨j₁.val, by omega⟩ →
        f (Φ (j₁, π₁) ⟨j₁.val, by omega⟩) < f (Φ (j₁, π₁) r) := by
      intro r hr hne
      dsimp only [Φ]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      by_cases hrk : r = k
      · rw [hrk, Equiv.swap_apply_left]
        have hj1_lt : j₁.val < k.val := by
          have : j₁.val ≠ k.val := fun h => hne (by rw [hrk]; ext; exact h.symm)
          omega
        exact h1 ⟨j₁.val, by omega⟩ hj1_lt
      · rw [Equiv.swap_apply_of_ne_of_ne hrk hne]
        have hr_lt : r.val < k.val := by
          have : r.val ≠ k.val := fun h => hrk (by ext; exact h)
          omega
        exact h1 r hr_lt
    have h2_min : ∀ r : Fin v, r.val ≤ k.val → r ≠ ⟨j₂.val, by omega⟩ →
        f (Φ (j₂, π₂) ⟨j₂.val, by omega⟩) < f (Φ (j₂, π₂) r) := by
      intro r hr hne
      dsimp only [Φ]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      by_cases hrk : r = k
      · rw [hrk, Equiv.swap_apply_left]
        have hj2_lt : j₂.val < k.val := by
          have : j₂.val ≠ k.val := fun h => hne (by rw [hrk]; ext; exact h.symm)
          omega
        exact h2 ⟨j₂.val, by omega⟩ hj2_lt
      · rw [Equiv.swap_apply_of_ne_of_ne hrk hne]
        have hr_lt : r.val < k.val := by
          have : r.val ≠ k.val := fun h => hrk (by ext; exact h)
          omega
        exact h2 r hr_lt
    have hj_eq : j₁ = j₂ := by
      by_contra hjne
      have hne1 : (⟨j₂.val, by omega⟩ : Fin v) ≠ ⟨j₁.val, by omega⟩ :=
        fun h => hjne (by ext; exact (congrArg Fin.val h).symm)
      have hlt1 := h1_min ⟨j₂.val, by omega⟩ (by dsimp; omega) hne1
      have hlt2 := h2_min ⟨j₁.val, by omega⟩ (by dsimp; omega) hne1.symm
      rw [heq] at hlt1
      exact lt_asymm hlt1 hlt2
    subst hj_eq
    have hπ_eq : π₁ = π₂ := by
      dsimp only [Φ] at heq
      exact mul_right_cancel heq
    subst hπ_eq; rfl
  have hcard := Finset.card_le_card_of_injOn Φ (fun _ _ => Finset.mem_univ _) hinj
  simpa [dom, Finset.card_product] using hcard

/-- **Shared Symmetry Lemma B (First in Prefix)**:
For any ordering `ord : Fin v ≃ Fin v` and index `i : Fin v`, at most `v! / (i + 1)`
permutations `π : Equiv.Perm (Fin v)` place `ord i` before all `ord r` (`r ≤ i`). -/
theorem card_perm_first_in_prefix_le {v : ℕ} (ord : Fin v ≃ Fin v) (i : Fin v) :
    (i.val + 1) * (Finset.univ.filter fun π : Equiv.Perm (Fin v) =>
      ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val).card ≤
      Fintype.card (Equiv.Perm (Fin v)) := by
  set Good := Finset.univ.filter fun π : Equiv.Perm (Fin v) =>
    ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val
  let dom := (Finset.univ : Finset (Fin (i.val + 1))) ×ˢ Good
  let Ψ : Fin (i.val + 1) × Equiv.Perm (Fin v) → Equiv.Perm (Fin v) :=
    fun p => Equiv.swap (ord i) (ord ⟨p.1.val, by omega⟩) * p.2
  have hinj : Set.InjOn Ψ (dom : Set (Fin (i.val + 1) × Equiv.Perm (Fin v))) := by
    rintro ⟨r₁, π₁⟩ h1 ⟨r₂, π₂⟩ h2 heq
    simp only [Finset.mem_coe, dom, Finset.mem_product, Finset.mem_univ, true_and, Good,
      Finset.mem_filter] at h1 h2
    have hsymm : ∀ (r : Fin (i.val + 1)) (π : Equiv.Perm (Fin v)) (x : Fin v),
        (Ψ (r, π)).symm x = π.symm (Equiv.swap (ord i) (ord ⟨r.val, by omega⟩) x) := by
      intro r π x
      apply (Equiv.symm_apply_eq (Ψ (r, π))).mpr
      dsimp only [Ψ]
      rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_self]
    have hmin1 : ∀ s : Fin v, s.val ≤ i.val →
        ((Ψ (r₁, π₁)).symm (ord ⟨r₁.val, by omega⟩)).val ≤ ((Ψ (r₁, π₁)).symm (ord s)).val := by
      intro s hs
      rw [hsymm, hsymm, Equiv.swap_apply_right]
      by_cases hsi : s = i
      · rw [hsi, Equiv.swap_apply_left]; exact h1 ⟨r₁.val, by omega⟩ (by dsimp; omega)
      · by_cases hsr : s = ⟨r₁.val, by omega⟩
        · rw [hsr, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (ord.injective.ne hsi) (ord.injective.ne hsr)]
          exact h1 s hs
    have hmin2 : ∀ s : Fin v, s.val ≤ i.val →
        ((Ψ (r₂, π₂)).symm (ord ⟨r₂.val, by omega⟩)).val ≤ ((Ψ (r₂, π₂)).symm (ord s)).val := by
      intro s hs
      rw [hsymm, hsymm, Equiv.swap_apply_right]
      by_cases hsi : s = i
      · rw [hsi, Equiv.swap_apply_left]; exact h2 ⟨r₂.val, by omega⟩ (by dsimp; omega)
      · by_cases hsr : s = ⟨r₂.val, by omega⟩
        · rw [hsr, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (ord.injective.ne hsi) (ord.injective.ne hsr)]
          exact h2 s hs
    have hr_eq : r₁ = r₂ := by
      have hle1 := hmin1 ⟨r₂.val, by omega⟩ (by dsimp; omega)
      have hle2 := hmin2 ⟨r₁.val, by omega⟩ (by dsimp; omega)
      rw [heq] at hle1
      have hval_eq : (Ψ (r₂, π₂)).symm (ord ⟨r₁.val, by omega⟩) =
          (Ψ (r₂, π₂)).symm (ord ⟨r₂.val, by omega⟩) := by
        ext; omega
      have hord_eq := (Ψ (r₂, π₂)).symm.injective hval_eq
      have hfin_eq := ord.injective hord_eq
      exact Fin.ext (congrArg (Fin.val : Fin v → ℕ) hfin_eq)
    subst hr_eq
    have hπ_eq : π₁ = π₂ := mul_left_cancel heq
    subst hπ_eq; rfl
  have hcard := Finset.card_le_card_of_injOn Ψ (fun _ _ => Finset.mem_univ _) hinj
  simpa [dom, Finset.card_product] using hcard

/-- Half-open interval radius counting: at most `H * (d / Δ) + 1` choices of `j : Fin H`
place `R(j) = Δ * (1 + j / H)` inside `[a, a + d)`. -/
private theorem card_cut_radii_le {H : ℕ} (hH : 0 < H) {Δ d a : ℝ}
    (hΔ : 0 < Δ) (hd : 0 ≤ d) :
    ((Finset.univ.filter fun j : Fin H =>
      a ≤ Δ * (1 + (j.val : ℝ) / (H : ℝ)) ∧
      Δ * (1 + (j.val : ℝ) / (H : ℝ)) < a + d).card : ℝ) ≤
      (H : ℝ) * (d / Δ) + 1 := by
  set S := Finset.univ.filter fun j : Fin H =>
    a ≤ Δ * (1 + (j.val : ℝ) / (H : ℝ)) ∧ Δ * (1 + (j.val : ℝ) / (H : ℝ)) < a + d
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  by_cases hne : S.Nonempty
  · let jMin := S.min' hne
    let jMax := S.max' hne
    have hmin_spec := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hmax_spec := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hle : jMin ≤ jMax := Finset.min'_le S jMax (Finset.max'_mem S hne)
    have hsub : S.image Fin.val ⊆ Finset.Icc jMin.val jMax.val := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hcard_nat : S.card ≤ jMax.val - jMin.val + 1 := by
      have h1 : S.card ≤ (Finset.Icc jMin.val jMax.val).card := by
        rw [← Finset.card_image_of_injective S Fin.val_injective]
        exact Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have hle' : jMin.val ≤ jMax.val := hle
      omega
    have hdiff_lt : ((jMax.val - jMin.val : ℕ) : ℝ) < (H : ℝ) * (d / Δ) := by
      have hcast : ((jMax.val - jMin.val : ℕ) : ℝ) = (jMax.val : ℝ) - (jMin.val : ℝ) :=
        Nat.cast_sub hle
      rw [hcast]
      have hgap : Δ * (((jMax.val : ℝ) - (jMin.val : ℝ)) / (H : ℝ)) < d := by
        have h1 : Δ * (1 + (jMax.val : ℝ) / (H : ℝ)) - Δ * (1 + (jMin.val : ℝ) / (H : ℝ)) < d := by
          linarith [hmin_spec.1, hmax_spec.2]
        have h2 : Δ * (1 + (jMax.val : ℝ) / (H : ℝ)) - Δ * (1 + (jMin.val : ℝ) / (H : ℝ)) =
            Δ * (((jMax.val : ℝ) - (jMin.val : ℝ)) / (H : ℝ)) := by ring
        linarith
      have h3 : ((jMax.val : ℝ) - (jMin.val : ℝ)) / (H : ℝ) < d / Δ := by
        rw [lt_div_iff₀ hΔ]; linarith
      rwa [div_lt_iff₀ hHR, mul_comm] at h3
    have hcard_real : (S.card : ℝ) ≤ ((jMax.val - jMin.val : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_nat
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Existence of a bijection ordering `Fin v` in nondecreasing order of `m : Fin v → WithTop ℝ`. -/
private theorem exists_monotone_ord {v : ℕ} (m : Fin v → WithTop ℝ) :
    ∃ ord : Fin v ≃ Fin v, ∀ i j : Fin v, i ≤ j → m (ord i) ≤ m (ord j) := by
  let f : Fin v → WithTop ℝ ×ₗ Fin v := fun c => toLex (m c, c)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg ofLex hab
    exact congrArg Prod.snd h1
  let S : Finset (WithTop ℝ ×ₗ Fin v) := Finset.univ.image f
  have hcard : S.card = v := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin v ↪o WithTop ℝ ×ₗ Fin v := S.orderEmbOfFin hcard
  let ordFn : Fin v → Fin v := fun i => (ofLex (emb i)).2
  have hord_f : ∀ i : Fin v, f (ordFn i) = emb i := by
    intro i
    have hmem : emb i ∈ S := Finset.orderEmbOfFin_mem S hcard i
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem
    have hce : ordFn i = c := by
      dsimp only [ordFn]; rw [← hc]; rfl
    rw [hce, hc]
  have hord_inj : Function.Injective ordFn := by
    intro i j hij
    have : emb i = emb j := by rw [← hord_f i, ← hord_f j, hij]
    exact emb.injective this
  let ord : Fin v ≃ Fin v := Equiv.ofBijective ordFn (Finite.injective_iff_bijective.mp hord_inj)
  refine ⟨ord, fun i j hij => ?_⟩
  have hlex : emb i ≤ emb j := emb.monotone hij
  rw [← hord_f i, ← hord_f j] at hlex
  rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- **Lemma 6.5 (`lem:separate`)**: In a metric on `v ≤ t` points, two vertices at distance `d`
receive different centers at scale `Δ` with probability at most `H_t * (d / Δ + 1 / H)`. -/
theorem lem_separate {v t H : ℕ} (hvt : v ≤ t) (hH : 0 < H)
    (dist : Fin v → Fin v → WithTop ℝ)
    (hself : ∀ z, dist z z = (0 : ℝ))
    (hcomm : ∀ a b, dist a b = dist b a)
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 ≤ d)
    {x y : Fin v} (hxy : dist x y = (d : WithTop ℝ)) :
    (∑ π : Equiv.Perm (Fin v), ∑ j : Fin H,
      if firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π x ≠
         firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π y
      then (1 : ℝ) else 0) /
      ((Fintype.card (Equiv.Perm (Fin v)) : ℝ) * (H : ℝ))
    ≤ harmonicReal t * (d / Δ + 1 / (H : ℝ)) := by
  let m : Fin v → WithTop ℝ := fun c => min (dist c x) (dist c y)
  let M : Fin v → WithTop ℝ := fun c => max (dist c x) (dist c y)
  obtain ⟨ord, hord_mono⟩ := exists_monotone_ord m
  have hR_nonneg : ∀ j : Fin H, 0 ≤ Δ * (1 + (j.val : ℝ) / (H : ℝ)) := fun j => by positivity
  -- Pointwise union bound: separation implies some `i` is cut by `R(j)` and appears first among `0..i` in `π`.
  have hpoint : ∀ (π : Equiv.Perm (Fin v)) (j : Fin H),
      (if firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π x ≠
          firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π y
       then (1 : ℝ) else 0) ≤
      ∑ i : Fin v,
        (if m (ord i) ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
            ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M (ord i)
         then (1 : ℝ) else 0) *
        (if ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val
         then (1 : ℝ) else 0) := by
    intro π j
    set R := Δ * (1 + (j.val : ℝ) / (H : ℝ))
    by_cases hsep : firstCoveringCenter dist R π x ≠ firstCoveringCenter dist R π y
    · rw [if_pos hsep]
      obtain ⟨kx, hcx, hcovx, hfirstx⟩ := firstCoveringCenter_spec dist hself (hR_nonneg j) π x
      obtain ⟨ky, hcy, hcovy, hfirsty⟩ := firstCoveringCenter_spec dist hself (hR_nonneg j) π y
      have hkx_ne_ky : kx ≠ ky := fun h => hsep (by rw [hcx, hcy, h])
      let kmin : Fin v := min kx ky
      let cstar : Fin v := π kmin
      let i : Fin v := ord.symm cstar
      have hi_ord : ord i = cstar := ord.apply_symm_apply cstar
      have hm_le : m (ord i) ≤ (R : WithTop ℝ) := by
        rw [hi_ord]; dsimp only [m, cstar, kmin]
        rcases le_total kx ky with hle | hle
        · rw [min_eq_left hle]; exact le_trans (min_le_left _ _) hcovx
        · rw [min_eq_right hle]; exact le_trans (min_le_right _ _) hcovy
      have hM_gt : (R : WithTop ℝ) < M (ord i) := by
        rw [hi_ord]; dsimp only [M, cstar, kmin]
        rcases lt_or_gt_of_ne hkx_ne_ky with hlt | hlt
        · rw [min_eq_left (le_of_lt hlt)]
          exact lt_of_lt_of_le (hfirsty kx hlt) (le_max_right _ _)
        · rw [min_eq_right (le_of_lt hlt)]
          exact lt_of_lt_of_le (hfirstx ky hlt) (le_max_left _ _)
      have hfirst_pref : ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val := by
        intro r hr
        have hmr : m (ord r) ≤ (R : WithTop ℝ) := (hord_mono r i hr).trans hm_le
        have hpi_i : π.symm (ord i) = kmin := by rw [hi_ord]; exact π.symm_apply_apply kmin
        rw [hpi_i]
        by_contra hlt_r
        push Not at hlt_r
        have hlt_x : (π.symm (ord r)).val < kx.val :=
          lt_of_lt_of_le hlt_r (min_le_left kx ky)
        have hlt_y : (π.symm (ord r)).val < ky.val :=
          lt_of_lt_of_le hlt_r (min_le_right kx ky)
        have hgt_x : (R : WithTop ℝ) < dist (ord r) x := by
          have hx' := hfirstx (π.symm (ord r)) hlt_x
          rw [Equiv.apply_symm_apply] at hx'
          exact hx'
        have hgt_y : (R : WithTop ℝ) < dist (ord r) y := by
          have hy' := hfirsty (π.symm (ord r)) hlt_y
          rw [Equiv.apply_symm_apply] at hy'
          exact hy'
        have hgt_m : (R : WithTop ℝ) < m (ord r) := lt_min hgt_x hgt_y
        exact not_lt_of_ge hmr hgt_m
      have hterm : (1 : ℝ) ≤
          (if m (ord i) ≤ (R : WithTop ℝ) ∧ (R : WithTop ℝ) < M (ord i) then (1 : ℝ) else 0) *
          (if ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val then (1 : ℝ) else 0) := by
        rw [if_pos ⟨hm_le, hM_gt⟩, if_pos hfirst_pref, mul_one]
      exact hterm.trans (Finset.single_le_sum (f := fun i' : Fin v =>
        (if m (ord i') ≤ (R : WithTop ℝ) ∧ (R : WithTop ℝ) < M (ord i') then (1 : ℝ) else 0) *
        (if ∀ r : Fin v, r.val ≤ i'.val → (π.symm (ord i')).val ≤ (π.symm (ord r)).val then (1 : ℝ) else 0))
        (fun _ _ => by positivity) (Finset.mem_univ i))
    · rw [if_neg hsep]
      exact Finset.sum_nonneg fun _ _ => by positivity
  -- Bound the radius sum for each `c = ord i`
  have hcut_bound : ∀ c : Fin v,
      (∑ j : Fin H, if m c ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
          ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M c then (1 : ℝ) else 0) ≤
        (H : ℝ) * (d / Δ) + 1 := by
    intro c
    cases hmc : m c with
    | top =>
      have hzero : ∀ j : Fin H, ¬ (⊤ ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
          ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M c) := by
        intro j ⟨h1, _⟩; exact WithTop.coe_ne_top (top_le_iff.mp h1)
      simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
      positivity
    | coe ac =>
      have hM_le : M c ≤ ((ac + d : ℝ) : WithTop ℝ) := by
        have htri1 : dist c y ≤ dist c x + (d : WithTop ℝ) := by rw [← hxy]; exact htri c x y
        have htri2 : dist c x ≤ dist c y + (d : WithTop ℝ) := by
          rw [← hxy, hcomm x y]; exact htri c y x
        have hmin_eq : dist c x = (ac : WithTop ℝ) ∨ dist c y = (ac : WithTop ℝ) := by
          change min (dist c x) (dist c y) = (ac : WithTop ℝ) at hmc
          rcases min_choice (dist c x) (dist c y) with h | h
          · exact Or.inl (h.symm.trans hmc)
          · exact Or.inr (h.symm.trans hmc)
        rw [WithTop.coe_add]
        rcases hmin_eq with hx' | hy'
        · exact max_le (by rw [hx']; exact le_add_of_nonneg_right (WithTop.coe_le_coe.mpr hd))
            (by rw [← hx']; exact htri1)
        · exact max_le (by rw [← hy']; exact htri2)
            (by rw [hy']; exact le_add_of_nonneg_right (WithTop.coe_le_coe.mpr hd))
      calc ∑ j : Fin H, (if (ac : WithTop ℝ) ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
              ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M c then (1 : ℝ) else 0)
          ≤ ∑ j : Fin H, (if ac ≤ Δ * (1 + (j.val : ℝ) / (H : ℝ)) ∧
              Δ * (1 + (j.val : ℝ) / (H : ℝ)) < ac + d then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with h1 h2 h2
            · exact le_refl 1
            · exfalso; apply h2
              exact ⟨WithTop.coe_le_coe.mp h1.1,
                WithTop.coe_lt_coe.mp (lt_of_lt_of_le h1.2 hM_le)⟩
            · norm_num
            · exact le_refl 0
        _ = ((Finset.univ.filter fun j : Fin H =>
              ac ≤ Δ * (1 + (j.val : ℝ) / (H : ℝ)) ∧
              Δ * (1 + (j.val : ℝ) / (H : ℝ)) < ac + d).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ (H : ℝ) * (d / Δ) + 1 := card_cut_radii_le hH hΔ hd
  -- Sum the pointwise bound over `π` and `j`, swap sums, and factor!
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin v)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin v)))
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hsum_le : (∑ π : Equiv.Perm (Fin v), ∑ j : Fin H,
      if firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π x ≠
         firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π y
      then (1 : ℝ) else 0) ≤
      (Fintype.card (Equiv.Perm (Fin v)) : ℝ) * ((H : ℝ) * (d / Δ) + 1) * harmonicReal v := by
    calc (∑ π : Equiv.Perm (Fin v), ∑ j : Fin H,
            if firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π x ≠
               firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π y
            then (1 : ℝ) else 0)
        ≤ ∑ π : Equiv.Perm (Fin v), ∑ j : Fin H, ∑ i : Fin v,
            (if m (ord i) ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
                ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M (ord i)
             then (1 : ℝ) else 0) *
            (if ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val
             then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun j _ => hpoint π j
      _ = ∑ i : Fin v,
            (∑ j : Fin H, if m (ord i) ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
                ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M (ord i)
             then (1 : ℝ) else 0) *
            (∑ π : Equiv.Perm (Fin v),
              if ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val
              then (1 : ℝ) else 0) := by
          calc ∑ π : Equiv.Perm (Fin v), ∑ j : Fin H, ∑ i : Fin v,
                (if m (ord i) ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
                    ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M (ord i)
                 then (1 : ℝ) else 0) *
                (if ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val
                 then (1 : ℝ) else 0)
              = ∑ π : Equiv.Perm (Fin v), ∑ i : Fin v, ∑ j : Fin H,
                (if m (ord i) ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
                    ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M (ord i)
                 then (1 : ℝ) else 0) *
                (if ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val
                 then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i : Fin v, ∑ π : Equiv.Perm (Fin v), ∑ j : Fin H,
                (if m (ord i) ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
                    ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M (ord i)
                 then (1 : ℝ) else 0) *
                (if ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val
                 then (1 : ℝ) else 0) := Finset.sum_comm
            _ = ∑ i : Fin v, ∑ j : Fin H, ∑ π : Equiv.Perm (Fin v),
                (if m (ord i) ≤ ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) ∧
                    ((Δ * (1 + (j.val : ℝ) / (H : ℝ)) : ℝ) : WithTop ℝ) < M (ord i)
                 then (1 : ℝ) else 0) *
                (if ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val
                 then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ ∑ i : Fin v, ((H : ℝ) * (d / Δ) + 1) *
            ((Fintype.card (Equiv.Perm (Fin v)) : ℝ) / ((i.val : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hcut_bound (ord i)
          have h2 : (∑ π : Equiv.Perm (Fin v),
              if ∀ r : Fin v, r.val ≤ i.val → (π.symm (ord i)).val ≤ (π.symm (ord r)).val
              then (1 : ℝ) else 0) ≤
              (Fintype.card (Equiv.Perm (Fin v)) : ℝ) / ((i.val : ℝ) + 1) := by
            rw [Finset.sum_boole, le_div_iff₀ (by positivity), mul_comm]
            have hnat := card_perm_first_in_prefix_le ord i
            exact_mod_cast hnat
          exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
      _ = (Fintype.card (Equiv.Perm (Fin v)) : ℝ) * ((H : ℝ) * (d / Δ) + 1) *
            ∑ i : Fin v, (1 : ℝ) / ((i.val : ℝ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (Fintype.card (Equiv.Perm (Fin v)) : ℝ) * ((H : ℝ) * (d / Δ) + 1) * harmonicReal v := by
          congr 1
          unfold harmonicReal
          exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) v
  have hharm : harmonicReal v ≤ harmonicReal t := harmonicReal_mono hvt
  have hfinal : (Fintype.card (Equiv.Perm (Fin v)) : ℝ) * ((H : ℝ) * (d / Δ) + 1) * harmonicReal v /
      ((Fintype.card (Equiv.Perm (Fin v)) : ℝ) * (H : ℝ)) =
      harmonicReal v * (d / Δ + 1 / (H : ℝ)) := by
    field_simp
  calc (∑ π : Equiv.Perm (Fin v), ∑ j : Fin H,
          if firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π x ≠
             firstCoveringCenter dist (Δ * (1 + (j.val : ℝ) / (H : ℝ))) π y
          then (1 : ℝ) else 0) /
        ((Fintype.card (Equiv.Perm (Fin v)) : ℝ) * (H : ℝ))
      ≤ (Fintype.card (Equiv.Perm (Fin v)) : ℝ) * ((H : ℝ) * (d / Δ) + 1) * harmonicReal v /
          ((Fintype.card (Equiv.Perm (Fin v)) : ℝ) * (H : ℝ)) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = harmonicReal v * (d / Δ + 1 / (H : ℝ)) := hfinal
    _ ≤ harmonicReal t * (d / Δ + 1 / (H : ℝ)) :=
        mul_le_mul_of_nonneg_right hharm (by positivity)

end SSSP.Routing
