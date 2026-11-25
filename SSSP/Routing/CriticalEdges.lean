import SSSP.Routing.PivotGraph
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic

/-!
# Uniform Sample Distance Bound (Section 6.1, Lemma 6.3)

Formalizes Lemma 6.3 (`lem:bad`) of the SSSP paper: for a loopless simple weighted
graph `U` on `t` vertices with `U.card > 32 * t` edges and a uniform `16 * t`-edge
sample `S ⊆ U`, the expected number of edges `e = {x, y} ∈ U` with `d_S(x, y) > g t * w e`
(including disconnected pairs `d_S(x, y) = ⊤`) is at most `U.card / 8`
(`expected_badEdges_le_ennreal`).
-/

set_option autoImplicit false

namespace SSSP.Routing

open scoped Classical

/-! ## Section 5: Lemma 6.3 (`lem:bad`) — Uniform `16 * t`-Edge Sample Distance Bound -/

/-- An edge `e = {x, y}` is **bad** with respect to sample `S` if `d_S(x, y) > g t * w e`
(including disconnected pairs where `d_S(x, y) = ⊤`). -/
def IsBadEdge {t : ℕ} (w : Sym2 (Fin t) → ℝ) (S : Finset (Sym2 (Fin t)))
    (e : Sym2 (Fin t)) : Prop :=
  ∃ x y : Fin t, e = s(x, y) ∧ ((g t : ℝ) * w e : WithTop ℝ) < dSub S w x y

theorem isBadEdge_mk {t : ℕ} {w : Sym2 (Fin t) → ℝ} {S : Finset (Sym2 (Fin t))}
    (hw : ∀ e ∈ S, 0 ≤ w e) (x y : Fin t) :
    IsBadEdge w S s(x, y) ↔ ((g t : ℝ) * w s(x, y) : WithTop ℝ) < dSub S w x y := by
  constructor
  · rintro ⟨x', y', hxy, hlt⟩
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlt
    · rwa [dSub_comm hw] at hlt
  · intro hlt
    exact ⟨x, y, rfl, hlt⟩

/-- Finset of bad edges in `U` with respect to sample `S`. -/
noncomputable def badEdges {t : ℕ} (U : Finset (Sym2 (Fin t))) (w : Sym2 (Fin t) → ℝ)
    (S : Finset (Sym2 (Fin t))) : Finset (Sym2 (Fin t)) :=
  U.filter (fun e => IsBadEdge w S e)

/-- A sampled edge `e ∈ S` cannot be bad (it supplies its own 1-edge path). -/
theorem not_isBadEdge_of_mem {t : ℕ} {w : Sym2 (Fin t) → ℝ} {S : Finset (Sym2 (Fin t))}
    (hw : ∀ e ∈ S, 0 ≤ w e) {e : Sym2 (Fin t)} (he : e ∈ S) :
    ¬ IsBadEdge w S e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [isBadEdge_mk hw]
    push Not
    have h1 : dSub S w x y ≤ (w s(x, y) : WithTop ℝ) := dSub_le_edge hw he
    have h2 : w s(x, y) ≤ (g t : ℝ) * w s(x, y) := by
      have hg : (1 : ℝ) ≤ (g t : ℝ) := by exact_mod_cast le_trans (by norm_num) (g_ge_seven t)
      have hw0 := hw _ he
      nlinarith
    exact le_trans h1 (WithTop.coe_le_coe.mpr h2)

/-- An unsampled bad edge `e ∈ U \ S` must be critical in `insert e S`. -/
theorem isCriticalEdge_insert_of_isBadEdge {t : ℕ} {U S : Finset (Sym2 (Fin t))}
    {w : Sym2 (Fin t) → ℝ} (hSU : S ⊆ U) (hw : ∀ e ∈ U, 0 ≤ w e)
    {e : Sym2 (Fin t)} (heU : e ∈ U) (heS : e ∉ S) (hbad : IsBadEdge w S e) :
    IsCriticalEdge (insert e S) w e := by
  refine ⟨Finset.mem_insert_self e S, fun x y hxy => ?_⟩
  subst hxy
  rw [isBadEdge_mk (fun e' he' => hw e' (hSU he'))] at hbad
  rintro ⟨p, hpedges, hpwt⟩
  have herase : (insert s(x, y) S).erase s(x, y) = S := Finset.erase_insert heS
  let pS : SubWalk S x y := p.castE herase
  have hpS_edges : pS.edges = p.edges := p.castE_edges herase
  have hpS_wt : ∀ e' ∈ pS.edgeList, w e' ≤ w s(x, y) := by
    intro e' he'; exact hpwt e' (by simpa [pS] using he')
  have hlen : pS.len w ≤ (g t : ℝ) * w s(x, y) := by
    have h1 := pS.len_le_edges_mul hpS_wt
    have h2 : (pS.edges : ℝ) ≤ (g t : ℝ) := by
      rw [hpS_edges]; exact_mod_cast hpedges
    have hw0 := hw _ heU
    nlinarith
  have hd : dSub S w x y ≤ ((g t : ℝ) * w s(x, y) : WithTop ℝ) :=
    le_trans (dSub_le_walk (fun e' he' => hw e' (hSU he')) pS) (WithTop.coe_le_coe.mpr hlen)
  exact not_lt_of_ge hd hbad

/-- Double-counting identity between `powersetCard k U` with an outside element `e ∈ U \ S`
and `powersetCard (k + 1) U` with an inside element `e ∈ T`. -/
private theorem sum_powersetCard_sdiff_filter_eq {α : Type} [DecidableEq α]
    (U : Finset α) (k : ℕ) (P : Finset α → α → Prop) :
    ∑ S ∈ U.powersetCard k, ((U \ S).filter (fun e => P (insert e S) e)).card =
      ∑ T ∈ U.powersetCard (k + 1), (T.filter (fun e => P T e)).card := by
  let A := (U.powersetCard k).sigma (fun S => (U \ S).filter (fun e => P (insert e S) e))
  let B := (U.powersetCard (k + 1)).sigma (fun T => T.filter (fun e => P T e))
  have hA : A.card = ∑ S ∈ U.powersetCard k, ((U \ S).filter (fun e => P (insert e S) e)).card :=
    Finset.card_sigma _ _
  have hB : B.card = ∑ T ∈ U.powersetCard (k + 1), (T.filter (fun e => P T e)).card :=
    Finset.card_sigma _ _
  rw [← hA, ← hB]
  refine Finset.card_bij (fun p _ => (⟨insert p.2 p.1, p.2⟩ : Σ _ : Finset α, α)) ?_ ?_ ?_
  · rintro ⟨S, e⟩ hSe
    rw [Finset.mem_sigma] at hSe ⊢
    obtain ⟨hS, he⟩ := hSe
    rw [Finset.mem_powersetCard] at hS ⊢
    rw [Finset.mem_filter, Finset.mem_sdiff] at he
    obtain ⟨⟨heU, heS⟩, hP⟩ := he
    refine ⟨⟨Finset.insert_subset heU hS.1, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem heS, hS.2]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self e S, hP⟩
  · rintro ⟨S₁, e₁⟩ h1 ⟨S₂, e₂⟩ h2 heq
    rw [Finset.mem_sigma] at h1 h2
    have he1S1 : e₁ ∉ S₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1.2).1).2
    have he2S2 : e₂ ∉ S₂ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2.2).1).2
    have he_eq : e₁ = e₂ := by
      have := congrArg Sigma.snd heq; exact this
    subst he_eq
    have hS_eq : insert e₁ S₁ = insert e₁ S₂ := congrArg Sigma.fst heq
    have : S₁ = S₂ := by
      have := congrArg (fun X => X.erase e₁) hS_eq
      rwa [Finset.erase_insert he1S1, Finset.erase_insert he2S2] at this
    subst this; rfl
  · rintro ⟨T, e⟩ hTe
    rw [Finset.mem_sigma] at hTe
    obtain ⟨hT, he⟩ := hTe
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨heT, hP⟩ := Finset.mem_filter.mp he
    refine ⟨⟨T.erase e, e⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨(Finset.erase_subset e T).trans hT.1, ?_⟩
        rw [Finset.card_erase_of_mem heT, hT.2]; omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hT.1 heT, Finset.notMem_erase e T⟩, ?_⟩
        rwa [Finset.insert_erase heT]
    · dsimp; rw [Finset.insert_erase heT]

/-- Binomial counting identity `(powersetCard (k + 1) U).card * (k + 1) = (powersetCard k U).card * (U.card - k)`. -/
private theorem card_powersetCard_succ_mul {α : Type} [DecidableEq α] (U : Finset α) (k : ℕ) :
    (U.powersetCard (k + 1)).card * (k + 1) = (U.powersetCard k).card * (U.card - k) := by
  have h := sum_powersetCard_sdiff_filter_eq U k (fun _ _ => True)
  simp only [Finset.filter_true] at h
  have hL : ∑ S ∈ U.powersetCard k, (U \ S).card = (U.powersetCard k).card * (U.card - k) := by
    calc ∑ S ∈ U.powersetCard k, (U \ S).card
        = ∑ _S ∈ U.powersetCard k, (U.card - k) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hS
          rw [Finset.card_sdiff_of_subset hSU, hScard]
      _ = (U.powersetCard k).card * (U.card - k) := by rw [Finset.sum_const, smul_eq_mul]
  have hR : ∑ T ∈ U.powersetCard (k + 1), T.card = (U.powersetCard (k + 1)).card * (k + 1) := by
    calc ∑ T ∈ U.powersetCard (k + 1), T.card
        = ∑ _T ∈ U.powersetCard (k + 1), (k + 1) := by
          refine Finset.sum_congr rfl fun T hT => (Finset.mem_powersetCard.mp hT).2
      _ = (U.powersetCard (k + 1)).card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
  rw [← hR, ← hL, h]

/-- **Lemma 6.3 (`lem:bad`) — exact `Finset.sum` form**:
for any loopless simple weighted graph `(U, w)` on `t` vertices,
`∑ S ∈ U.powersetCard (16 * t), (badEdges U w S).card * 8 ≤ U.card * (U.powersetCard (16 * t)).card`. -/
theorem sum_badEdges_mul_eight_le {t : ℕ} (U : Finset (Sym2 (Fin t)))
    (hloopless : ∀ e ∈ U, ¬ e.IsDiag)
    (w : Sym2 (Fin t) → ℝ) (hw : ∀ e ∈ U, 0 ≤ w e) :
    ∑ S ∈ U.powersetCard (16 * t), (badEdges U w S).card * 8 ≤
      U.card * (U.powersetCard (16 * t)).card := by
  set k := 16 * t
  -- Step 1: Every bad edge is outside S and critical in insert e S
  have hstep1 : ∑ S ∈ U.powersetCard k, (badEdges U w S).card ≤
      ∑ S ∈ U.powersetCard k,
        ((U \ S).filter (fun e => IsCriticalEdge (insert e S) w e)).card := by
    refine Finset.sum_le_sum fun S hS => ?_
    have hSU : S ⊆ U := (Finset.mem_powersetCard.mp hS).1
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨heU, hbad⟩ := Finset.mem_filter.mp he
    have heS : e ∉ S := fun hin =>
      not_isBadEdge_of_mem (fun e' he' => hw e' (hSU he')) hin hbad
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨heU, heS⟩, isCriticalEdge_insert_of_isBadEdge hSU hw heU heS hbad⟩
  -- Step 2: Double-count via T = insert e S
  have hstep2 : ∑ S ∈ U.powersetCard k,
      ((U \ S).filter (fun e => IsCriticalEdge (insert e S) w e)).card =
      ∑ T ∈ U.powersetCard (k + 1), (criticalSimpleEdges T w).card := by
    exact sum_powersetCard_sdiff_filter_eq U k (fun T e => IsCriticalEdge T w e)
  -- Step 3: Bound each T by 2 * t using Lemma 6.2
  have hstep3 : ∑ T ∈ U.powersetCard (k + 1), (criticalSimpleEdges T w).card ≤
      (U.powersetCard (k + 1)).card * (2 * t) := by
    calc ∑ T ∈ U.powersetCard (k + 1), (criticalSimpleEdges T w).card
        ≤ ∑ _T ∈ U.powersetCard (k + 1), (2 * t) := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hTU : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
          exact card_criticalSimpleEdges_le T (fun e he => hloopless e (hTU he)) w
      _ = (U.powersetCard (k + 1)).card * (2 * t) := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_le : ∑ S ∈ U.powersetCard k, (badEdges U w S).card ≤
      (U.powersetCard (k + 1)).card * (2 * t) :=
    le_trans hstep1 (hstep2 ▸ hstep3)
  -- Step 4: Multiply by 8 * (k + 1) and apply the binomial identity
  have hmul : (∑ S ∈ U.powersetCard k, (badEdges U w S).card) * 8 * (k + 1) ≤
      (U.card * (U.powersetCard k).card) * (k + 1) := by
    have hbinom := card_powersetCard_succ_mul U k
    have h1 : (∑ S ∈ U.powersetCard k, (badEdges U w S).card) * 8 * (k + 1) ≤
        ((U.powersetCard (k + 1)).card * (2 * t)) * 8 * (k + 1) := by
      gcongr
    have h2 : ((U.powersetCard (k + 1)).card * (2 * t)) * 8 * (k + 1) =
        ((U.powersetCard (k + 1)).card * (k + 1)) * (16 * t) := by ring
    have h3 : (U.card - k) * (16 * t) ≤ U.card * (k + 1) := by
      have hsub : U.card - k ≤ U.card := Nat.sub_le _ _
      have hk_le : 16 * t ≤ k + 1 := by omega
      exact Nat.mul_le_mul hsub hk_le
    calc (∑ S ∈ U.powersetCard k, (badEdges U w S).card) * 8 * (k + 1)
        ≤ ((U.powersetCard (k + 1)).card * (k + 1)) * (16 * t) := h2 ▸ h1
      _ = ((U.powersetCard k).card * (U.card - k)) * (16 * t) := by rw [hbinom]
      _ = (U.powersetCard k).card * ((U.card - k) * (16 * t)) := by ring
      _ ≤ (U.powersetCard k).card * (U.card * (k + 1)) := Nat.mul_le_mul_left _ h3
      _ = (U.card * (U.powersetCard k).card) * (k + 1) := by ring
  have hfinal : (∑ S ∈ U.powersetCard k, (badEdges U w S).card) * 8 ≤
      U.card * (U.powersetCard k).card :=
    Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
  simpa [Finset.sum_mul] using hfinal

/-- **Lemma 6.3 (`lem:bad`) — `ℝ` average / expectation form**. -/
theorem avg_badEdges_le_real {t : ℕ} (U : Finset (Sym2 (Fin t)))
    (hloopless : ∀ e ∈ U, ¬ e.IsDiag)
    (w : Sym2 (Fin t) → ℝ) (hw : ∀ e ∈ U, 0 ≤ w e)
    (hU : 32 * t < U.card) :
    (∑ S ∈ U.powersetCard (16 * t), ((badEdges U w S).card : ℝ)) /
      ((U.powersetCard (16 * t)).card : ℝ) ≤ (U.card : ℝ) / 8 := by
  have hpos_nat : 0 < (U.powersetCard (16 * t)).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (by omega)
  have hpos : (0 : ℝ) < ((U.powersetCard (16 * t)).card : ℝ) := by exact_mod_cast hpos_nat
  have hnat := sum_badEdges_mul_eight_le U hloopless w hw
  have hreal : (∑ S ∈ U.powersetCard (16 * t), ((badEdges U w S).card : ℝ)) * 8 ≤
      (U.card : ℝ) * ((U.powersetCard (16 * t)).card : ℝ) := by
    have h1 : ((∑ S ∈ U.powersetCard (16 * t), (badEdges U w S).card * 8 : ℕ) : ℝ) ≤
        ((U.card * (U.powersetCard (16 * t)).card : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Finset.sum_mul] using h1
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
  exact hreal

/-- Uniform probability mass function on `U.powersetCard k` (for `k ≤ U.card`). -/
noncomputable def uniformPowersetCardPMF {α : Type} [DecidableEq α]
    (U : Finset α) (k : ℕ) (hk : k ≤ U.card) : PMF (Finset α) :=
  ⟨fun S => if S ∈ U.powersetCard k then ((U.powersetCard k).card : ENNReal)⁻¹ else 0, by
    have hpos : 0 < (U.powersetCard k).card := by
      rw [Finset.card_powersetCard]; exact Nat.choose_pos hk
    rw [ENNReal.summable.hasSum_iff, tsum_eq_sum (s := U.powersetCard k)]
    · have hsum : (∑ S ∈ U.powersetCard k,
          if S ∈ U.powersetCard k then ((U.powersetCard k).card : ENNReal)⁻¹ else 0) =
          ∑ _S ∈ U.powersetCard k, ((U.powersetCard k).card : ENNReal)⁻¹ :=
        Finset.sum_congr rfl fun S hS => by simp [hS]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hpos))
        (ENNReal.natCast_ne_top _)
    · intro S hS; simp [hS]⟩

/-- **Lemma 6.3 (`lem:bad`) — `ENNReal` `PMF` expectation form**. -/
theorem expected_badEdges_le_ennreal {t : ℕ} (U : Finset (Sym2 (Fin t)))
    (hloopless : ∀ e ∈ U, ¬ e.IsDiag)
    (w : Sym2 (Fin t) → ℝ) (hw : ∀ e ∈ U, 0 ≤ w e)
    (hU : 32 * t < U.card) :
    (∑' S : Finset (Sym2 (Fin t)),
      uniformPowersetCardPMF U (16 * t) (by omega) S * ((badEdges U w S).card : ENNReal)) ≤
      (U.card : ENNReal) / 8 := by
  set P := U.powersetCard (16 * t)
  have hpos_nat : 0 < P.card := by
    dsimp only [P]; rw [Finset.card_powersetCard]; exact Nat.choose_pos (by omega)
  have hne0 : (P.card : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos_nat)
  have hnetop : (P.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top P.card
  have htsum : (∑' S : Finset (Sym2 (Fin t)),
      uniformPowersetCardPMF U (16 * t) (by omega) S * ((badEdges U w S).card : ENNReal)) =
      (∑ S ∈ P, ((badEdges U w S).card : ENNReal)) / (P.card : ENNReal) := by
    rw [tsum_eq_sum (s := P)]
    · have hcongr : (∑ S ∈ P, uniformPowersetCardPMF U (16 * t) (by omega) S *
          ((badEdges U w S).card : ENNReal)) =
          ∑ S ∈ P, ((badEdges U w S).card : ENNReal) * (P.card : ENNReal)⁻¹ := by
        refine Finset.sum_congr rfl fun S hS => ?_
        change (if S ∈ P then (P.card : ENNReal)⁻¹ else 0) * _ = _
        simp [hS, mul_comm]
      rw [hcongr, ← Finset.sum_mul, div_eq_mul_inv]
    · intro S hS
      change (if S ∈ P then (P.card : ENNReal)⁻¹ else 0) * _ = 0
      simp [hS]
  rw [htsum, ENNReal.div_le_iff hne0 hnetop]
  -- Goal: ∑ S ∈ P, (badEdges U w S).card ≤ (U.card / 8) * P.card
  have hnat := sum_badEdges_mul_eight_le U hloopless w hw
  have henn : (∑ S ∈ P, ((badEdges U w S).card : ENNReal)) * 8 ≤
      (U.card : ENNReal) * (P.card : ENNReal) := by
    have h1 : ((∑ S ∈ P, (badEdges U w S).card * 8 : ℕ) : ENNReal) ≤
        ((U.card * P.card : ℕ) : ENNReal) := by exact_mod_cast hnat
    simpa [Finset.sum_mul] using h1
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  exact henn

/-- Convenience wrapper of Lemma 6.3 (`Finset.sum` form) for `SimpleWeightedGraph t`. -/
theorem SimpleWeightedGraph.sum_badEdges_mul_eight_le {t : ℕ} (G : SimpleWeightedGraph t) :
    ∑ S ∈ G.E.powersetCard (16 * t), (badEdges G.E G.w S).card * 8 ≤
      G.E.card * (G.E.powersetCard (16 * t)).card :=
  SSSP.Routing.sum_badEdges_mul_eight_le G.E G.loopless G.w (fun _ he => G.w_nonneg he)

/-- Convenience wrapper of Lemma 6.3 (`ℝ` expectation form) for `SimpleWeightedGraph t`. -/
theorem SimpleWeightedGraph.avg_badEdges_le_real {t : ℕ} (G : SimpleWeightedGraph t)
    (hE : 32 * t < G.E.card) :
    (∑ S ∈ G.E.powersetCard (16 * t), ((badEdges G.E G.w S).card : ℝ)) /
      ((G.E.powersetCard (16 * t)).card : ℝ) ≤ (G.E.card : ℝ) / 8 :=
  SSSP.Routing.avg_badEdges_le_real G.E G.loopless G.w (fun _ he => G.w_nonneg he) hE

/-- Convenience wrapper of Lemma 6.3 (`ENNReal` expectation form) for `SimpleWeightedGraph t`. -/
theorem SimpleWeightedGraph.expected_badEdges_le_ennreal {t : ℕ} (G : SimpleWeightedGraph t)
    (hE : 32 * t < G.E.card) :
    (∑' S : Finset (Sym2 (Fin t)),
      uniformPowersetCardPMF G.E (16 * t) (by omega) S * ((badEdges G.E G.w S).card : ENNReal)) ≤
      (G.E.card : ENNReal) / 8 :=
  SSSP.Routing.expected_badEdges_le_ennreal G.E G.loopless G.w (fun _ he => G.w_nonneg he) hE

end SSSP.Routing
