import SSSP.Routing.PivotDedup
import SSSP.Routing.StoredCertParameters
import SSSP.Routing.SampleEstimator
import SSSP.Routing.CriticalEdges
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Uniform Sampling, Median Pruning, Certificate Rounds, and Dictionary Builder (Section 6.3)

Formalizes:
1. Uniform `k`-element subset sampling (`sampleKSubsetLV`, `sampleEdgesLV`).
2. Median pruning (`findMinFeasible`) via `bfprtSelect` + `Comp.doubleReal`.
3. Grouping by table index and single certificate round (`certRound`).
4. Outer halving loop (`certLoopAux`, `certLoopAux_spec`) and sorted dictionary
   assembly (`buildDictionary`, `buildDictionary_spec`).
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace SSSP.Routing

open SSSP.Model SSSP.Primitives
open scoped Classical

/-! ## Section 3: Uniform `k`-Element Subset Sampling in `O(h)` Expected Operations -/

private theorem mem_support_ofComp_iff {α : Type} (c0 c : Comp α) :
    c ∈ (LVComp.ofComp c0).support ↔ c = c0 := by
  simp [LVComp.ofComp, PMF.support_pure]

private theorem mem_support_seq_iff {α β : Type} (p : LVComp α) (f : α → LVComp β) (c : Comp β) :
    c ∈ (LVComp.seq p f).support ↔
      ∃ c1 ∈ p.support, ∃ c2 ∈ (f c1.val).support, c = Comp.bind c1 (fun _ => c2) := by
  unfold LVComp.seq
  rw [PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨c1, hc1, hc⟩
    rw [LVComp.mem_support_pmfMap_iff] at hc
    obtain ⟨c2, hc2, hEq⟩ := hc
    exact ⟨c1, hc1, c2, hc2, hEq.symm⟩
  · rintro ⟨c1, hc1, c2, hc2, rfl⟩
    refine ⟨c1, hc1, ?_⟩
    rw [LVComp.mem_support_pmfMap_iff]
    exact ⟨c2, hc2, rfl⟩

/-- Image of the first `k` positions under a permutation `π : Equiv.Perm (Fin h)`. -/
private def prefixSet {h k : ℕ} (hk : k ≤ h) (π : Equiv.Perm (Fin h)) : Finset (Fin h) :=
  Finset.univ.image (fun i : Fin k => π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)

private theorem prefixSet_card {h k : ℕ} (hk : k ≤ h) (π : Equiv.Perm (Fin h)) :
    (prefixSet hk π).card = k := by
  unfold prefixSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have := π.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)

/-- Pushing `uniformPermPMF h` forward by `prefixSet hk` yields the exact uniform distribution
on all `k`-element subsets of `Fin h`. -/
private theorem pmfMap_prefixSet_uniformPerm {h k : ℕ} (hk : k ≤ h) :
    LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) =
      uniformPowersetCardPMF (Finset.univ : Finset (Fin h)) k (by simpa using hk) := by
  set P := (Finset.univ : Finset (Fin h)).powersetCard k
  -- Symmetry: any two `k`-subsets of `Fin h` have the same number of preimage permutations.
  have hsymm : ∀ S1 S2 : Finset (Fin h), S1 ∈ P → S2 ∈ P →
      (Finset.univ.filter fun π : Equiv.Perm (Fin h) => prefixSet hk π = S1).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin h) => prefixSet hk π = S2).card := by
    intro S1 S2 hS1 hS2
    have hc1 : S1.card = k := (Finset.mem_powersetCard.mp hS1).2
    have hc2 : S2.card = k := (Finset.mem_powersetCard.mp hS2).2
    have hc1c : S1ᶜ.card = h - k := by rw [Finset.card_compl, Fintype.card_fin, hc1]
    have hc2c : S2ᶜ.card = h - k := by rw [Finset.card_compl, Fintype.card_fin, hc2]
    have hcard_in : Fintype.card { x : Fin h // x ∈ S1 } = Fintype.card { x : Fin h // x ∈ S2 } := by
      simp [hc1, hc2]
    have hcard_out : Fintype.card { x : Fin h // x ∉ S1 } = Fintype.card { x : Fin h // x ∉ S2 } := by
      have h1 : Fintype.card { x : Fin h // x ∉ S1 } = S1ᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
      have h2 : Fintype.card { x : Fin h // x ∉ S2 } = S2ᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
      rw [h1, h2, hc1c, hc2c]
    let eIn : { x : Fin h // x ∈ S1 } ≃ { x : Fin h // x ∈ S2 } := Fintype.equivOfCardEq hcard_in
    let eOut : { x : Fin h // x ∉ S1 } ≃ { x : Fin h // x ∉ S2 } := Fintype.equivOfCardEq hcard_out
    let σ : Equiv.Perm (Fin h) :=
      (Equiv.sumCompl (· ∈ S1)).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (· ∈ S2)))
    have hσ_mem : ∀ x : Fin h, σ x ∈ S2 ↔ x ∈ S1 := by
      intro x
      by_cases hx : x ∈ S1
      · have h1 : σ x = (eIn ⟨x, hx⟩).1 := by simp [σ, hx]
        rw [h1]; exact ⟨fun _ => hx, fun _ => (eIn ⟨x, hx⟩).2⟩
      · have h1 : σ x = (eOut ⟨x, hx⟩).1 := by simp [σ, hx]
        rw [h1]; exact ⟨fun h2 => absurd h2 (eOut ⟨x, hx⟩).2, fun h2 => absurd h2 hx⟩
    have hσ_img : ∀ π : Equiv.Perm (Fin h), prefixSet hk (σ * π) = S2 ↔ prefixSet hk π = S1 := by
      intro π
      constructor
      · intro heq
        ext x
        rw [← hσ_mem x, ← heq]
        unfold prefixSet
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i, congrArg σ hi⟩
        · rintro ⟨i, hi⟩; exact ⟨i, σ.injective hi⟩
      · intro heq
        ext y
        conv_rhs => rw [← Equiv.apply_symm_apply σ y, hσ_mem, ← heq]
        unfold prefixSet
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi, Equiv.symm_apply_apply]⟩
        · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi, Equiv.apply_symm_apply]⟩
    refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, (hσ_img π).mpr hπ.2⟩
    · intro π1 _ π2 _ heq; exact mul_left_cancel heq
    · intro π' hπ'
      rw [Finset.mem_filter] at hπ'
      refine ⟨σ⁻¹ * π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have := hπ'.2
      rwa [show π' = σ * (σ⁻¹ * π') by simp, hσ_img] at this
  -- Evaluate `pmfMap` as `count / card(Perm)`
  have hval : ∀ S : Finset (Fin h),
      LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) S =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin h) => prefixSet hk π = S).card : ENNReal) *
        (Fintype.card (Equiv.Perm (Fin h)) : ENNReal)⁻¹ := by
    intro S
    rw [LVComp.pmfMap_apply, tsum_fintype]
    trans (∑ π : Equiv.Perm (Fin h),
        if prefixSet hk π = S then (Fintype.card (Equiv.Perm (Fin h)) : ENNReal)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun π _ => ?_
      rw [uniformPermPMF_apply]
      by_cases h1 : prefixSet hk π = S
      · simp [h1]
      · simp [h1, Ne.symm h1]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Total mass is 1, and every `S ∈ P` has identical mass, so each has mass `P.card⁻¹`!
  ext S
  by_cases hSP : S ∈ P
  · change LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) S =
      if S ∈ P then (P.card : ENNReal)⁻¹ else 0
    rw [if_pos hSP]
    have hsum1 : ∑ T ∈ P, LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) T = 1 := by
      have hsub : ∑ T ∈ P, LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) T =
          ∑ T : Finset (Fin h), LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) T := by
        refine Finset.sum_subset (Finset.subset_univ P) fun T _ hT => ?_
        rw [hval T]
        have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin h) => prefixSet hk π = T) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro π _ heq
          apply hT
          rw [← heq]
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, prefixSet_card hk π⟩
        rw [hempty]; simp
      exact hsub.trans ((tsum_fintype _).symm.trans (PMF.tsum_coe _))
    have hconst : ∑ T ∈ P, LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) T =
        (P.card : ENNReal) * LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) S := by
      calc ∑ T ∈ P, LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) T
          = ∑ _T ∈ P, LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) S :=
            Finset.sum_congr rfl fun T hT => by rw [hval T, hval S, hsymm T S hT hSP]
        _ = (P.card : ENNReal) * LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) S := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum1
    have hPpos : 0 < P.card := by
      dsimp only [P]; rw [Finset.card_powersetCard]; simp [Nat.choose_pos hk]
    have hPne0 : (P.card : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hPpos)
    have hPnetop : (P.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) S
        = (P.card : ENNReal)⁻¹ * ((P.card : ENNReal) * LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) S) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hPne0 hPnetop, one_mul]
      _ = (P.card : ENNReal)⁻¹ * 1 := by rw [hsum1]
      _ = (P.card : ENNReal)⁻¹ := mul_one _
  · change LVComp.pmfMap (prefixSet hk) (uniformPermPMF h) S =
      if S ∈ P then (P.card : ENNReal)⁻¹ else 0
    rw [if_neg hSP, hval S]
    have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin h) => prefixSet hk π = S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π _ heq
      apply hSP
      rw [← heq]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, prefixSet_card hk π⟩
    rw [hempty]; simp

/-- Draw a uniform `k`-element subset of a simple edge list `U` in `LVComp`, returning a
`SampleGraph G.t` with `S.E.card = k` in `O(U.length)` expected operations. -/
noncomputable def sampleEdgesLV (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (k : ℕ) (hk : k ≤ U.length) :
    LVComp (SampleGraph G.t) :=
  let wU : Sym2 (Fin G.t) → ℝ := fun x =>
    if h : ∃ e ∈ U, s(G.u e, G.v e) = x then G.a (Classical.choose h) else 1
  LVComp.seq (uniformPerm U.length) fun π =>
    let chosen : List (Fin G.M) :=
      (List.finRange k).map fun i => U[(π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).val]'
        (π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).isLt
    let edgeList : List (Fin G.t × Fin G.t) := chosen.map fun e => (G.u e, G.v e)
    let E : Finset (Sym2 (Fin G.t)) := (edgeList.map fun p => s(p.1, p.2)).toFinset
    have hnd_ch : chosen.Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_finRange k)]
      intro i _ j _ hij
      have hndU := hSimple.nodup
      rw [List.nodup_iff_injective_getElem] at hndU
      have hidx : π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ =
          π ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := hndU hij
      have := π.injective hidx
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have hch_sub : ∀ e ∈ chosen, e ∈ U := by
      intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact List.getElem_mem _
    have hnd_sym : (edgeList.map fun p => s(p.1, p.2)).Nodup := by
      dsimp only [edgeList]
      rw [List.map_map]
      rw [List.nodup_map_iff_inj_on hnd_ch]
      intro e1 he1 e2 he2 hsym
      have hndS : (U.map fun e => s(G.u e, G.v e)).Nodup := hSimple
      rw [List.nodup_map_iff_inj_on hSimple.nodup] at hndS
      exact hndS e1 (hch_sub e1 he1) e2 (hch_sub e2 he2) hsym
    have hS_loopless : ∀ e ∈ E, ¬ e.IsDiag := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
      simpa [Sym2.mk_isDiag_iff] using G.loopless e
    have hS_wpos : ∀ e ∈ E, 0 < wU e := by
      intro x hx
      dsimp only [wU]
      split_ifs with h
      · exact G.a_pos _
      · norm_num
    have hS_mem : ∀ e, e ∈ E ↔ ∃ p ∈ edgeList, s(p.1, p.2) = e := by
      intro e; simp [E]
    let S : SampleGraph G.t :=
      ⟨⟨E, hS_loopless, wU, hS_wpos⟩, edgeList, hnd_sym, hS_mem⟩
    LVComp.ofComp (Comp.emitN .arrayRead k S)

/-- Canonical weight function on `Sym2 (Fin G.t)` agreeing with `G.a` on a simple edge list `U`. -/
private noncomputable def simpleEdgeWeight (G : PivotGraph) (U : List (Fin G.M)) :
    Sym2 (Fin G.t) → ℝ := fun x =>
  if h : ∃ e ∈ U, s(G.u e, G.v e) = x then G.a (Classical.choose h) else 1

private theorem simpleEdgeWeight_eq {G : PivotGraph} {U : List (Fin G.M)}
    (hSimple : SimpleEdgeList G U) {e : Fin G.M} (he : e ∈ U) :
    simpleEdgeWeight G U s(G.u e, G.v e) = G.a e := by
  unfold simpleEdgeWeight
  have hex : ∃ e' ∈ U, s(G.u e', G.v e') = s(G.u e, G.v e) := ⟨e, he, rfl⟩
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have hndS : (U.map fun e => s(G.u e, G.v e)).Nodup := hSimple
  rw [List.nodup_map_iff_inj_on hSimple.nodup] at hndS
  rw [hndS _ hspec.1 e he hspec.2]

private theorem simpleEdgeWeight_pos (G : PivotGraph) (U : List (Fin G.M)) (x : Sym2 (Fin G.t)) :
    0 < simpleEdgeWeight G U x := by
  unfold simpleEdgeWeight
  split_ifs
  · exact G.a_pos _
  · norm_num

private theorem sampleEdgesLV_spec (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (k : ℕ) (hk : k ≤ U.length) :
    let U_E : Finset (Sym2 (Fin G.t)) := (U.map fun e => s(G.u e, G.v e)).toFinset
    have hcard : U_E.card = U.length := by
      rw [List.toFinset_card_of_nodup hSimple, List.length_map]
    LVComp.AlwaysCorrect (sampleEdgesLV G U hSimple k hk) (fun S =>
      S.E ⊆ U_E ∧ S.E.card = k ∧ S.w = simpleEdgeWeight G U) ∧
    LVComp.pmfMap (fun S : SampleGraph G.t => S.E) (valPMF (sampleEdgesLV G U hSimple k hk)) =
      uniformPowersetCardPMF U_E k (by rw [hcard]; exact hk) ∧
    LVComp.expectedCost (sampleEdgesLV G U hSimple k hk) ≤ 19 * (U.length : ENNReal) := by
  set U_E : Finset (Sym2 (Fin G.t)) := (U.map fun e => s(G.u e, G.v e)).toFinset
  have hcard : U_E.card = U.length := by
    rw [List.toFinset_card_of_nodup hSimple, List.length_map]
  -- Bijection `φ : Fin U.length → Sym2 (Fin G.t)` mapping index `j` to `s(G.u U[j], G.v U[j])`
  let φ : Fin U.length → Sym2 (Fin G.t) := fun j => s(G.u (U[j.val]'j.isLt), G.v (U[j.val]'j.isLt))
  have hφ_inj : Function.Injective φ := by
    intro j1 j2 heq
    have hnd : (U.map fun e => s(G.u e, G.v e)).Nodup := hSimple
    rw [List.nodup_iff_injective_getElem] at hnd
    have h1 := hnd (a₁ := ⟨j1.val, by simpa using j1.isLt⟩) (a₂ := ⟨j2.val, by simpa using j2.isLt⟩)
      (by simpa [φ] using heq)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hφ_img : Finset.univ.image φ = U_E := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, U_E, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨U[j.val]'j.isLt, List.getElem_mem j.isLt, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      exact ⟨⟨j, hj⟩, rfl⟩
  have hE_of_perm : ∀ π : Equiv.Perm (Fin U.length),
      (((List.finRange k).map fun i => U[(π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).val]'
          (π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).isLt).map
        (fun e => (G.u e, G.v e)) |>.map (fun p => s(p.1, p.2))).toFinset =
      (prefixSet hk π).image φ := by
    intro π
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
      Finset.mem_image, prefixSet, Finset.mem_univ]
    constructor
    · rintro ⟨p, ⟨e, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨j, ⟨i, rfl⟩, rfl⟩
      exact ⟨(G.u (U[(π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).val]'(π _).isLt),
              G.v (U[(π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).val]'(π _).isLt)),
        ⟨U[(π ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).val]'(π _).isLt, ⟨i, rfl⟩, rfl⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · -- AlwaysCorrect
    intro c hc
    unfold sampleEdgesLV at hc
    rw [mem_support_seq_iff] at hc
    obtain ⟨c1, _, c2, hc2, rfl⟩ := hc
    rw [mem_support_ofComp_iff] at hc2; subst hc2
    simp only [Comp.bind_val', Comp.emitN_val]
    have hEeq := hE_of_perm c1.val
    refine ⟨?_, ?_, rfl⟩
    · change _ ⊆ U_E
      rw [hEeq, ← hφ_img]
      exact Finset.image_subset_image (Finset.subset_univ _)
    · rw [hEeq, Finset.card_image_of_injective _ hφ_inj, prefixSet_card hk c1.val]
  · -- Exact pushforward to `uniformPowersetCardPMF`
    have hpush : LVComp.pmfMap (fun S : SampleGraph G.t => S.E) (valPMF (sampleEdgesLV G U hSimple k hk)) =
        LVComp.pmfMap (fun T : Finset (Fin U.length) => T.image φ)
          (LVComp.pmfMap (prefixSet hk) (uniformPermPMF U.length)) := by
      unfold sampleEdgesLV
      rw [valPMF_seq]
      simp_rw [valPMF_ofComp, Comp.emitN_val]
      rw [valPMF_uniformPerm U.length]
      dsimp only [LVComp.pmfMap]
      rw [PMF.bind_bind, PMF.bind_bind]
      congr 1; funext π
      simp only [PMF.pure_bind]
      congr 1
      exact hE_of_perm π
    rw [hpush, pmfMap_prefixSet_uniformPerm hk]
    -- Image of uniform `k`-subset of `Fin U.length` under injection `φ` is uniform `k`-subset of `U_E`!
    set P1 := (Finset.univ : Finset (Fin U.length)).powersetCard k
    set P2 := U_E.powersetCard k
    have hcardP : P1.card = P2.card := by
      dsimp only [P1, P2]; rw [Finset.card_powersetCard, Finset.card_powersetCard, hcard]; simp
    ext S
    rw [LVComp.pmfMap_apply, tsum_eq_sum (s := P1) (by
      intro T hT; split_ifs
      · change (if T ∈ P1 then _ else 0) = 0; rw [if_neg hT]
      · rfl)]
    by_cases hS : S ∈ P2
    · change _ = if S ∈ P2 then (P2.card : ENNReal)⁻¹ else 0
      rw [if_pos hS]
      obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp hS
      -- Unique preimage `T0 ∈ P1` with `T0.image φ = S`
      let T0 : Finset (Fin U.length) := Finset.univ.filter fun j => φ j ∈ S
      have hT0_img : T0.image φ = S := by
        ext x
        simp only [Finset.mem_image, T0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          have hxU : x ∈ Finset.univ.image φ := hφ_img.symm ▸ hSU hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxU
          exact ⟨j, hx, rfl⟩
      have hT0_mem : T0 ∈ P1 := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [← Finset.card_image_of_injective T0 hφ_inj, hT0_img, hSc]
      rw [Finset.sum_eq_single T0]
      · rw [if_pos hT0_img.symm]
        change (if T0 ∈ P1 then (P1.card : ENNReal)⁻¹ else 0) = (P2.card : ENNReal)⁻¹
        rw [if_pos hT0_mem, hcardP]
      · intro T _ hne
        rw [if_neg]
        intro heq
        apply hne
        ext j
        have hmem : φ j ∈ T.image φ ↔ φ j ∈ T0.image φ := by rw [← heq, hT0_img]
        simpa [Finset.mem_image, hφ_inj.eq_iff] using hmem
      · intro hnot; exact absurd hT0_mem hnot
    · change _ = if S ∈ P2 then (P2.card : ENNReal)⁻¹ else 0
      rw [if_neg hS]
      apply Finset.sum_eq_zero
      intro T hT
      rw [if_neg]
      intro heq
      apply hS
      rw [heq]
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · rw [← hφ_img]; exact Finset.image_subset_image (Finset.subset_univ _)
      · rw [Finset.card_image_of_injective T hφ_inj, (Finset.mem_powersetCard.mp hT).2]
  · -- Expected cost `≤ 11 * U.length`
    unfold sampleEdgesLV
    rw [seq_expectedCost_exact]
    have hof : ∀ S : SampleGraph G.t,
        LVComp.expectedCost (LVComp.ofComp (Comp.emitN .arrayRead k S)) = (k : ENNReal) :=
      fun _ => by simp [LVComp.ofComp_expectedCost]
    simp_rw [hof, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have h1 : LVComp.expectedCost (uniformPerm U.length) ≤ 18 * (U.length : ENNReal) :=
      (uniformPerm_expectedCost_le U.length).trans
        (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
    have hk_enn : (k : ENNReal) ≤ (U.length : ENNReal) := by exact_mod_cast hk
    calc LVComp.expectedCost (uniformPerm U.length) + (k : ENNReal)
        ≤ 18 * (U.length : ENNReal) + (U.length : ENNReal) := add_le_add h1 hk_enn
      _ = 19 * (U.length : ENNReal) := by ring

/-! ## Section 4: Median Pruning (`findMinFeasible`) -/

/-- Find the smallest weight `a_* ∈ ws` satisfying `Z ≤ 2^pExp * a_*` (or `none` if none)
using BFPRT median selection + `Comp.doubleReal pExp`, costing `O(|ws| + log(|ws| + 1) * (pExp + 1))`. -/
private noncomputable def findMinFeasibleAux (pExp : ℕ) (Z : ℝ) : ℕ → List ℝ → Comp (Option ℝ)
  | 0, _ => Comp.pure none
  | _, [] => Comp.pure none
  | fuel + 1, x :: rest =>
    let ws := x :: rest
    let r := ws.length / 2
    have hr : r < ws.length := Nat.div_lt_self (Nat.succ_pos _) (by norm_num)
    Comp.bind (bfprtSelect ws r hr) fun m =>
    Comp.bind (Comp.doubleReal pExp m) fun pm =>
    Comp.bind (Comp.realLe Z pm) fun ok =>
    Comp.bind (partition3Comp m ws) fun parts =>
      if ok then
        Comp.bind (findMinFeasibleAux pExp Z fuel parts.1) fun sub =>
          match sub with
          | some a' => Comp.pure (some a')
          | none => Comp.pure (some m)
      else
        findMinFeasibleAux pExp Z fuel parts.2.2

/-- Public wrapper for median pruning. -/
noncomputable def findMinFeasible (pExp : ℕ) (Z : ℝ) (ws : List ℝ) : Comp (Option ℝ) :=
  findMinFeasibleAux pExp Z ws.length ws

private theorem partition3Comp_spec (piv : ℝ) (xs : List ℝ) :
    let res := (partition3Comp piv xs).val
    res.1 = xs.filter (fun x => decide (x < piv)) ∧
    res.2.1 = xs.filter (fun x => decide (x = piv)) ∧
    res.2.2 = xs.filter (fun x => decide (piv < x)) ∧
    (partition3Comp piv xs).cost ≤ 4 * xs.length := by
  induction xs with
  | nil => simp [partition3Comp]
  | cons x rest ih =>
    unfold partition3Comp
    simp only [Comp.bind_val', Comp.bind_cost', Comp.realLt, Comp.emit_val, Comp.emit_cost,
      List.filter_cons, List.length_cons]
    by_cases hlt : x < piv
    · have hne : x ≠ piv := ne_of_lt hlt
      have hngt : ¬ (piv < x) := not_lt.mpr (le_of_lt hlt)
      simp only [decide_eq_true hlt, ↓reduceIte, Comp.emitN_val, Comp.emitN_cost, hne, decide_false,
        hngt]
      exact ⟨by rw [ih.1], ih.2.1, ih.2.2.1, by omega⟩
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Comp.bind_val',
        Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      by_cases hgt : piv < x
      · have hne : x ≠ piv := ne_of_gt hgt
        simp only [decide_eq_true hgt, ↓reduceIte, Comp.emitN_val, Comp.emitN_cost, hne, decide_false]
        exact ⟨ih.1, ih.2.1, by rw [ih.2.2.1], by omega⟩
      · have heq : x = piv := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        simp only [heq, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.emitN_val,
          Comp.emitN_cost, decide_true]
        exact ⟨ih.1, by rw [ih.2.1], ih.2.2.1, by omega⟩

private theorem findMinFeasibleAux_spec (pExp : ℕ) (Z : ℝ) :
    ∀ (fuel : ℕ) (ws : List ℝ), ws.length ≤ fuel →
      let res := (findMinFeasibleAux pExp Z fuel ws).val
      (res = none ↔ ∀ w ∈ ws, (2 : ℝ) ^ pExp * w < Z) ∧
      (∀ a : ℝ, res = some a →
        a ∈ ws ∧ Z ≤ (2 : ℝ) ^ pExp * a ∧ ∀ w ∈ ws, Z ≤ (2 : ℝ) ^ pExp * w → a ≤ w) ∧
      (findMinFeasibleAux pExp Z fuel ws).cost ≤
        if ws.length = 0 then 0
        else 1016 * ws.length + (Nat.log 2 ws.length + 1) * (5*pExp + 5) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ws hlen
    have hnil : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [findMinFeasibleAux]
  | succ fuel ih =>
    intro ws hlen
    cases ws with
    | nil => simp [findMinFeasibleAux]
    | cons x rest =>
      let ws := x :: rest
      let r := ws.length / 2
      have hpos : 0 < ws.length := Nat.succ_pos _
      have hr : r < ws.length := Nat.div_lt_self hpos (by norm_num)
      have hsel := bfprtSelect_correct ws r hr
      have hsel_c := bfprtSelect_cost_le ws r hr
      let m := (bfprtSelect ws r hr).val
      have hpart := partition3Comp_spec m ws
      let lt := (partition3Comp m ws).val.1
      let eq := (partition3Comp m ws).val.2.1
      let gt := (partition3Comp m ws).val.2.2
      have hlt_eq : lt = ws.filter (fun w => decide (w < m)) := hpart.1
      have heq_eq : eq = ws.filter (fun w => decide (w = m)) := hpart.2.1
      have hgt_eq : gt = ws.filter (fun w => decide (m < w)) := hpart.2.2.1
      have hlt_len : lt.length ≤ r := by rw [hlt_eq]; exact hsel.2.1
      have hle_count : (ws.filter fun w => decide (w ≤ m)).length + gt.length = ws.length := by
        rw [hgt_eq]
        clear * -
        induction ws with
        | nil => simp
        | cons a tl iht =>
          simp only [List.filter_cons, List.length_cons]
          by_cases h : a ≤ m
          · have hn : ¬ m < a := not_lt_of_ge h
            simp [h, hn]; omega
          · have hg : m < a := lt_of_not_ge h
            simp [h, hg]; omega
      have hgt_len : gt.length ≤ r := by
        have hgt_le : r < (ws.filter fun w => decide (w ≤ m)).length := hsel.2.2
        omega
      have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ pExp := by positivity
      have hpow_mono : ∀ a b : ℝ, a ≤ b → (2 : ℝ) ^ pExp * a ≤ (2 : ℝ) ^ pExp * b :=
        fun a b hab => mul_le_mul_of_nonneg_left hab h2p_pos.le
      have hpow_smono : ∀ a b : ℝ, a < b → (2 : ℝ) ^ pExp * a < (2 : ℝ) ^ pExp * b :=
        fun a b hab => mul_lt_mul_of_pos_left hab h2p_pos
      have hcost_step : ∀ (sub : List ℝ), sub.length ≤ r →
          500 * ws.length + 5*pExp + 3 + 6 * ws.length +
            (if sub.length = 0 then 0 else 1016 * sub.length + (Nat.log 2 sub.length + 1) * (5*pExp + 5)) ≤
          1016 * ws.length + (Nat.log 2 ws.length + 1) * (5*pExp + 5) := by
        intro sub hsub
        by_cases hs0 : sub.length = 0
        · rw [if_pos hs0]
          have : 1 * (5*pExp + 5) ≤ (Nat.log 2 ws.length + 1) * (5*pExp + 5) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · rw [if_neg hs0]
          have hsub_pos : 1 ≤ sub.length := Nat.pos_of_ne_zero hs0
          have hws2 : 2 ≤ ws.length := by omega
          have hlog : Nat.log 2 sub.length + 1 ≤ Nat.log 2 ws.length := by
            have h1 : Nat.log 2 sub.length ≤ Nat.log 2 (ws.length / 2) := Nat.log_mono_right hsub
            have h2 : Nat.log 2 (ws.length / 2) + 1 = Nat.log 2 ws.length :=
              (Nat.log_of_one_lt_of_le (by norm_num) hws2).symm
            omega
          have hmul_log : (Nat.log 2 sub.length + 1) * (5*pExp + 5) + (5*pExp + 5) ≤
              (Nat.log 2 ws.length + 1) * (5*pExp + 5) := by
            have : (Nat.log 2 sub.length + 2) * (5*pExp + 5) ≤ (Nat.log 2 ws.length + 1) * (5*pExp + 5) :=
              Nat.mul_le_mul_right _ (by omega)
            linarith
          have hlin : 1016 * sub.length ≤ 508 * ws.length := by omega
          omega
      have hws_len : ws.length ≤ fuel + 1 := hlen
      unfold findMinFeasibleAux
      simp only [Comp.bind_val', Comp.bind_cost', Comp.doubleReal_val, Comp.doubleReal_cost,
        Comp.realLe_cost]
      change (let res := (if (Comp.realLe Z ((2 : ℝ) ^ pExp * m)).val = true then
          Comp.bind (findMinFeasibleAux pExp Z fuel lt) fun aOpt =>
            match aOpt with | some a' => Comp.pure (some a') | none => Comp.pure (some m)
        else findMinFeasibleAux pExp Z fuel gt).val
        (res = none ↔ ∀ w ∈ ws, (2 : ℝ) ^ pExp * w < Z) ∧
        (∀ a : ℝ, res = some a → a ∈ ws ∧ Z ≤ (2 : ℝ) ^ pExp * a ∧ ∀ w ∈ ws, Z ≤ (2 : ℝ) ^ pExp * w → a ≤ w) ∧
        (bfprtSelect ws r hr).cost + (5*pExp+2 + (1 + ((partition3Comp m ws).cost +
          (if (Comp.realLe Z ((2 : ℝ) ^ pExp * m)).val = true then
            Comp.bind (findMinFeasibleAux pExp Z fuel lt) fun aOpt =>
              match aOpt with | some a' => Comp.pure (some a') | none => Comp.pure (some m)
          else findMinFeasibleAux pExp Z fuel gt).cost))) ≤
          if ws.length = 0 then 0 else 1016 * ws.length + (Nat.log 2 ws.length + 1) * (5*pExp + 5))
      dsimp only
      have hrealLe_eq : (Comp.realLe Z ((2 : ℝ) ^ pExp * m)).val = decide (Z ≤ (2 : ℝ) ^ pExp * m) := rfl
      rw [hrealLe_eq]
      by_cases hok : Z ≤ (2 : ℝ) ^ pExp * m
      · simp only [decide_eq_true hok, ↓reduceIte, Comp.bind_val', Comp.bind_cost']
        have hih := ih lt (by omega)
        have hlt_sub : ∀ w ∈ lt, w ∈ ws ∧ w < m := by
          intro w hw; rw [hlt_eq, List.mem_filter] at hw; exact ⟨hw.1, of_decide_eq_true hw.2⟩
        cases hsub : (findMinFeasibleAux pExp Z fuel lt).val with
        | none =>
          simp only [Comp.pure_val, Comp.pure_cost, add_zero]
          have hnone : ∀ w ∈ lt, (2 : ℝ) ^ pExp * w < Z := hih.1.mp hsub
          refine ⟨by simp; exact ⟨m, hsel.1, hok⟩, fun a ha => ?_, ?_⟩
          · cases ha
            refine ⟨hsel.1, hok, fun w hw hfeas => ?_⟩
            by_contra hlt_w
            push Not at hlt_w
            have hw_lt : w ∈ lt := by rw [hlt_eq, List.mem_filter]; exact ⟨hw, decide_eq_true hlt_w⟩
            exact not_lt_of_ge hfeas (hnone w hw_lt)
          · rw [if_neg (ne_of_gt hpos)]
            have hc1 := hsel_c; have hc2 := hpart.2.2.2; have hc3 := hih.2.2
            have hs := hcost_step lt hlt_len
            omega
        | some a' =>
          simp only [Comp.pure_val, Comp.pure_cost, add_zero]
          obtain ⟨ha'_lt, ha'_feas, ha'_min⟩ := hih.2.1 a' hsub
          obtain ⟨ha'_ws, ha'_lt_m⟩ := hlt_sub a' ha'_lt
          refine ⟨by simp; exact ⟨a', ha'_ws, ha'_feas⟩, fun a ha => ?_, ?_⟩
          · cases ha
            refine ⟨ha'_ws, ha'_feas, fun w hw hfeas => ?_⟩
            by_cases hwm : w < m
            · exact ha'_min w (by rw [hlt_eq, List.mem_filter]; exact ⟨hw, decide_eq_true hwm⟩) hfeas
            · exact le_trans ha'_lt_m.le (le_of_not_gt hwm)
          · rw [if_neg (ne_of_gt hpos)]
            have hc1 := hsel_c; have hc2 := hpart.2.2.2; have hc3 := hih.2.2
            have hs := hcost_step lt hlt_len
            omega
      · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte]
        have hlt_Z : (2 : ℝ) ^ pExp * m < Z := lt_of_not_ge hok
        have hih := ih gt (by omega)
        have hgt_sub : ∀ w ∈ gt, w ∈ ws ∧ m < w := by
          intro w hw; rw [hgt_eq, List.mem_filter] at hw; exact ⟨hw.1, of_decide_eq_true hw.2⟩
        refine ⟨?_, fun a ha => ?_, ?_⟩
        · rw [hih.1]
          constructor
          · intro hall w hw
            by_cases hmw : m < w
            · exact hall w (by rw [hgt_eq, List.mem_filter]; exact ⟨hw, decide_eq_true hmw⟩)
            · exact lt_of_le_of_lt (hpow_mono w m (le_of_not_gt hmw)) hlt_Z
          · intro hall w hw; exact hall w (hgt_sub w hw).1
        · obtain ⟨ha_gt, ha_feas, ha_min⟩ := hih.2.1 a ha
          refine ⟨(hgt_sub a ha_gt).1, ha_feas, fun w hw hfeas => ?_⟩
          have hmw : m < w := by
            by_contra hle; push Not at hle
            exact not_lt_of_ge hfeas (lt_of_le_of_lt (hpow_mono w m hle) hlt_Z)
          exact ha_min w (by rw [hgt_eq, List.mem_filter]; exact ⟨hw, decide_eq_true hmw⟩) hfeas
        · rw [if_neg (ne_of_gt hpos)]
          have hc1 := hsel_c; have hc2 := hpart.2.2.2; have hc3 := hih.2.2
          have hs := hcost_step gt hgt_len
          omega

theorem findMinFeasible_spec (pExp : ℕ) (Z : ℝ) (ws : List ℝ) :
    let res := (findMinFeasible pExp Z ws).val
    (res = none ↔ ∀ w ∈ ws, (2 : ℝ) ^ pExp * w < Z) ∧
    (∀ a : ℝ, res = some a →
      a ∈ ws ∧ Z ≤ (2 : ℝ) ^ pExp * a ∧ ∀ w ∈ ws, Z ≤ (2 : ℝ) ^ pExp * w → a ≤ w) ∧
    (findMinFeasible pExp Z ws).cost ≤
      if ws.length = 0 then 0
      else 1016 * ws.length + (Nat.log 2 ws.length + 1) * (5*pExp + 5) :=
  findMinFeasibleAux_spec pExp Z ws.length ws (le_refl _)

/-! ## Section 5: Grouping by Table Index & Single Certificate Round -/

/-- Lift a `SubWalk` in a simple subgraph `E ⊆ U_E` to a `PivotGraph.Walk G` of the exact same length. -/
private theorem subWalk_to_pivotWalk {G : PivotGraph} {U : List (Fin G.M)}
    (hSimple : SimpleEdgeList G U) {E : Finset (Sym2 (Fin G.t))}
    (hEsub : E ⊆ (U.map fun e => s(G.u e, G.v e)).toFinset) :
    ∀ {x y : Fin G.t} (p : SubWalk E x y),
      ∃ q : G.Walk x y, q.len = p.len (simpleEdgeWeight G U) := by
  intro x y p
  induction p with
  | nil x => exact ⟨.nil x, rfl⟩
  | @cons x y z h rest ih =>
    obtain ⟨q, hq⟩ := ih
    have hmem : s(x, y) ∈ (U.map fun e => s(G.u e, G.v e)).toFinset := hEsub h
    obtain ⟨e, heU, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    have hstep : G.EdgeStep x y e := (G.edgeStep_iff_sym2).mpr heq
    have hw : simpleEdgeWeight G U s(x, y) = G.a e := by
      rw [← heq]; exact simpleEdgeWeight_eq hSimple heU
    refine ⟨.cons e hstep q, ?_⟩
    simp [PivotGraph.Walk.len, SubWalk.len, hq, hw]

/-- Split a list of `(idx, e)` pairs sorted by `idx` into contiguous groups of equal `idx`. -/
private def splitGroupsAux {T α : Type} [DecidableEq T] :
    List (T × α) → Option (T × List α) → List (T × List α) → Comp (List (T × List α))
  | [], none, acc => Comp.pure acc
  | [], some g, acc => Comp.pure (g :: acc)
  | (k, x) :: rest, none, acc =>
    Comp.bind (Comp.emit .arrayRead ()) fun _ =>
      splitGroupsAux rest (some (k, [x])) acc
  | (k, x) :: rest, some (curK, curXs), acc =>
    Comp.bind (Comp.emit .wordCmp ()) fun _ =>
      if curK = k then
        splitGroupsAux rest (some (curK, x :: curXs)) acc
      else
        splitGroupsAux rest (some (k, [x])) ((curK, curXs) :: acc)

private theorem splitGroupsAux_spec {k : ℕ} {α : Type} :
    ∀ (xs : List (Fin k × α)) (cur : Option (Fin k × List α)) (acc : List (Fin k × List α)),
      xs.Pairwise (fun a b => a.1 ≤ b.1) →
      (acc.map Prod.fst).Nodup →
      (∀ g ∈ acc, ∀ p ∈ xs, g.1 < p.1) →
      (match cur with
        | none => True
        | some (ck, _) => (∀ g ∈ acc, g.1 < ck) ∧ (∀ p ∈ xs, ck ≤ p.1)) →
      let res := (splitGroupsAux xs cur acc).val
      (res.map Prod.fst).Nodup ∧
      (res.map (fun g => g.2.length)).sum =
        (acc.map (fun g => g.2.length)).sum +
        (match cur with | none => 0 | some (_, c) => c.length) + xs.length ∧
      (∀ p : Fin k × α,
        (∃ g ∈ res, g.1 = p.1 ∧ p.2 ∈ g.2) ↔
        p ∈ xs ∨ (∃ g ∈ acc, g.1 = p.1 ∧ p.2 ∈ g.2) ∨
        (match cur with | none => False | some (ck, c) => ck = p.1 ∧ p.2 ∈ c)) ∧
      (splitGroupsAux xs cur acc).cost = xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro cur acc _ hnd _ hcur
    cases cur with
    | none =>
      simp only [splitGroupsAux, Comp.pure_val, Comp.pure_cost, List.length_nil]
      exact ⟨hnd, by simp, fun p => by simp, trivial⟩
    | some g =>
      rcases g with ⟨ck, c⟩
      simp only [splitGroupsAux, Comp.pure_val, Comp.pure_cost, List.length_nil]
      have hnd' : ((ck, c) :: acc |>.map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem
        obtain ⟨g', hg', hgeq⟩ := List.mem_map.mp hmem
        dsimp only at hgeq
        have hlt := hcur.1 g' hg'
        rw [hgeq] at hlt
        exact lt_irrefl ck hlt
      refine ⟨hnd', ?_, fun p => ?_, trivial⟩
      · simp [add_comm]
      · simp only [List.not_mem_nil, false_or, List.mem_cons]
        constructor
        · rintro ⟨g', rfl | hg', h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl ⟨g', hg', h1, h2⟩
        · rintro (⟨g', hg', h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨g', Or.inr hg', h1, h2⟩
          · exact ⟨(ck, c), Or.inl rfl, h1, h2⟩
  | cons q rest ih =>
    intro cur acc hpair hnd hacc_lt hcur
    rcases q with ⟨qk, qx⟩
    obtain ⟨hq_le, hrest_pair⟩ := List.pairwise_cons.mp hpair
    cases cur with
    | none =>
      unfold splitGroupsAux
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_cost, List.length_cons]
      have hih := ih (some (qk, [qx])) acc hrest_pair hnd
        (fun g hg p hp => hacc_lt g hg p (List.mem_cons_of_mem _ hp))
        ⟨fun g hg => hacc_lt g hg (qk, qx) (List.mem_cons_self ..), hq_le⟩
      refine ⟨hih.1, ?_, fun p => ?_, by omega⟩
      · have hs := hih.2.1; simp only [List.length_singleton] at hs; omega
      · rw [hih.2.2.1 p]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (hr | ha | ⟨h1, h2⟩)
          · exact Or.inl (Or.inr hr)
          · exact Or.inr ha
          · exact Or.inl (Or.inl (Prod.ext h1.symm h2))
        · rintro ((rfl | hr) | ha)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl hr
          · exact Or.inr (Or.inl ha)
    | some g =>
      rcases g with ⟨ck, c⟩
      unfold splitGroupsAux
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_cost, List.length_cons]
      by_cases hsame : ck = qk
      · rw [if_pos hsame]
        have hih := ih (some (ck, qx :: c)) acc hrest_pair hnd
          (fun g hg p hp => hacc_lt g hg p (List.mem_cons_of_mem _ hp))
          ⟨hcur.1, fun p hp => hsame ▸ hq_le p hp⟩
        refine ⟨hih.1, ?_, fun p => ?_, by omega⟩
        · have hs := hih.2.1; simp only [List.length_cons] at hs; omega
        · rw [hih.2.2.1 p]
          simp only [List.mem_cons]
          constructor
          · rintro (hr | ha | ⟨h1, rfl | h2⟩)
            · exact Or.inl (Or.inr hr)
            · exact Or.inr (Or.inl ha)
            · exact Or.inl (Or.inl (Prod.ext (h1.symm.trans hsame) rfl))
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · rintro ((rfl | hr) | ha | ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨hsame, Or.inl rfl⟩)
            · exact Or.inl hr
            · exact Or.inr (Or.inl ha)
            · exact Or.inr (Or.inr ⟨h1, Or.inr h2⟩)
      · rw [if_neg hsame]
        have hck_lt : ck < qk := lt_of_le_of_ne (hcur.2 (qk, qx) (List.mem_cons_self ..)) hsame
        have hnd' : (((ck, c) :: acc).map Prod.fst).Nodup := by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          intro hmem
          obtain ⟨g', hg', hgeq⟩ := List.mem_map.mp hmem
          dsimp only at hgeq
          have hlt := hcur.1 g' hg'
          rw [hgeq] at hlt
          exact lt_irrefl ck hlt
        have hih := ih (some (qk, [qx])) ((ck, c) :: acc) hrest_pair hnd'
          (fun g hg p hp => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact lt_of_lt_of_le hck_lt (hq_le p hp)
            · exact hacc_lt g hg' p (List.mem_cons_of_mem _ hp))
          ⟨fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact hck_lt
            · exact lt_trans (hcur.1 g hg') hck_lt,
           hq_le⟩
        refine ⟨hih.1, ?_, fun p => ?_, by omega⟩
        · have hs := hih.2.1; simp only [List.map_cons, List.sum_cons, List.length_singleton] at hs; omega
        · rw [hih.2.2.1 p]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (hr | ⟨g', rfl | hg', h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl (Or.inr hr)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
            · exact Or.inr (Or.inl ⟨g', hg', h1, h2⟩)
            · exact Or.inl (Or.inl (Prod.ext h1.symm h2))
          · rintro ((rfl | hr) | ⟨g', hg', h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inl hr
            · exact Or.inr (Or.inl ⟨g', Or.inr hg', h1, h2⟩)
            · exact Or.inr (Or.inl ⟨(ck, c), Or.inl rfl, h1, h2⟩)

/-- Partition edges in a group by comparing `a_* ≤ G.a e`, qualifying those with `a_* ≤ G.a e`. -/
private noncomputable def filterQualGroup (G : PivotGraph) (aStar : ℝ) (recPos : ℕ) :
    List (Fin G.M) → (Fin G.M → ℕ) → List (Fin G.M) → Comp ((Fin G.M → ℕ) × List (Fin G.M))
  | [], assign, rem => Comp.pure (assign, rem)
  | e :: rest, assign, rem =>
    Comp.bind (Comp.realLe aStar (G.a e)) fun ok =>
      if ok then
        Comp.bind (Comp.emit .arrayWrite (Function.update assign e recPos)) fun assign' =>
          filterQualGroup G aStar recPos rest assign' rem
      else
        Comp.bind (Comp.emit .arrayWrite (e :: rem)) fun rem' =>
          filterQualGroup G aStar recPos rest assign rem'

private theorem filterQualGroup_spec (G : PivotGraph) (aStar : ℝ) (recPos : ℕ) :
    ∀ (es : List (Fin G.M)) (assign : Fin G.M → ℕ) (rem : List (Fin G.M)),
      let res := (filterQualGroup G aStar recPos es assign rem).val
      (∀ e, e ∉ es → res.1 e = assign e) ∧
      (∀ e ∈ es, aStar ≤ G.a e → res.1 e = recPos) ∧
      (∀ e ∈ es, G.a e < aStar → res.1 e = assign e) ∧
      (∀ e, e ∈ res.2 ↔ e ∈ rem ∨ (e ∈ es ∧ G.a e < aStar)) ∧
      res.2.length = rem.length + (es.filter fun e => decide (G.a e < aStar)).length ∧
      (filterQualGroup G aStar recPos es assign rem).cost = 2 * es.length := by
  intro es
  induction es with
  | nil => intro assign rem; simp [filterQualGroup]
  | cons x rest ih =>
    intro assign rem
    unfold filterQualGroup
    simp only [Comp.bind_val', Comp.bind_cost', Comp.realLe_cost,
      List.length_cons, List.filter_cons]
    have hle_eq : (Comp.realLe aStar (G.a x)).val = decide (aStar ≤ G.a x) := rfl
    rw [hle_eq]
    by_cases hok : aStar ≤ G.a x
    · have hnlt : ¬ G.a x < aStar := not_lt_of_ge hok
      simp only [decide_eq_true hok, decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte,
        Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      have hih := ih (Function.update assign x recPos) rem
      refine ⟨fun e he => ?_, fun e he ha => ?_, fun e he ha => ?_, fun e => ?_, by omega, by omega⟩
      · have hex : e ≠ x := fun h => he (h ▸ List.mem_cons_self ..)
        have hnr : e ∉ rest := fun h => he (List.mem_cons_of_mem _ h)
        rw [hih.1 e hnr, Function.update_of_ne hex]
      · rcases List.mem_cons.mp he with rfl | hr
        · by_cases her : e ∈ rest
          · exact hih.2.1 e her ha
          · rw [hih.1 e her, Function.update_self]
        · exact hih.2.1 e hr ha
      · rcases List.mem_cons.mp he with rfl | hr
        · exact absurd ha hnlt
        · have hex : e ≠ x := fun h => hnlt (h ▸ ha)
          rw [hih.2.2.1 e hr ha, Function.update_of_ne hex]
      · rw [hih.2.2.2.1 e]
        constructor
        · rintro (h | ⟨hr, hlt⟩)
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem _ hr, hlt⟩
        · rintro (h | ⟨hm, hlt⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hm with rfl | hr
            · exact absurd hlt hnlt
            · exact Or.inr ⟨hr, hlt⟩
    · have hlt : G.a x < aStar := lt_of_not_ge hok
      simp only [decide_eq_false hok, decide_eq_true hlt, Bool.false_eq_true, ↓reduceIte,
        Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.length_cons]
      have hih := ih assign (x :: rem)
      have hih_len := hih.2.2.2.2.1
      simp only [List.length_cons] at hih_len
      refine ⟨fun e he => hih.1 e (fun h => he (List.mem_cons_of_mem _ h)),
        fun e he ha => ?_, fun e he ha => ?_, fun e => ?_, by omega, by omega⟩
      · rcases List.mem_cons.mp he with rfl | hr
        · exact absurd ha hok
        · exact hih.2.1 e hr ha
      · rcases List.mem_cons.mp he with rfl | hr
        · by_cases her : e ∈ rest
          · exact hih.2.2.1 e her ha
          · exact hih.1 e her
        · exact hih.2.2.1 e hr ha
      · rw [hih.2.2.2.1 e, List.mem_cons]
        constructor
        · rintro ((rfl | hr) | ⟨hm, hlt'⟩)
          · exact Or.inr ⟨List.mem_cons_self .., hlt⟩
          · exact Or.inl hr
          · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hlt'⟩
        · rintro (hr | ⟨hm, hlt'⟩)
          · exact Or.inl (Or.inr hr)
          · rcases List.mem_cons.mp hm with rfl | hmr
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hmr, hlt'⟩

/-- Process all groups `(idx, edges)` in `Comp`, running median pruning (`findMinFeasible`) on each
group, recording `a_*` in `recorded`, updating `assign : Fin G.M → ℕ` with the index in `recorded`
of each qualified edge's certificate weight, and collecting all unqualified edges into `rem`. -/
private noncomputable def processGroups (G : PivotGraph) (table : List ℝ) :
    List (Fin table.length × List (Fin G.M)) →
    (Fin G.M → ℕ) → List (Fin G.M) → List ℝ →
    Comp ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ)
  | [], assign, rem, recW => Comp.pure (assign, rem, recW)
  | (idx, es) :: rest, assign, rem, recW =>
    let Z := table[idx.val]'idx.isLt
    Comp.bind (findMinFeasible (certPExp G) Z (es.map G.a)) fun aOpt =>
      match aOpt with
      | none =>
        Comp.bind (Comp.emitN .arrayWrite es.length (es ++ rem)) fun rem' =>
          processGroups G table rest assign rem' recW
      | some aStar =>
        let pos := recW.length
        Comp.bind (filterQualGroup G aStar pos es assign rem) fun qr =>
          Comp.bind (Comp.emit .arrayWrite (recW ++ [aStar])) fun recW' =>
            processGroups G table rest qr.1 qr.2 recW'

private noncomputable def processGroupsCached (G : PivotGraph) (table : List ℝ) (exponent : ℕ) :
    List (Fin table.length × List (Fin G.M)) →
    (Fin G.M → ℕ) → List (Fin G.M) → List ℝ →
    Comp ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ)
  | [], assign, rem, recW => Comp.pure (assign, rem, recW)
  | (idx, es) :: rest, assign, rem, recW =>
    let Z := table[idx.val]'idx.isLt
    Comp.bind (findMinFeasible exponent Z (es.map G.a)) fun aOpt =>
      match aOpt with
      | none =>
        Comp.bind (Comp.emitN .arrayWrite es.length (es ++ rem)) fun rem' =>
          processGroupsCached G table exponent rest assign rem' recW
      | some aStar =>
        let pos := recW.length
        Comp.bind (filterQualGroup G aStar pos es assign rem) fun qr =>
          Comp.bind (Comp.emit .arrayWrite (recW ++ [aStar])) fun recW' =>
            processGroupsCached G table exponent rest qr.1 qr.2 recW'

private theorem processGroupsCached_eq (G : PivotGraph) (table : List ℝ)
    (gs : List (Fin table.length × List (Fin G.M)))
    (assign : Fin G.M → ℕ) (rem : List (Fin G.M)) (recW : List ℝ) :
    processGroupsCached G table (certPExp G) gs assign rem recW =
      processGroups G table gs assign rem recW := by
  induction gs generalizing assign rem recW with
  | nil => rfl
  | cons head rest ih =>
      rcases head with ⟨idx,es⟩
      simp only [processGroupsCached,processGroups]
      simp_rw [ih]

private theorem processGroups_spec (G : PivotGraph) (table : List ℝ) (hmaxLog : ℕ) :
    ∀ (gs : List (Fin table.length × List (Fin G.M)))
      (assign : Fin G.M → ℕ) (rem : List (Fin G.M)) (recW : List ℝ),
      rem.Nodup →
      (∀ g ∈ gs, g.2.Nodup) →
      (∀ g ∈ gs, ∀ e ∈ g.2, e ∉ rem) →
      gs.Pairwise (fun g1 g2 => ∀ e ∈ g1.2, e ∉ g2.2) →
      (∀ g ∈ gs, g.2.length = 0 ∨ Nat.log 2 g.2.length + 1 ≤ hmaxLog) →
      let res := (processGroups G table gs assign rem recW).val
      recW.length ≤ res.2.2.length ∧
      res.2.2.length ≤ recW.length + gs.length ∧
      (∀ i (hi : i < recW.length) (hi' : i < res.2.2.length), res.2.2[i]'hi' = recW[i]'hi) ∧
      (∀ e, (∀ g ∈ gs, e ∉ g.2) → res.1 e = assign e) ∧
      res.2.1.Nodup ∧
      (∀ e ∈ rem, e ∈ res.2.1) ∧
      (∀ g ∈ gs, ∀ e ∈ g.2,
        e ∈ res.2.1 ∨
        (∃ hlt : res.1 e < res.2.2.length,
          let aStar := res.2.2[res.1 e]'hlt
          aStar ∈ Set.range G.a ∧
          aStar ≤ G.a e ∧
          table[g.1.val]'g.1.isLt ≤ certP G * aStar)) ∧
      (∀ e ∈ res.2.1,
        e ∈ rem ∨
        ∃ g ∈ gs, e ∈ g.2 ∧ certP G * G.a e < table[g.1.val]'g.1.isLt) ∧
      (processGroups G table gs assign rem recW).cost ≤
        1018 * (gs.map fun g => g.2.length).sum + gs.length * (hmaxLog * (5*certPExp G + 5) + 1) := by
  intro gs
  induction gs with
  | nil =>
    intro assign rem recW hrem_nd _ _ _ _
    simp [processGroups, hrem_nd]
  | cons hd rest ih =>
    intro assign rem recW hrem_nd hgs_nd hgs_rem hgs_pair hlog
    rcases hd with ⟨idx, es⟩
    have hes_nd : es.Nodup := hgs_nd (idx, es) (List.mem_cons_self ..)
    have hrest_nd : ∀ g ∈ rest, g.2.Nodup := fun g hg => hgs_nd g (List.mem_cons_of_mem _ hg)
    have hes_rem : ∀ e ∈ es, e ∉ rem := hgs_rem (idx, es) (List.mem_cons_self ..)
    have hrest_rem : ∀ g ∈ rest, ∀ e ∈ g.2, e ∉ rem := fun g hg => hgs_rem g (List.mem_cons_of_mem _ hg)
    obtain ⟨hes_disj, hrest_pair⟩ := List.pairwise_cons.mp hgs_pair
    have hlog_hd := hlog (idx, es) (List.mem_cons_self ..)
    dsimp only at hlog_hd
    have hlog_r : ∀ g ∈ rest, g.2.length = 0 ∨ Nat.log 2 g.2.length + 1 ≤ hmaxLog :=
      fun g hg => hlog g (List.mem_cons_of_mem _ hg)
    have hfm := findMinFeasible_spec (certPExp G) (table[idx.val]'idx.isLt) (es.map G.a)
    have hfm_cost : (findMinFeasible (certPExp G) (table[idx.val]'idx.isLt) (es.map G.a)).cost ≤
        1016 * es.length + hmaxLog * (5*certPExp G + 5) := by
      have hc := hfm.2.2
      rw [List.length_map] at hc
      by_cases h0 : es.length = 0
      · rw [if_pos h0] at hc; omega
      · rw [if_neg h0] at hc
        rcases hlog_hd with h0' | hle
        · exact absurd h0' h0
        · have hm := Nat.mul_le_mul_right (5*certPExp G + 5) hle
          omega
    have hcost_eq : ((idx, es) :: rest).length * (hmaxLog * (5*certPExp G + 5) + 1) =
        rest.length * (hmaxLog * (5*certPExp G + 5) + 1) + (hmaxLog * (5*certPExp G + 5) + 1) := by
      simp only [List.length_cons]; ring
    have hsum_eq : (((idx, es) :: rest).map fun g => g.2.length).sum =
        es.length + (rest.map fun g => g.2.length).sum := rfl
    cases ha : (findMinFeasible (certPExp G) (table[idx.val]'idx.isLt) (es.map G.a)).val with
    | none =>
      unfold processGroups
      simp only [Comp.bind_val', Comp.bind_cost', ha, Comp.emitN_val, Comp.emitN_cost]
      have hnone : ∀ w ∈ es.map G.a, certP G * w < table[idx.val]'idx.isLt := hfm.1.mp ha
      have happ_nd : (es ++ rem).Nodup :=
        List.nodup_append.mpr ⟨hes_nd, hrem_nd, fun e1 he1 e2 he2 heq => hes_rem e1 he1 (heq ▸ he2)⟩
      have hrest_app : ∀ g ∈ rest, ∀ e ∈ g.2, e ∉ es ++ rem := by
        intro g hg e he hmem
        rcases List.mem_append.mp hmem with hes | hrm
        · exact hes_disj g hg e hes he
        · exact hrest_rem g hg e he hrm
      have hih := ih assign (es ++ rem) recW happ_nd hrest_nd hrest_app hrest_pair hlog_r
      refine ⟨hih.1, by simp only [List.length_cons]; have := hih.2.1; omega, hih.2.2.1,
        fun e he => hih.2.2.2.1 e (fun g hg => he g (List.mem_cons_of_mem _ hg)),
        hih.2.2.2.2.1,
        fun e he => hih.2.2.2.2.2.1 e (List.mem_append_right es he),
        fun g hg e he => ?_, fun e he => ?_, ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hg'
        · exact Or.inl (hih.2.2.2.2.2.1 e (List.mem_append_left rem he))
        · exact hih.2.2.2.2.2.2.1 g hg' e he
      · rcases hih.2.2.2.2.2.2.2.1 e he with hrem | ⟨g, hg, heg, hlt⟩
        · rcases List.mem_append.mp hrem with hes | hrem0
          · exact Or.inr ⟨(idx, es), List.mem_cons_self .., hes, hnone (G.a e) (List.mem_map_of_mem hes)⟩
          · exact Or.inl hrem0
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, heg, hlt⟩
      · rw [hcost_eq, hsum_eq]; have := hih.2.2.2.2.2.2.2.2; omega
    | some aStar =>
      unfold processGroups
      simp only [Comp.bind_val', Comp.bind_cost', ha, Comp.emit_val, Comp.emit_cost]
      obtain ⟨ha_mem, ha_feas, ha_min⟩ := hfm.2.1 aStar ha
      have ha_range : aStar ∈ Set.range G.a := by
        obtain ⟨e0, _, rfl⟩ := List.mem_map.mp ha_mem
        exact ⟨e0, rfl⟩
      have hfq := filterQualGroup_spec G aStar recW.length es assign rem
      set assign1 := (filterQualGroup G aStar recW.length es assign rem).val.1
      set rem1 := (filterQualGroup G aStar recW.length es assign rem).val.2
      have hrem1_nd : rem1.Nodup := by
        -- Prove `rem1.Nodup` directly from `es.Nodup`, `rem.Nodup`, and disjointness!
        have hgen : ∀ (l : List (Fin G.M)) (a0 : Fin G.M → ℕ) (r0 : List (Fin G.M)),
            l.Nodup → r0.Nodup → (∀ e ∈ l, e ∉ r0) →
            (filterQualGroup G aStar recW.length l a0 r0).val.2.Nodup := by
          intro l
          induction l with
          | nil => intro a0 r0 _ hr0 _; exact hr0
          | cons y tl iht =>
            intro a0 r0 hnd hr0 hdj
            obtain ⟨hy_not, htl_nd⟩ := List.nodup_cons.mp hnd
            unfold filterQualGroup
            simp only [Comp.bind_val']
            by_cases hok : (Comp.realLe aStar (G.a y)).val = true
            · simp only [hok, ↓reduceIte, Comp.bind_val', Comp.emit_val]
              exact iht _ r0 htl_nd hr0 (fun e he => hdj e (List.mem_cons_of_mem _ he))
            · simp only [hok, ↓reduceIte, Comp.bind_val', Comp.emit_val]
              exact iht _ (y :: r0) htl_nd (List.nodup_cons.mpr ⟨hdj y (List.mem_cons_self ..), hr0⟩)
                (fun e he hm => by
                  rcases List.mem_cons.mp hm with rfl | hmr
                  · exact hy_not he
                  · exact hdj e (List.mem_cons_of_mem _ he) hmr)
        exact hgen es assign rem hes_nd hrem_nd hes_rem
      have hrest_rem1 : ∀ g ∈ rest, ∀ e ∈ g.2, e ∉ rem1 := by
        intro g hg e he hmem
        rcases (hfq.2.2.2.1 e).mp hmem with hrm | ⟨hes, _⟩
        · exact hrest_rem g hg e he hrm
        · exact hes_disj g hg e hes he
      have hih := ih assign1 rem1 (recW ++ [aStar]) hrem1_nd hrest_nd hrest_rem1 hrest_pair hlog_r
      have hrec_len : (recW ++ [aStar]).length = recW.length + 1 := by simp
      have hres_len_ge : recW.length + 1 ≤ (processGroups G table rest assign1 rem1 (recW ++ [aStar])).val.2.2.length := by
        have := hih.1; omega
      dsimp only [assign1, rem1] at hih hres_len_ge
      refine ⟨by omega, by simp only [List.length_cons]; have := hih.2.1; omega,
        fun i hi hi' => ?_, fun e he => ?_, hih.2.2.2.2.1,
        fun e he => hih.2.2.2.2.2.1 e ((hfq.2.2.2.1 e).mpr (Or.inl he)),
        fun g hg e he => ?_, fun e he => ?_, ?_⟩
      · have h1 := hih.2.2.1 i (by rw [hrec_len]; omega) hi'
        rw [h1, List.getElem_append_left hi]
      · rw [hih.2.2.2.1 e (fun g hg => he g (List.mem_cons_of_mem _ hg))]
        exact hfq.1 e (he (idx, es) (List.mem_cons_self ..))
      · rcases List.mem_cons.mp hg with rfl | hg'
        · by_cases hle : aStar ≤ G.a e
          · right
            have hnot_rest : ∀ g' ∈ rest, e ∉ g'.2 := fun g' hg' => hes_disj g' hg' e he
            have hass_eq : (processGroups G table rest assign1 rem1 (recW ++ [aStar])).val.1 e = recW.length := by
              rw [hih.2.2.2.1 e hnot_rest]
              exact hfq.2.1 e he hle
            have hlt : (processGroups G table rest assign1 rem1 (recW ++ [aStar])).val.1 e <
                (processGroups G table rest assign1 rem1 (recW ++ [aStar])).val.2.2.length := by
              rw [hass_eq]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hres_len_ge
            refine ⟨hlt, ?_⟩
            have hget : (processGroups G table rest assign1 rem1 (recW ++ [aStar])).val.2.2[
                (processGroups G table rest assign1 rem1 (recW ++ [aStar])).val.1 e]'hlt = aStar := by
              have h1 := hih.2.2.1 recW.length (by rw [hrec_len]; omega) (by omega)
              have h2 : (recW ++ [aStar])[recW.length]'(by rw [hrec_len]; omega) = aStar := by
                rw [List.getElem_append_right (le_refl _)]; simp
              simpa [hass_eq, h2] using h1
            dsimp only
            rw [hget]
            exact ⟨ha_range, hle, ha_feas⟩
          · left
            have hlt : G.a e < aStar := lt_of_not_ge hle
            exact hih.2.2.2.2.2.1 e ((hfq.2.2.2.1 e).mpr (Or.inr ⟨he, hlt⟩))
        · exact hih.2.2.2.2.2.2.1 g hg' e he
      · rcases hih.2.2.2.2.2.2.2.1 e he with hrem1 | ⟨g, hg, heg, hlt⟩
        · rcases (hfq.2.2.2.1 e).mp hrem1 with hrm | ⟨hes, hlt_a⟩
          · exact Or.inl hrm
          · refine Or.inr ⟨(idx, es), List.mem_cons_self .., hes, ?_⟩
            by_contra hge; push Not at hge
            exact not_le_of_gt hlt_a (ha_min (G.a e) (List.mem_map_of_mem hes) hge)
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, heg, hlt⟩
      · rw [hcost_eq, hsum_eq]
        have hc1 := hfq.2.2.2.2.2
        have hc2 := hih.2.2.2.2.2.2.2.2
        omega

/-- Split `List.finRange U.length` into disconnected edges (`rem0`) and connected `(idx, e)` pairs
in `O(U.length)` operations. -/
private def splitAnsAux {G : PivotGraph} (U : List (Fin G.M)) {T : ℕ}
    (ans : Fin U.length → Option (Fin T)) :
    List (Fin U.length) → List (Fin G.M) → List (Fin T × Fin G.M) →
    Comp (List (Fin G.M) × List (Fin T × Fin G.M))
  | [], rem0, conn => Comp.pure (rem0, conn)
  | i :: rest, rem0, conn =>
    Comp.bind (Comp.emitN .arrayRead 2 ()) fun _ =>
      match ans i with
      | none => splitAnsAux U ans rest ((U[i.val]'i.isLt) :: rem0) conn
      | some idx => splitAnsAux U ans rest rem0 ((idx, U[i.val]'i.isLt) :: conn)

private theorem splitAnsAux_spec {G : PivotGraph} (U : List (Fin G.M)) {T : ℕ}
    (ans : Fin U.length → Option (Fin T)) :
    ∀ (is : List (Fin U.length)) (rem0 : List (Fin G.M)) (conn : List (Fin T × Fin G.M)),
      U.Nodup → is.Nodup → rem0.Nodup → (conn.map Prod.snd).Nodup →
      (∀ i ∈ is, U[i.val]'i.isLt ∉ rem0) →
      (∀ i ∈ is, U[i.val]'i.isLt ∉ conn.map Prod.snd) →
      (∀ e ∈ rem0, e ∉ conn.map Prod.snd) →
      let res := (splitAnsAux U ans is rem0 conn).val
      res.1.Nodup ∧ (res.2.map Prod.snd).Nodup ∧
      (∀ e ∈ res.1, e ∉ res.2.map Prod.snd) ∧
      (∀ e, e ∈ res.1 ↔ e ∈ rem0 ∨ ∃ i ∈ is, U[i.val]'i.isLt = e ∧ ans i = none) ∧
      (∀ p : Fin T × Fin G.M, p ∈ res.2 ↔ p ∈ conn ∨ ∃ i ∈ is, U[i.val]'i.isLt = p.2 ∧ ans i = some p.1) ∧
      res.2.length ≤ conn.length + is.length ∧
      (splitAnsAux U ans is rem0 conn).cost = 2 * is.length := by
  intro is
  induction is with
  | nil =>
    intro rem0 conn _ _ hrm hc _ _ hdj
    simp only [splitAnsAux, Comp.pure_val, Comp.pure_cost]
    exact ⟨hrm, hc, hdj, fun e => by simp, fun p => by simp, by simp, by simp⟩
  | cons i rest ih =>
    intro rem0 conn hUnd his hrm hc hrm_i hc_i hdj
    obtain ⟨hi_not, hrest_nd⟩ := List.nodup_cons.mp his
    have hUi_not_rest : ∀ j ∈ rest, U[j.val]'j.isLt ≠ U[i.val]'i.isLt := by
      intro j hj heq
      rw [List.nodup_iff_injective_getElem] at hUnd
      exact hi_not (hUnd heq ▸ hj)
    unfold splitAnsAux
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_cost, List.length_cons]
    cases hansi : ans i with
    | none =>
      dsimp only
      have hih := ih ((U[i.val]'i.isLt) :: rem0) conn hUnd hrest_nd
        (List.nodup_cons.mpr ⟨hrm_i i (List.mem_cons_self ..), hrm⟩) hc
        (fun j hj hm => by
          rcases List.mem_cons.mp hm with heq | hmr
          · exact hUi_not_rest j hj heq
          · exact hrm_i j (List.mem_cons_of_mem _ hj) hmr)
        (fun j hj => hc_i j (List.mem_cons_of_mem _ hj))
        (fun e he => by
          rcases List.mem_cons.mp he with rfl | hmr
          · exact hc_i i (List.mem_cons_self ..)
          · exact hdj e hmr)
      refine ⟨hih.1, hih.2.1, hih.2.2.1, fun e => ?_, fun p => ?_, by have := hih.2.2.2.2.2.1; omega, by omega⟩
      · rw [hih.2.2.2.1 e, List.mem_cons]
        constructor
        · rintro ((rfl | hmr) | ⟨j, hj, rfl, haj⟩)
          · exact Or.inr ⟨i, List.mem_cons_self .., rfl, hansi⟩
          · exact Or.inl hmr
          · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, rfl, haj⟩
        · rintro (hmr | ⟨j, hj, rfl, haj⟩)
          · exact Or.inl (Or.inr hmr)
          · rcases List.mem_cons.mp hj with rfl | hjr
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨j, hjr, rfl, haj⟩
      · rw [hih.2.2.2.2.1 p]
        constructor
        · rintro (hc' | ⟨j, hj, h1, h2⟩)
          · exact Or.inl hc'
          · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, h1, h2⟩
        · rintro (hc' | ⟨j, hj, h1, h2⟩)
          · exact Or.inl hc'
          · rcases List.mem_cons.mp hj with rfl | hjr
            · rw [hansi] at h2; cases h2
            · exact Or.inr ⟨j, hjr, h1, h2⟩
    | some idx =>
      dsimp only
      have hih := ih rem0 ((idx, U[i.val]'i.isLt) :: conn) hUnd hrest_nd hrm
        (by rw [List.map_cons, List.nodup_cons]; exact ⟨hc_i i (List.mem_cons_self ..), hc⟩)
        (fun j hj => hrm_i j (List.mem_cons_of_mem _ hj))
        (fun j hj hm => by
          rw [List.map_cons, List.mem_cons] at hm
          rcases hm with heq | hmc
          · exact hUi_not_rest j hj heq
          · exact hc_i j (List.mem_cons_of_mem _ hj) hmc)
        (fun e he hm => by
          rw [List.map_cons, List.mem_cons] at hm
          rcases hm with rfl | hmc
          · exact hrm_i i (List.mem_cons_self ..) he
          · exact hdj e he hmc)
      refine ⟨hih.1, hih.2.1, hih.2.2.1, fun e => ?_, fun p => ?_, by have := hih.2.2.2.2.2.1; simp at this; omega, by omega⟩
      · rw [hih.2.2.2.1 e]
        constructor
        · rintro (hmr | ⟨j, hj, h1, h2⟩)
          · exact Or.inl hmr
          · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, h1, h2⟩
        · rintro (hmr | ⟨j, hj, h1, h2⟩)
          · exact Or.inl hmr
          · rcases List.mem_cons.mp hj with rfl | hjr
            · rw [hansi] at h2; cases h2
            · exact Or.inr ⟨j, hjr, h1, h2⟩
      · rw [hih.2.2.2.2.1 p, List.mem_cons]
        constructor
        · rintro ((rfl | hc') | ⟨j, hj, h1, h2⟩)
          · exact Or.inr ⟨i, List.mem_cons_self .., rfl, hansi⟩
          · exact Or.inl hc'
          · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, h1, h2⟩
        · rintro (hc' | ⟨j, hj, h1, h2⟩)
          · exact Or.inl (Or.inr hc')
          · rcases List.mem_cons.mp hj with rfl | hjr
            · rw [hansi] at h2
              have hidx_eq := Option.some.inj h2
              exact Or.inl (Or.inl (Prod.ext hidx_eq.symm h1.symm))
            · exact Or.inr ⟨j, hjr, h1, h2⟩

/-- Output of one accepted certificate round on residual simple edge list `U`. -/
private structure RoundOut (G : PivotGraph) (U : List (Fin G.M)) where
  assign : Fin G.M → ℕ
  remaining : List (Fin G.M)
  recorded : List ℝ
  rem_simple : SimpleEdgeList G remaining
  rem_sub : ∀ e ∈ remaining, e ∈ U
  rem_half : 2 * remaining.length ≤ U.length
  rec_len : recorded.length ≤ 1120 * G.t * uParam G.t
  qual_valid : ∀ e ∈ U, e ∈ remaining ∨
    ∃ hlt : assign e < recorded.length,
      let lam := recorded[assign e]'hlt
      lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam

/-- Deterministic post-processing of `estimateSample` output in one round of Algorithm 4:
groups connected edges by table index via `countingSort`, runs median pruning on each group,
and accepts iff at least half of `U` qualifies (`2 * remaining.length ≤ U.length`). -/
private noncomputable def qualifyByGroupsReference (G : PivotGraph) (U : List (Fin G.M))
    (out : EstimateOutput U.length) : Comp ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ) :=
  Comp.bind (splitAnsAux U out.ans (List.finRange U.length) [] []) fun sc =>
  Comp.bind (countingSort out.table.length Prod.fst sc.2) fun sortedConn =>
  Comp.bind (splitGroupsAux sortedConn none []) fun gs =>
    processGroups G out.table gs (fun _ => 0) sc.1 []

private theorem qualifyByGroupsReference_spec (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (out : EstimateOutput U.length)
    (htbl_len : out.table.length ≤ 1120 * G.t * uParam G.t) :
    let res := (qualifyByGroupsReference G U out).val
    res.2.1.Nodup ∧
    (∀ e ∈ res.2.1, e ∈ U) ∧
    res.2.2.length ≤ out.table.length ∧
    (∀ (i : Fin U.length),
      let e := U[i.val]'i.isLt
      e ∈ res.2.1 ∨
      ∃ (idx : Fin out.table.length), out.ans i = some idx ∧
        ∃ hlt : res.1 e < res.2.2.length,
          let lam := res.2.2[res.1 e]'hlt
          lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ out.table[idx.val]'idx.isLt ≤ certP G * lam) ∧
    (∀ (i : Fin U.length),
      let e := U[i.val]'i.isLt
      e ∈ res.2.1 →
      out.ans i = none ∨ certP G * G.a e < out.boundOf i) ∧
    (qualifyByGroupsReference G U out).cost ≤
      1030 * U.length + 301000 * G.t * (uParam G.t) ^ 3 := by
  dsimp only
  let scComp := splitAnsAux U out.ans (List.finRange U.length) [] []
  let sc := scComp.val
  have hsc := splitAnsAux_spec U out.ans (List.finRange U.length) [] []
    hSimple.nodup (List.nodup_finRange U.length) List.nodup_nil (by simp)
    (fun _ _ => List.not_mem_nil) (fun _ _ => by simp) (fun _ h => absurd h List.not_mem_nil)
  let csComp := countingSort out.table.length Prod.fst sc.2
  let sortedConn := csComp.val
  have hcs_perm : sortedConn.Perm sc.2 := countingSort_perm out.table.length Prod.fst sc.2
  have hcs_sort : sortedConn.Pairwise (fun a b => a.1 ≤ b.1) := countingSort_sorted out.table.length Prod.fst sc.2
  let sgComp := splitGroupsAux sortedConn none []
  let gs := sgComp.val
  have hsg := splitGroupsAux_spec sortedConn none [] hcs_sort List.nodup_nil
    (fun _ h => absurd h List.not_mem_nil) trivial
  -- Prove uniqueness of edges across `gs` (inherited from `sc.2.map Prod.snd` being `Nodup`!)
  have hsorted_nd_snd : (sortedConn.map Prod.snd).Nodup :=
    (hcs_perm.map Prod.snd).nodup_iff.mpr hsc.2.1
  have hgs_len : gs.length ≤ out.table.length := by
    have hnd : (gs.map Prod.fst).Nodup := hsg.1
    have := hnd.length_le_card
    simp only [List.length_map, Fintype.card_fin] at this
    exact this
  have hgs_sum : (gs.map fun g => g.2.length).sum = sortedConn.length := by
    simpa using hsg.2.1
  have hsorted_len : sortedConn.length ≤ U.length := by
    rw [hcs_perm.length_eq]; simpa [List.length_finRange] using hsc.2.2.2.2.2.1
  -- Auxiliary: every element in `gs` comes from `sortedConn` with unique `Prod.snd`!
  have hgs_nd_all : (∀ g ∈ gs, g.2.Nodup) ∧ gs.Pairwise (fun g1 g2 => ∀ e ∈ g1.2, e ∉ g2.2) := by
    -- Prove generally for `splitGroupsAux` on any list `xs` with `(xs.map Prod.snd).Nodup`!
    have hgen : ∀ (xs : List (Fin out.table.length × Fin G.M))
        (cur : Option (Fin out.table.length × List (Fin G.M)))
        (acc : List (Fin out.table.length × List (Fin G.M))),
        (xs.map Prod.snd).Nodup →
        (∀ g ∈ acc, g.2.Nodup) →
        acc.Pairwise (fun g1 g2 => ∀ e ∈ g1.2, e ∉ g2.2) →
        (∀ g ∈ acc, ∀ p ∈ xs, p.2 ∉ g.2) →
        (match cur with
          | none => True
          | some (_, c) => c.Nodup ∧ (∀ g ∈ acc, ∀ e ∈ c, e ∉ g.2) ∧ (∀ p ∈ xs, p.2 ∉ c)) →
        let res := (splitGroupsAux xs cur acc).val
        (∀ g ∈ res, g.2.Nodup) ∧ res.Pairwise (fun g1 g2 => ∀ e ∈ g1.2, e ∉ g2.2) := by
      intro xs
      induction xs with
      | nil =>
        intro cur acc _ ha_nd ha_pair _ hcur
        cases cur with
        | none => exact ⟨ha_nd, ha_pair⟩
        | some g =>
          rcases g with ⟨ck, c⟩
          simp only [splitGroupsAux, Comp.pure_val]
          refine ⟨fun g' hg' => ?_, List.pairwise_cons.mpr ⟨hcur.2.1, ha_pair⟩⟩
          rcases List.mem_cons.mp hg' with rfl | hg''
          · exact hcur.1
          · exact ha_nd g' hg''
      | cons q rest ih =>
        intro cur acc hxs_nd ha_nd ha_pair ha_disj hcur
        rcases q with ⟨qk, qx⟩
        rw [List.map_cons, List.nodup_cons] at hxs_nd
        obtain ⟨hqx_not, hrest_nd⟩ := hxs_nd
        have hqx_rest : ∀ p ∈ rest, p.2 ≠ qx := fun p hp heq => hqx_not (List.mem_map.mpr ⟨p, hp, heq⟩)
        cases cur with
        | none =>
          unfold splitGroupsAux; simp only [Comp.bind_val', Comp.emit_val]
          exact ih (some (qk, [qx])) acc hrest_nd ha_nd ha_pair
            (fun g hg p hp => ha_disj g hg p (List.mem_cons_of_mem _ hp))
            ⟨List.nodup_singleton qx,
             fun g hg e he => by rw [List.mem_singleton.mp he]; exact ha_disj g hg (qk, qx) (List.mem_cons_self ..),
             fun p hp hm => hqx_rest p hp (List.mem_singleton.mp hm)⟩
        | some g =>
          rcases g with ⟨ck, c⟩
          unfold splitGroupsAux; simp only [Comp.bind_val', Comp.emit_val]
          by_cases hsame : ck = qk
          · rw [if_pos hsame]
            exact ih (some (ck, qx :: c)) acc hrest_nd ha_nd ha_pair
              (fun g hg p hp => ha_disj g hg p (List.mem_cons_of_mem _ hp))
              ⟨List.nodup_cons.mpr ⟨hcur.2.2 (qk, qx) (List.mem_cons_self ..), hcur.1⟩,
               fun g hg e he => by
                 rcases List.mem_cons.mp he with rfl | hec
                 · exact ha_disj g hg (qk, e) (List.mem_cons_self ..)
                 · exact hcur.2.1 g hg e hec,
               fun p hp hm => by
                 rcases List.mem_cons.mp hm with heq | hmc
                 · exact hqx_rest p hp heq
                 · exact hcur.2.2 p (List.mem_cons_of_mem _ hp) hmc⟩
          · rw [if_neg hsame]
            exact ih (some (qk, [qx])) ((ck, c) :: acc) hrest_nd
              (fun g' hg' => by rcases List.mem_cons.mp hg' with rfl | hg'' ; exact hcur.1; exact ha_nd g' hg'')
              (List.pairwise_cons.mpr ⟨hcur.2.1, ha_pair⟩)
              (fun g' hg' p hp => by
                rcases List.mem_cons.mp hg' with rfl | hg''
                · exact hcur.2.2 p (List.mem_cons_of_mem _ hp)
                · exact ha_disj g' hg'' p (List.mem_cons_of_mem _ hp))
              ⟨List.nodup_singleton qx,
               fun g' hg' e he => by
                 rw [List.mem_singleton.mp he]
                 rcases List.mem_cons.mp hg' with rfl | hg''
                 · exact hcur.2.2 (qk, qx) (List.mem_cons_self ..)
                 · exact ha_disj g' hg'' (qk, qx) (List.mem_cons_self ..),
               fun p hp hm => hqx_rest p hp (List.mem_singleton.mp hm)⟩
    exact hgen sortedConn none [] hsorted_nd_snd (fun _ h => absurd h List.not_mem_nil)
      List.Pairwise.nil (fun _ h => absurd h List.not_mem_nil) trivial
  have hgs_rem0 : ∀ g ∈ gs, ∀ e ∈ g.2, e ∉ sc.1 := by
    intro g hg e he hrem
    have hp : (g.1, e) ∈ sortedConn := by
      have := (hsg.2.2.1 (g.1, e)).mp ⟨g, hg, rfl, he⟩
      simpa using this
    have hp_sc : (g.1, e) ∈ sc.2 := hcs_perm.subset hp
    exact hsc.2.2.1 e hrem (List.mem_map.mpr ⟨(g.1, e), hp_sc, rfl⟩)
  have hmaxLog : ∀ g ∈ gs, g.2.length = 0 ∨ Nat.log 2 g.2.length + 1 ≤ 2 * uParam G.t := by
    intro g hg
    by_cases h0 : g.2.length = 0
    · exact Or.inl h0
    · right
      have hgle : g.2.length ≤ U.length := by
        have hle1 : g.2.length ≤ (gs.map fun g => g.2.length).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hg)
        omega
      have hU_sq : U.length ≤ G.t * G.t := hSimple.length_le_sq
      have hpow : G.t + 2 ≤ 2 ^ uParam G.t := Nat.le_pow_clog (by norm_num) (G.t + 2)
      have hlt_pow : g.2.length < 2 ^ (2 * uParam G.t) := by
        have h1 : (G.t + 2) ^ 2 ≤ (2 ^ uParam G.t) ^ 2 := Nat.pow_le_pow_left hpow 2
        rw [← pow_mul, mul_comm (uParam G.t) 2] at h1
        nlinarith
      have hlog_lt : Nat.log 2 g.2.length < 2 * uParam G.t :=
        (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hlt_pow
      omega
  have hpg := processGroups_spec G out.table (2 * uParam G.t) gs (fun _ => 0) sc.1 []
    hsc.1 hgs_nd_all.1 hgs_rem0 hgs_nd_all.2 hmaxLog
  have hpg_len : (qualifyByGroupsReference G U out).val.2.2.length ≤ out.table.length := by
    have h1 : (qualifyByGroupsReference G U out).val.2.2.length ≤ [].length + gs.length := hpg.2.1
    simp only [List.length_nil, zero_add] at h1
    exact h1.trans hgs_len
  unfold qualifyByGroupsReference
  simp only [Comp.bind_val', Comp.bind_cost']
  refine ⟨hpg.2.2.2.2.1, fun e he => ?_, hpg_len, fun i => ?_, fun i he => ?_, ?_⟩
  · rcases hpg.2.2.2.2.2.2.2.1 e he with hrm | ⟨g, hg, heg, _⟩
    · rcases (hsc.2.2.2.1 e).mp hrm with hnil | ⟨i, _, rfl, _⟩
      · exact absurd hnil List.not_mem_nil
      · exact List.getElem_mem i.isLt
    · have hp : (g.1, e) ∈ sortedConn := by
        have := (hsg.2.2.1 (g.1, e)).mp ⟨g, hg, rfl, heg⟩; simpa using this
      rcases (hsc.2.2.2.2.1 (g.1, e)).mp (hcs_perm.subset hp) with hnil | ⟨i, _, hi_eq, _⟩
      · exact absurd hnil List.not_mem_nil
      · dsimp only at hi_eq; exact hi_eq ▸ List.getElem_mem i.isLt
  · set e := U[i.val]'i.isLt
    cases hansi : out.ans i with
    | none =>
      left
      exact hpg.2.2.2.2.2.1 e ((hsc.2.2.2.1 e).mpr (Or.inr ⟨i, List.mem_finRange i, rfl, hansi⟩))
    | some idx =>
      have hp_sc : (idx, e) ∈ sc.2 := (hsc.2.2.2.2.1 (idx, e)).mpr (Or.inr ⟨i, List.mem_finRange i, rfl, hansi⟩)
      have hp_gs := (hsg.2.2.1 (idx, e)).mpr (Or.inl (hcs_perm.symm.subset hp_sc))
      obtain ⟨g, hg, hgk, heg⟩ := hp_gs
      dsimp only at hgk heg
      rcases hpg.2.2.2.2.2.2.1 g hg e heg with hrem | ⟨hlt, hr, hle, hfeas⟩
      · exact Or.inl hrem
      · right
        refine ⟨idx, rfl, hlt, hr, hle, ?_⟩
        rw [← hgk]; exact hfeas
  · set e := U[i.val]'i.isLt
    rcases hpg.2.2.2.2.2.2.2.1 e he with hrm | ⟨g, hg, heg, hlt⟩
    · rcases (hsc.2.2.2.1 e).mp hrm with hnil | ⟨j, _, hj_eq, haj⟩
      · exact absurd hnil List.not_mem_nil
      · have hij : j = i := by
          have hnd := hSimple.nodup
          rw [List.nodup_iff_injective_getElem] at hnd
          exact hnd hj_eq
        exact Or.inl (hij ▸ haj)
    · have hp_sc : (g.1, e) ∈ sc.2 := hcs_perm.subset (by simpa using (hsg.2.2.1 (g.1, e)).mp ⟨g, hg, rfl, heg⟩)
      rcases (hsc.2.2.2.2.1 (g.1, e)).mp hp_sc with hnil | ⟨j, _, hj_eq, haj⟩
      · exact absurd hnil List.not_mem_nil
      · have hij : j = i := by
          have hnd := hSimple.nodup
          rw [List.nodup_iff_injective_getElem] at hnd
          exact hnd hj_eq
        subst hij
        right
        unfold EstimateOutput.boundOf
        rw [haj]
        exact hlt
  · -- Cost bound: `≤ 1030 * U.length + 70000 * G.t * (uParam G.t) ^ 3`
    have hc1 : scComp.cost = 2 * U.length := by simpa [List.length_finRange] using hsc.2.2.2.2.2.2
    have hc2 : csComp.cost ≤ 7 * (U.length + out.table.length) := by
      have h1 := countingSort_cost_le out.table.length Prod.fst sc.2
      have h2 : sc.2.length ≤ U.length := by simpa [List.length_finRange] using hsc.2.2.2.2.2.1
      dsimp only [csComp]
      omega
    have hc3 : sgComp.cost ≤ U.length := by rw [hsg.2.2.2]; exact hsorted_len
    have hc4 := hpg.2.2.2.2.2.2.2.2
    rw [hgs_sum] at hc4
    have hu1 : 1 ≤ uParam G.t := Nat.clog_pos (by norm_num) (by omega)
    have hpexp_le : 5*certPExp G + 5 ≤ 130 * uParam G.t := by have := certPExp_le G; omega
    have hterm_log : 2 * uParam G.t * (5*certPExp G + 5) + 1 ≤ 261 * (uParam G.t) ^ 2 := by
      have h1 : 2 * uParam G.t * (5*certPExp G + 5) ≤ 2 * uParam G.t * (130 * uParam G.t) :=
        Nat.mul_le_mul_left _ hpexp_le
      have h2 : 2 * uParam G.t * (130 * uParam G.t) = 260 * (uParam G.t) ^ 2 := by ring
      have h3 : 1 ≤ (uParam G.t) ^ 2 := by nlinarith
      omega
    have hgs_term : gs.length * (2 * uParam G.t * (5*certPExp G + 5) + 1) ≤
        292320 * (G.t * (uParam G.t) ^ 3) := by
      calc gs.length * (2 * uParam G.t * (5*certPExp G + 5) + 1)
          ≤ (1120 * G.t * uParam G.t) * (261 * (uParam G.t) ^ 2) :=
            Nat.mul_le_mul (hgs_len.trans htbl_len) hterm_log
        _ = 292320 * (G.t * (uParam G.t) ^ 3) := by ring
    have htbl_term : 7 * out.table.length ≤ 7840 * (G.t * (uParam G.t) ^ 3) := by
      have hu3 : uParam G.t ≤ (uParam G.t) ^ 3 := by
        calc uParam G.t = uParam G.t * 1 := (mul_one _).symm
          _ ≤ uParam G.t * (uParam G.t) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
          _ = (uParam G.t) ^ 3 := by ring
      calc 7 * out.table.length ≤ 7 * (1120 * G.t * uParam G.t) := Nat.mul_le_mul_left 7 htbl_len
        _ = 7840 * (G.t * uParam G.t) := by ring
        _ ≤ 7840 * (G.t * (uParam G.t) ^ 3) := Nat.mul_le_mul_left 7840 (Nat.mul_le_mul_left G.t hu3)
    have hmul_u3 : 301000 * G.t * (uParam G.t) ^ 3 = 301000 * (G.t * (uParam G.t) ^ 3) := by ring
    change scComp.cost + (csComp.cost + (sgComp.cost + (processGroups G out.table gs (fun _ => 0) sc.1 []).cost)) ≤ _
    omega


/-- Compute the stretch exponent once, and retain it throughout all group pruning. -/
private noncomputable def qualifyByGroups (G : PivotGraph) (U : List (Fin G.M))
    (out : EstimateOutput U.length) : Comp ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ) :=
  let parameters : Comp (StoredCertParameters G) :=
    if empty : G.t=0 then Comp.pure {
      u := 1
      u_eq := by rw [uParam,empty]; decide
      exponent := 14
      exponent_eq := by unfold certPExp g uParam; rw [empty]; decide }
    else buildStoredCertParameters G
  Comp.bind parameters fun cached =>
  Comp.bind (splitAnsAux U out.ans (List.finRange U.length) [] []) fun sc =>
  Comp.bind (countingSort out.table.length Prod.fst sc.2) fun sortedConn =>
  Comp.bind (splitGroupsAux sortedConn none []) fun gs =>
    processGroupsCached G out.table cached.exponent gs (fun _ => 0) sc.1 []

private theorem qualifyByGroups_val_cost (G : PivotGraph) (U : List (Fin G.M))
    (out : EstimateOutput U.length) :
    (qualifyByGroups G U out).val = (qualifyByGroupsReference G U out).val ∧
    (qualifyByGroups G U out).cost ≤ (qualifyByGroupsReference G U out).cost+
      400*G.t*(uParam G.t)^3 := by
  have cached_eq : ∀ cached : StoredCertParameters G,
      (Comp.bind (splitAnsAux U out.ans (List.finRange U.length) [] []) fun sc =>
       Comp.bind (countingSort out.table.length Prod.fst sc.2) fun sortedConn =>
       Comp.bind (splitGroupsAux sortedConn none []) fun gs =>
       processGroupsCached G out.table cached.exponent gs (fun _ => 0) sc.1 []) =
       qualifyByGroupsReference G U out := by
    intro cached
    rw [cached.exponent_eq]
    simp_rw [processGroupsCached_eq]
    rfl
  unfold qualifyByGroups
  simp_rw [cached_eq]
  simp only [Comp.bind_val',Comp.bind_cost']
  constructor
  · trivial
  · split_ifs with empty
    · simp only [Comp.pure_cost]; omega
    · have hc := buildStoredCertParameters_cost G
      have hp := certPExp_le G
      have hu : 1 ≤ uParam G.t := uParam_ge_one G.t
      have ht : 1 ≤ G.t := Nat.pos_of_ne_zero empty
      have hu3 : uParam G.t ≤ (uParam G.t)^3 := by
        have h := Nat.mul_le_mul_left (uParam G.t) (one_le_pow₀ hu : 1 ≤ (uParam G.t)^2)
        nlinarith only [h]
      have htu := Nat.mul_le_mul_right ((uParam G.t)^3) ht
      nlinarith only [hc,hp,hu,hu3,htu]

private theorem qualifyByGroups_spec (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (out : EstimateOutput U.length)
    (htbl_len : out.table.length ≤ 1120 * G.t * uParam G.t) :
    let res := (qualifyByGroups G U out).val
    res.2.1.Nodup ∧
    (∀ e ∈ res.2.1, e ∈ U) ∧
    res.2.2.length ≤ out.table.length ∧
    (∀ (i : Fin U.length),
      let e := U[i.val]'i.isLt
      e ∈ res.2.1 ∨
      ∃ (idx : Fin out.table.length), out.ans i = some idx ∧
        ∃ hlt : res.1 e < res.2.2.length,
          let lam := res.2.2[res.1 e]'hlt
          lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ out.table[idx.val]'idx.isLt ≤ certP G * lam) ∧
    (∀ (i : Fin U.length),
      let e := U[i.val]'i.isLt
      e ∈ res.2.1 →
      out.ans i = none ∨ certP G * G.a e < out.boundOf i) ∧
    (qualifyByGroups G U out).cost ≤
      1030 * U.length + 302000 * G.t * (uParam G.t) ^ 3 := by
  have old := qualifyByGroupsReference_spec G U hSimple out htbl_len
  have bridge := qualifyByGroups_val_cost G U out
  dsimp only at old ⊢
  rw [bridge.1]
  refine ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,old.2.2.2.2.1,?_⟩
  have hc := old.2.2.2.2.2
  have hb := bridge.2
  simp only [Nat.mul_assoc] at hc hb ⊢
  omega

theorem SimpleEdgeList.of_nodup_subset {G : PivotGraph} {U R : List (Fin G.M)}
    (hSimple : SimpleEdgeList G U) (hnd : R.Nodup) (hsub : ∀ e ∈ R, e ∈ U) :
    SimpleEdgeList G R := by
  have hUnd := hSimple.nodup
  unfold SimpleEdgeList at hSimple ⊢
  rw [List.nodup_map_iff_inj_on hnd]
  rw [List.nodup_map_iff_inj_on hUnd] at hSimple
  intro a ha b hb heq
  exact hSimple a (hsub a ha) b (hsub b hb) heq

/-- Helper: raw trial of one round of Algorithm 4 returning `Option ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ)`.
Accepts iff `2 * remaining.length ≤ U.length`. -/
private noncomputable def certRoundRaw (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    LVComp (Option ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ)) :=
  have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
  let Q : List (Fin G.t × Fin G.t) := U.map fun e => (G.u e, G.v e)
  have hQ : ∀ p ∈ Q, p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    exact G.loopless e
  LVComp.seq (sampleEdgesLV G U hSimple (16 * G.t) (by omega)) fun S =>
  LVComp.seq (estimateSample ht S Q hQ) fun out =>
    let out' : EstimateOutput U.length :=
      { table := out.table
        ans := fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩ }
    LVComp.ofComp (
      Comp.bind (qualifyByGroups G U out') fun res =>
      Comp.bind (Comp.emit .wordCmp (decide (2 * res.2.1.length ≤ U.length))) fun ok =>
        if ok then Comp.pure (some res) else Comp.pure none)

/-- Soundness of every accepted outcome of `certRoundRaw`: lifts `SubWalk`s in `S` to `PivotGraph.Walk G`. -/
private theorem certRoundRaw_sound (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    ∀ c ∈ (certRoundRaw G U hSimple hU).support,
      ∀ res, c.val = some res →
        SimpleEdgeList G res.2.1 ∧
        (∀ e ∈ res.2.1, e ∈ U) ∧
        2 * res.2.1.length ≤ U.length ∧
        res.2.2.length ≤ 1120 * G.t * uParam G.t ∧
        (∀ e ∈ U, e ∈ res.2.1 ∨
          ∃ hlt : res.1 e < res.2.2.length,
            let lam := res.2.2[res.1 e]'hlt
            lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧
            ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam) := by
  have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
  let Q : List (Fin G.t × Fin G.t) := U.map fun e => (G.u e, G.v e)
  have hQ : ∀ p ∈ Q, p.1 ≠ p.2 := by
    intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact G.loopless e
  intro c hc res hval
  unfold certRoundRaw at hc
  rw [mem_support_seq_iff] at hc
  obtain ⟨cS, hcS, c1, hc1, rfl⟩ := hc
  rw [mem_support_seq_iff] at hc1
  obtain ⟨cOut, hcOut, c2, hc2, rfl⟩ := hc1
  rw [mem_support_ofComp_iff] at hc2; subst hc2
  have hS := (sampleEdgesLV_spec G U hSimple (16 * G.t) (by omega)).1 cS hcS
  have hEst := (estimateSample_spec_linear ht cS.val (by omega) Q hQ).1 cOut hcOut
  let out' : EstimateOutput U.length :=
    { table := cOut.val.table
      ans := fun i => cOut.val.ans ⟨i.val, by simpa [Q] using i.isLt⟩ }
  have hqual := qualifyByGroups_spec G U hSimple out' hEst.1
  simp only [Comp.bind_val', Comp.emit_val] at hval
  change (if decide (2 * (qualifyByGroups G U out').val.2.1.length ≤ U.length) = true
      then Comp.pure (some (qualifyByGroups G U out').val) else Comp.pure none).val = some res at hval
  by_cases hok : 2 * (qualifyByGroups G U out').val.2.1.length ≤ U.length
  · simp only [decide_eq_true hok, ↓reduceIte, Comp.pure_val, Option.some.injEq] at hval
    subst hval
    refine ⟨hSimple.of_nodup_subset hqual.1 hqual.2.1, hqual.2.1, hok, hqual.2.2.1.trans hEst.1, ?_⟩
    intro e heU
    obtain ⟨idxU, hidxU, rfl⟩ := List.getElem_of_mem heU
    rcases hqual.2.2.2.1 ⟨idxU, hidxU⟩ with hrem | ⟨idx, hans_eq, hlt, hrange, hle, hfeas⟩
    · exact Or.inl hrem
    · right
      refine ⟨hlt, hrange, hle, ?_⟩
      have hiQ : idxU < Q.length := by simpa [Q] using hidxU
      have hEst_i := hEst.2 ⟨idxU, hiQ⟩
      have hQget : Q[idxU]'hiQ = (G.u (U[idxU]'hidxU), G.v (U[idxU]'hidxU)) := by simp [Q]
      have hans_cOut : cOut.val.ans ⟨idxU, hiQ⟩ = some idx := hans_eq
      have hreach : SubReachable cS.val.E (G.u (U[idxU]'hidxU)) (G.v (U[idxU]'hidxU)) := by
        by_contra hnr
        have hnone : cOut.val.ans ⟨idxU, hiQ⟩ = none := by
          rw [hEst_i.1, hQget]; exact hnr
        rw [hnone] at hans_cOut; cases hans_cOut
      have hdist_le : dSub cS.val.E cS.val.w (G.u (U[idxU]'hidxU)) (G.v (U[idxU]'hidxU)) ≤
          ((cOut.val.table[idx.val]'idx.isLt : ℝ) : WithTop ℝ) := by
        have h2 := (hEst_i.2 idx hans_cOut).2
        simpa [hQget] using h2
      have hw_nn : ∀ e' ∈ cS.val.E, 0 ≤ cS.val.w e' := fun e' he' => (cS.val.w_pos e' he').le
      obtain ⟨d, hd_eq, _, ⟨sw, hsw_len⟩, _⟩ := dSub_eq_coe_of_reachable hw_nn hreach
      rw [hd_eq, WithTop.coe_le_coe] at hdist_le
      obtain ⟨pw, hpw_len⟩ := subWalk_to_pivotWalk hSimple hS.1 sw
      refine ⟨pw, ?_⟩
      rw [hpw_len, ← hS.2.2, hsw_len]
      exact hdist_le.trans hfeas
  · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte, Comp.pure_val] at hval
    cases hval

/-- Key probability lower bound: `successProb (certRoundRaw G U hSimple hU) ≥ 1 / 2`!
Follows from Lemma 6.3 (`lem:bad`) and Markov's inequality on Lemma 6.7 (`lem:estimate`). -/
private theorem certRoundRaw_successProb_ge_half (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    (1 : ENNReal) / 2 ≤ LVComp.successProb (certRoundRaw G U hSimple hU) := by
  have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
  let U_E : Finset (Sym2 (Fin G.t)) := (U.map fun e => s(G.u e, G.v e)).toFinset
  have hU_card : U_E.card = U.length := by
    rw [List.toFinset_card_of_nodup hSimple, List.length_map]
  have hU_loopless : ∀ e ∈ U_E, ¬ e.IsDiag := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    simpa [Sym2.mk_isDiag_iff] using G.loopless e
  let wU := simpleEdgeWeight G U
  have hwU_nn : ∀ e ∈ U_E, 0 ≤ wU e := fun e _ => (simpleEdgeWeight_pos G U e).le
  let Q : List (Fin G.t × Fin G.t) := U.map fun e => (G.u e, G.v e)
  have hQ : ∀ p ∈ Q, p.1 ≠ p.2 := by
    intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact G.loopless e
  -- Helper: expected value of a function on `valPMF (seq ...)`
  have hbind_sum : ∀ {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ENNReal),
      (∑' b : β, (p.bind q) b * f b) = ∑' a : α, p a * ∑' b : β, q a b * f b := by
    intro α β p q f
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    congr 1; funext a
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  -- Conditional on any valid sample `S` (`S.E ⊆ U_E`, `S.E.card = 16 * G.t`, `S.w = wU`),
  -- bound `Pr[certRoundRaw fails | S]` via Markov on `rem.length ≤ badCount + overCount`!
  let failInd : Option ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ) → ENNReal :=
    fun o => if o.isNone then 1 else 0
  have hfail_eq : LVComp.failProb (certRoundRaw G U hSimple hU) =
      ∑' c, certRoundRaw G U hSimple hU c * failInd c.val := by
    unfold LVComp.failProb failInd
    refine tsum_congr fun c => by cases c.val <;> simp
  -- For any valid sample `S` and output `out` in support of `estimateSample`, count bad + overestimated edges
  have hcond_rem : ∀ (S : SampleGraph G.t),
      S.E ⊆ U_E → S.E.card = 16 * G.t → S.w = wU →
      (∑' cOut, estimateSample ht S Q hQ cOut *
        (if 2 * (qualifyByGroups G U ⟨cOut.val.table, fun i => cOut.val.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩).val.2.1.length ≤ U.length
         then (0 : ENNReal) else (U.length : ENNReal))) ≤
      2 * ((badEdges U_E wU S.E).card : ENNReal) + (U.length : ENNReal) / 4 := by
    intro S hSE hScard hSw
    have hEst := estimateSample_spec_linear ht S (by omega) Q hQ
    -- For each `i : Fin U.length`, indicator of `i` being good and overestimated
    let overI : Fin U.length → EstimateOutput Q.length → ENNReal := fun i out =>
      if s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU S.E ∧
         certP G * G.a (U[i.val]'i.isLt) < out.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩
      then 1 else 0
    -- Pointwise bound on support: `if 2 * rem.length > U.length then U.length ≤ 2 * rem.length ≤ 2 * (bad + over)`
    have hpt : ∀ cOut ∈ (estimateSample ht S Q hQ).support,
        (if 2 * (qualifyByGroups G U ⟨cOut.val.table, fun i => cOut.val.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩).val.2.1.length ≤ U.length
         then (0 : ENNReal) else (U.length : ENNReal)) ≤
        2 * (((badEdges U_E wU S.E).card : ENNReal) + ∑ i : Fin U.length, overI i cOut.val) := by
      intro cOut hcOut
      let out' : EstimateOutput U.length :=
        ⟨cOut.val.table, fun i => cOut.val.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩
      set rem := (qualifyByGroups G U out').val.2.1
      by_cases hok : 2 * rem.length ≤ U.length
      · rw [if_pos hok]; exact zero_le
      · rw [if_neg hok]
        have hEst_c := hEst.1 cOut hcOut
        have hqual := qualifyByGroups_spec G U hSimple out' hEst_c.1
        have hrem_card : rem.length ≤ (badEdges U_E wU S.E).card +
            (Finset.univ.filter fun i : Fin U.length =>
              s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU S.E ∧
              certP G * G.a (U[i.val]'i.isLt) < cOut.val.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩).card := by
          -- Map each `e ∈ rem` to its unique index `i : Fin U.length`, which is either in `badEdges` or `over`!
          let idxRem : Finset (Fin U.length) := Finset.univ.filter fun i => U[i.val]'i.isLt ∈ rem
          have hlen_eq : rem.length = idxRem.card := by
            rw [← List.toFinset_card_of_nodup hqual.1]
            symm
            refine Finset.card_bij (fun i _ => U[i.val]'i.isLt) ?_ ?_ ?_
            · intro i hi; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
            · intro i1 _ i2 _ heq
              have hnd := hSimple.nodup
              rw [List.nodup_iff_injective_getElem] at hnd
              exact hnd heq
            · intro e he
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hqual.2.1 e (List.mem_toFinset.mp he))
              exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp he⟩, rfl⟩
          let badIdx : Finset (Fin U.length) :=
            Finset.univ.filter fun i => s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∈ badEdges U_E wU S.E
          let overIdx : Finset (Fin U.length) :=
            Finset.univ.filter fun i =>
              s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU S.E ∧
              certP G * G.a (U[i.val]'i.isLt) < cOut.val.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩
          have hsub_u : idxRem ⊆ badIdx ∪ overIdx := by
            intro i hi
            have he_rem : U[i.val]'i.isLt ∈ rem := (Finset.mem_filter.mp hi).2
            by_cases hbad : s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∈ badEdges U_E wU S.E
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
            · apply Finset.mem_union_right
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad, ?_⟩
              rcases hqual.2.2.2.2.1 i he_rem with hnone | hlt
              · -- Contradiction: not bad implies reachable in `S.E`, so `ans i ≠ none`!
                exfalso
                have heUE : s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∈ U_E :=
                  List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem i.isLt))
                have hnotBad : ¬ IsBadEdge wU S.E s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) := by
                  intro hb; exact hbad (Finset.mem_filter.mpr ⟨heUE, hb⟩)
                rw [isBadEdge_mk (fun e' he' => hwU_nn e' (hSE he'))] at hnotBad
                push Not at hnotBad
                have hreach : SubReachable S.E (G.u (U[i.val]'i.isLt)) (G.v (U[i.val]'i.isLt)) := by
                  by_contra hnr
                  rw [(dSub_eq_top_iff S.E wU _ _).mpr hnr] at hnotBad
                  exact WithTop.coe_ne_top (top_le_iff.mp hnotBad)
                have hEst_i := hEst_c.2 ⟨i.val, by simpa [Q] using i.isLt⟩
                have hQget : Q[i.val]'(by simpa [Q] using i.isLt) = (G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) := by
                  simp [Q]
                have hnr' : ¬ SubReachable S.E (G.u (U[i.val]'i.isLt)) (G.v (U[i.val]'i.isLt)) := by
                  have h1 := hEst_i.1.mp hnone
                  simpa [hQget] using h1
                exact hnr' hreach
              · have hbd_eq : out'.boundOf i = cOut.val.boundOf ⟨i.val, by simp [Q]⟩ := by
                  unfold EstimateOutput.boundOf
                  dsimp only [out']
                  cases cOut.val.ans ⟨i.val, by simp [Q]⟩ <;> rfl
                rw [← hbd_eq]; exact hlt
          have hbad_le : badIdx.card ≤ (badEdges U_E wU S.E).card := by
            have hinj : Set.InjOn (fun i : Fin U.length => s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt))) badIdx := by
              intro i1 _ i2 _ heq
              have hnd : (U.map fun e => s(G.u e, G.v e)).Nodup := hSimple
              rw [List.nodup_iff_injective_getElem] at hnd
              have h1 := hnd (a₁ := ⟨i1.val, by simpa using i1.isLt⟩) (a₂ := ⟨i2.val, by simpa using i2.isLt⟩)
                (by simpa using heq)
              exact Fin.ext (by simpa using congrArg Fin.val h1)
            calc badIdx.card = (badIdx.image fun i : Fin U.length => s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt))).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (badEdges U_E wU S.E).card := Finset.card_le_card fun x hx => by
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
                  exact (Finset.mem_filter.mp hi).2
          calc rem.length = idxRem.card := hlen_eq
            _ ≤ (badIdx ∪ overIdx).card := Finset.card_le_card hsub_u
            _ ≤ badIdx.card + overIdx.card := Finset.card_union_le _ _
            _ ≤ (badEdges U_E wU S.E).card + overIdx.card := Nat.add_le_add_right hbad_le _
        have hsum_over : (∑ i : Fin U.length, overI i cOut.val) =
            ((Finset.univ.filter fun i : Fin U.length =>
              s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU S.E ∧
              certP G * G.a (U[i.val]'i.isLt) < cOut.val.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩).card : ENNReal) := by
          dsimp only [overI]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_over]
        have hnat : U.length ≤ 2 * ((badEdges U_E wU S.E).card +
            (Finset.univ.filter fun i : Fin U.length =>
              s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU S.E ∧
              certP G * G.a (U[i.val]'i.isLt) < cOut.val.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩).card) := by omega
        exact_mod_cast hnat
    -- Markov bound on each `overI i`: `E[overI i | S] ≤ 1 / 8`!
    have hover_le : ∀ i : Fin U.length,
        (∑' cOut, estimateSample ht S Q hQ cOut * overI i cOut.val) ≤ (1 : ENNReal) / 8 := by
      intro i
      set e := U[i.val]'i.isLt
      by_cases hbad : s(G.u e, G.v e) ∈ badEdges U_E wU S.E
      · have hz : ∀ cOut : Comp (EstimateOutput Q.length), overI i cOut.val = 0 :=
          fun _ => by dsimp only [overI]; simp [e, hbad]
        simp [hz]
      · have heUE : s(G.u e, G.v e) ∈ U_E :=
          List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem i.isLt))
        have hnotBad : ¬ IsBadEdge wU S.E s(G.u e, G.v e) :=
          fun hb => hbad (Finset.mem_filter.mpr ⟨heUE, hb⟩)
        rw [isBadEdge_mk (fun e' he' => hwU_nn e' (hSE he'))] at hnotBad
        push Not at hnotBad
        have hwe : wU s(G.u e, G.v e) = G.a e := simpleEdgeWeight_eq hSimple (List.getElem_mem i.isLt)
        rw [hwe] at hnotBad
        have hreach : SubReachable S.E (G.u e) (G.v e) := by
          by_contra hnr
          rw [(dSub_eq_top_iff S.E wU _ _).mpr hnr] at hnotBad
          exact WithTop.coe_ne_top (top_le_iff.mp hnotBad)
        obtain ⟨dS, hdS_eq, _, _, _⟩ := dSub_eq_coe_of_reachable (fun e' he' => hwU_nn e' (hSE he')) hreach
        rw [hdS_eq, ← WithTop.coe_mul, WithTop.coe_le_coe] at hnotBad
        have hiQ : i.val < Q.length := by simpa [Q] using i.isLt
        have hQget : Q[i.val]'hiQ = (G.u e, G.v e) := by simp [Q, e]
        have hdS_S : dSub S.E S.w (Q[i.val]'hiQ).1 (Q[i.val]'hiQ).2 = (dS : WithTop ℝ) := by
          rw [hQget, hSw]; exact hdS_eq
        have hEbound := hEst.2.1 ⟨i.val, hiQ⟩ dS hdS_S
        have hPa_pos : 0 < certP G * G.a e := mul_pos (certP_pos G) (G.a_pos e)
        have hmarkov : ENNReal.ofReal (certP G * G.a e) *
            (∑' cOut, estimateSample ht S Q hQ cOut * overI i cOut.val) ≤
            ENNReal.ofReal (certP G * G.a e) * ((1 : ENNReal) / 8) := by
          have h1 : ENNReal.ofReal (certP G * G.a e) *
              (∑' cOut, estimateSample ht S Q hQ cOut * overI i cOut.val) ≤
              ∑' cOut, estimateSample ht S Q hQ cOut * ENNReal.ofReal (cOut.val.boundOf ⟨i.val, hiQ⟩) := by
            rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun cOut => ?_
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            dsimp only [overI]
            by_cases hlt : certP G * G.a e < cOut.val.boundOf ⟨i.val, hiQ⟩
            · rw [if_pos ⟨hbad, hlt⟩, mul_one]
              exact ENNReal.ofReal_le_ofReal hlt.le
            · rw [if_neg (fun h => hlt h.2), mul_zero]; exact zero_le
          have h2 : 256 * (uParam G.t : ℝ) ^ 2 * dS ≤ certP G * G.a e / 8 := by
            have hP := certP_ge_bound G
            have ha := G.a_pos e
            have hu_nn : (0 : ℝ) ≤ 256 * (uParam G.t : ℝ) ^ 2 :=
              mul_nonneg (by norm_num) (sq_nonneg _)
            have hstep1 : 256 * (uParam G.t : ℝ) ^ 2 * dS ≤
                256 * (uParam G.t : ℝ) ^ 2 * ((g G.t : ℝ) * G.a e) :=
              mul_le_mul_of_nonneg_left hnotBad hu_nn
            have hstep2 : 256 * (uParam G.t : ℝ) ^ 2 * ((g G.t : ℝ) * G.a e) ≤ certP G * G.a e / 8 := by
              have hmul := mul_le_mul_of_nonneg_right hP ha.le
              linarith
            exact hstep1.trans hstep2
          have h3 : ENNReal.ofReal (certP G * G.a e / 8) =
              ENNReal.ofReal (certP G * G.a e) * ((1 : ENNReal) / 8) := by
            rw [div_eq_mul_inv, ENNReal.ofReal_mul hPa_pos.le, one_div,
              ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 8)]
            norm_num
          exact h1.trans (hEbound.trans ((ENNReal.ofReal_le_ofReal h2).trans h3.le))
        have hne0 : ENNReal.ofReal (certP G * G.a e) ≠ 0 :=
          ne_of_gt (ENNReal.ofReal_pos.mpr hPa_pos)
        have hnetop : ENNReal.ofReal (certP G * G.a e) ≠ ⊤ := ENNReal.ofReal_ne_top
        calc ∑' cOut, estimateSample ht S Q hQ cOut * overI i cOut.val
            = (ENNReal.ofReal (certP G * G.a e))⁻¹ *
                (ENNReal.ofReal (certP G * G.a e) * ∑' cOut, estimateSample ht S Q hQ cOut * overI i cOut.val) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
          _ ≤ (ENNReal.ofReal (certP G * G.a e))⁻¹ *
                (ENNReal.ofReal (certP G * G.a e) * ((1 : ENNReal) / 8)) :=
              mul_le_mul_of_nonneg_left hmarkov zero_le
          _ = (1 : ENNReal) / 8 := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    calc _ ≤ ∑' cOut, estimateSample ht S Q hQ cOut *
              (2 * (((badEdges U_E wU S.E).card : ENNReal) + ∑ i : Fin U.length, overI i cOut.val)) := by
            refine ENNReal.tsum_le_tsum fun cOut => ?_
            by_cases h0 : estimateSample ht S Q hQ cOut = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hpt cOut ((PMF.mem_support_iff _ _).mpr h0)) zero_le
      _ = 2 * ((badEdges U_E wU S.E).card : ENNReal) +
            2 * ∑ i : Fin U.length, ∑' cOut, estimateSample ht S Q hQ cOut * overI i cOut.val := by
            have hexp : ∀ cOut, estimateSample ht S Q hQ cOut *
                (2 * (((badEdges U_E wU S.E).card : ENNReal) + ∑ i : Fin U.length, overI i cOut.val)) =
                estimateSample ht S Q hQ cOut * (2 * ((badEdges U_E wU S.E).card : ENNReal)) +
                2 * ∑ i : Fin U.length, estimateSample ht S Q hQ cOut * overI i cOut.val := by
              intro cOut
              rw [mul_add, mul_add, mul_left_comm (estimateSample ht S Q hQ cOut) 2 (∑ i, _),
                Finset.mul_sum]
            simp_rw [hexp]
            have hswap : (∑' cOut, ∑ i : Fin U.length, estimateSample ht S Q hQ cOut * overI i cOut.val) =
                ∑ i : Fin U.length, ∑' cOut, estimateSample ht S Q hQ cOut * overI i cOut.val := by
              calc (∑' cOut, ∑ i : Fin U.length, estimateSample ht S Q hQ cOut * overI i cOut.val)
                  = ∑' cOut, ∑' i : Fin U.length, estimateSample ht S Q hQ cOut * overI i cOut.val :=
                    tsum_congr fun _ => (tsum_fintype _).symm
                _ = ∑' i : Fin U.length, ∑' cOut, estimateSample ht S Q hQ cOut * overI i cOut.val :=
                    ENNReal.tsum_comm
                _ = ∑ i : Fin U.length, ∑' cOut, estimateSample ht S Q hQ cOut * overI i cOut.val :=
                    tsum_fintype _
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
              ENNReal.tsum_mul_left, hswap]
      _ ≤ 2 * ((badEdges U_E wU S.E).card : ENNReal) + 2 * ∑ _i : Fin U.length, ((1 : ENNReal) / 8) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hover_le i) zero_le)
      _ = 2 * ((badEdges U_E wU S.E).card : ENNReal) + (U.length : ENNReal) / 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have h28 : (2 : ENNReal) * ((U.length : ENNReal) * ((1 : ENNReal) / 8)) =
                (U.length : ENNReal) / 4 := by
              rw [← mul_assoc, mul_comm (2 : ENNReal) (U.length : ENNReal), mul_assoc,
                div_eq_mul_inv, div_eq_mul_inv, one_mul]
              congr 1
              rw [show (8 : ENNReal) = 2 * 4 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
            rw [h28]
  -- Now average over the uniform sample `S` using Lemma 6.3 (`expected_badEdges_le_ennreal`)!
  have hfail_mul_U : (U.length : ENNReal) * LVComp.failProb (certRoundRaw G U hSimple hU) ≤
      (U.length : ENNReal) / 2 := by
    rw [hfail_eq, ← ENNReal.tsum_mul_left]
    have hmul_eq : (∑' c, (U.length : ENNReal) * (certRoundRaw G U hSimple hU c * failInd c.val)) =
        ∑' c, certRoundRaw G U hSimple hU c * ((U.length : ENNReal) * failInd c.val) :=
      tsum_congr fun c => by ring
    rw [hmul_eq, tsum_valPMF_mul (certRoundRaw G U hSimple hU) (fun o => (U.length : ENNReal) * failInd o)]
    unfold certRoundRaw
    rw [valPMF_seq, hbind_sum]
    have hstep_S : ∀ S ∈ (valPMF (sampleEdgesLV G U hSimple (16 * G.t) (by omega))).support,
        (∑' b, valPMF (LVComp.seq (estimateSample ht S Q hQ) fun out =>
          LVComp.ofComp (Comp.bind (qualifyByGroups G U ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩)
            fun res => Comp.bind (Comp.emit .wordCmp (decide (2 * res.2.1.length ≤ U.length)))
              fun ok => if ok then Comp.pure (some res) else Comp.pure none)) b *
          ((U.length : ENNReal) * failInd b)) ≤
        2 * ((badEdges U_E wU S.E).card : ENNReal) + (U.length : ENNReal) / 4 := by
      intro S hS_sup
      unfold valPMF at hS_sup
      rw [LVComp.mem_support_pmfMap_iff] at hS_sup
      obtain ⟨cS, hcS, rfl⟩ := hS_sup
      have hS_sp := (sampleEdgesLV_spec G U hSimple (16 * G.t) (by omega)).1 cS hcS
      rw [valPMF_seq, hbind_sum]
      have hinner : ∀ out : EstimateOutput Q.length,
          (∑' b, valPMF (LVComp.ofComp (Comp.bind (qualifyByGroups G U ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩)
            fun res => Comp.bind (Comp.emit .wordCmp (decide (2 * res.2.1.length ≤ U.length)))
              fun ok => if ok then Comp.pure (some res) else Comp.pure none)) b *
            ((U.length : ENNReal) * failInd b)) =
          if 2 * (qualifyByGroups G U ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩).val.2.1.length ≤ U.length
          then 0 else (U.length : ENNReal) := by
        intro out
        rw [valPMF_ofComp, tsum_eq_single _ (by intro b hb; rw [PMF.pure_apply, if_neg hb, zero_mul])]
        rw [PMF.pure_apply_self, one_mul]
        simp only [Comp.bind_val', Comp.emit_val]
        by_cases hok : 2 * (qualifyByGroups G U ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩).val.2.1.length ≤ U.length
        · simp [hok, failInd]
        · simp [hok, failInd]
      simp_rw [hinner]
      rw [← tsum_valPMF_mul (estimateSample ht cS.val Q hQ)]
      exact hcond_rem cS.val hS_sp.1 hS_sp.2.1 hS_sp.2.2
    have hbad_exp :
        (∑' S, valPMF (sampleEdgesLV G U hSimple (16 * G.t) (by omega)) S *
          ((badEdges U_E wU S.E).card : ENNReal)) ≤ (U.length : ENNReal) / 8 := by
      have hpush := (sampleEdgesLV_spec G U hSimple (16 * G.t) (by omega)).2.1
      have hre : (∑' S, valPMF (sampleEdgesLV G U hSimple (16 * G.t) (by omega)) S *
            ((badEdges U_E wU S.E).card : ENNReal)) =
          ∑' E : Finset (Sym2 (Fin G.t)),
            LVComp.pmfMap (fun S : SampleGraph G.t => S.E)
              (valPMF (sampleEdgesLV G U hSimple (16 * G.t) (by omega))) E *
            ((badEdges U_E wU E).card : ENNReal) := by
        dsimp only [LVComp.pmfMap]
        rw [hbind_sum]
        refine tsum_congr fun S => ?_
        rw [tsum_eq_single S.E (by intro E hE; rw [PMF.pure_apply, if_neg hE, zero_mul]),
          PMF.pure_apply_self, one_mul]
      rw [hre, hpush]
      have hlem := expected_badEdges_le_ennreal U_E hU_loopless wU hwU_nn (by rw [hU_card]; exact hU)
      simpa [hU_card] using hlem
    calc _ ≤ ∑' S, valPMF (sampleEdgesLV G U hSimple (16 * G.t) (by omega)) S *
              (2 * ((badEdges U_E wU S.E).card : ENNReal) + (U.length : ENNReal) / 4) := by
            refine ENNReal.tsum_le_tsum fun S => ?_
            by_cases h0 : valPMF (sampleEdgesLV G U hSimple (16 * G.t) (by omega)) S = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hstep_S S ((PMF.mem_support_iff _ _).mpr h0)) zero_le
      _ = 2 * (∑' S, valPMF (sampleEdgesLV G U hSimple (16 * G.t) (by omega)) S *
              ((badEdges U_E wU S.E).card : ENNReal)) + (U.length : ENNReal) / 4 := by
            simp_rw [mul_add, mul_left_comm _ (2 : ENNReal)]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ 2 * ((U.length : ENNReal) / 8) + (U.length : ENNReal) / 4 :=
            add_le_add (mul_le_mul_of_nonneg_left hbad_exp zero_le) le_rfl
      _ = (U.length : ENNReal) / 2 := by
            have h28 : (2 : ENNReal) * ((U.length : ENNReal) / 8) = (U.length : ENNReal) / 4 := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
              congr 1
              rw [show (8 : ENNReal) = 2 * 4 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
            rw [h28, div_eq_mul_inv, div_eq_mul_inv, ← mul_add]
            congr 1
            rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hU_ne0 : (U.length : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU_netop : (U.length : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hfail_le : LVComp.failProb (certRoundRaw G U hSimple hU) ≤ (1 : ENNReal) / 2 := by
    have h1 : (U.length : ENNReal) * LVComp.failProb (certRoundRaw G U hSimple hU) ≤
        (U.length : ENNReal) * ((1 : ENNReal) / 2) := by
      simpa [div_eq_mul_inv] using hfail_mul_U
    calc LVComp.failProb (certRoundRaw G U hSimple hU)
        = (U.length : ENNReal)⁻¹ * ((U.length : ENNReal) * LVComp.failProb (certRoundRaw G U hSimple hU)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hU_ne0 hU_netop, one_mul]
      _ ≤ (U.length : ENNReal)⁻¹ * ((U.length : ENNReal) * ((1 : ENNReal) / 2)) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ = (1 : ENNReal) / 2 := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hU_ne0 hU_netop, one_mul]
  have hsum := LVComp.successProb_add_failProb (certRoundRaw G U hSimple hU)
  have hhalf_add : (1 : ENNReal) / 2 + (1 : ENNReal) / 2 = 1 := by
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  by_contra hlt
  push Not at hlt
  have hfail_ne_top : LVComp.failProb (certRoundRaw G U hSimple hU) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) hfail_le
  have hlt1 : LVComp.successProb (certRoundRaw G U hSimple hU) +
      LVComp.failProb (certRoundRaw G U hSimple hU) < (1 : ENNReal) / 2 + (1 : ENNReal) / 2 :=
    ENNReal.add_lt_add_of_lt_of_le hfail_ne_top hlt hfail_le
  rw [hsum, hhalf_add] at hlt1
  exact lt_irrefl 1 hlt1

/-- Expected operation count of a single trial `certRoundRaw`: `O(|U| + t * log^3(t + 2))`. -/
private theorem queryOverhead_enn_ge (x : ENNReal) : x ≤ (treeQueryOverhead : ENNReal) * x := by
  have hk : (1 : ENNReal) ≤ (treeQueryOverhead : ENNReal) := by exact_mod_cast treeQueryOverhead_pos
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hk zero_le

private theorem certRoundRaw_expectedCost_le (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    LVComp.expectedCost (certRoundRaw G U hSimple hU) ≤
      (7000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
  have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
  let Q : List (Fin G.t × Fin G.t) := U.map fun e => (G.u e, G.v e)
  have hQ : ∀ p ∈ Q, p.1 ≠ p.2 := by
    intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact G.loopless e
  have hQlen : Q.length = U.length := List.length_map _
  have hS_sp := sampleEdgesLV_spec G U hSimple (16 * G.t) (by omega)
  unfold certRoundRaw
  refine LVComp.seq_expectedCost_le _ _
    (fun S => S.E ⊆ (U.map fun e => s(G.u e, G.v e)).toFinset ∧ S.E.card = 16 * G.t ∧ S.w = simpleEdgeWeight G U)
    (19 * (U.length : ENNReal))
    ((6900000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3))
    hS_sp.1 hS_sp.2.2 (fun S hS => ?_) |>.trans ?_
  · have hEst := estimateSample_spec_linear ht S (by omega) Q hQ
    refine LVComp.seq_expectedCost_le _ _
      (fun out => out.table.length ≤ 1120 * G.t * uParam G.t)
      ((6000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3))
      (1035 * (U.length : ENNReal) + 302000 * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3))
      (fun c hc => (hEst.1 c hc).1) (by simpa [hQlen] using estimateSample_cost_linear_sharp ht S (by omega) Q hQ) (fun out hout => ?_) |>.trans ?_
    · rw [LVComp.ofComp_expectedCost]
      simp only [Comp.bind_cost', Comp.emit_cost]
      let out' : EstimateOutput U.length := ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩
      have hqual_c := (qualifyByGroups_spec G U hSimple out' hout).2.2.2.2.2
      have hif_c : (if (Comp.emit Op.wordCmp (decide (2 * (qualifyByGroups G U out').val.2.1.length ≤ U.length))).val = true
          then Comp.pure (some (qualifyByGroups G U out').val) else Comp.pure none).cost = 0 := by
        split_ifs <;> rfl
      have hnat : (qualifyByGroups G U out').cost + (1 + 0) ≤
          1035 * U.length + 302000 * (G.t * (uParam G.t) ^ 3) := by
        have hU1 : 1 ≤ U.length := by omega
        have h75 : 302000 * G.t * (uParam G.t) ^ 3 = 302000 * (G.t * (uParam G.t) ^ 3) := by ring
        omega
      change (((qualifyByGroups G U out').cost + (1 + (if (Comp.emit Op.wordCmp
          (decide (2 * (qualifyByGroups G U out').val.2.1.length ≤ U.length))).val = true
          then Comp.pure (some (qualifyByGroups G U out').val) else Comp.pure none).cost) : ℕ) : ENNReal) ≤ _
      rw [hif_c]
      exact_mod_cast hnat
    · set A := (U.length : ENNReal)
      set B := (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3
      calc (6000000 * (treeQueryOverhead : ENNReal)) * (A + B) + (1035 * A + 302000 * B)
          ≤ (6000000 * (treeQueryOverhead : ENNReal)) * (A + B) + (treeQueryOverhead : ENNReal) * (1035 * A + 302000 * B) :=
            add_le_add le_rfl (queryOverhead_enn_ge _)
        _ = (6001035 * (treeQueryOverhead : ENNReal)) * A + (6302000 * (treeQueryOverhead : ENNReal)) * B := by ring
        _ ≤ (6900000 * (treeQueryOverhead : ENNReal)) * A + (6900000 * (treeQueryOverhead : ENNReal)) * B :=
            add_le_add (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
              (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
        _ = (6900000 * (treeQueryOverhead : ENNReal)) * (A + B) := by ring
  · set A := (U.length : ENNReal)
    set B := (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3
    calc 19 * A + (6900000 * (treeQueryOverhead : ENNReal)) * (A + B)
        ≤ (treeQueryOverhead : ENNReal) * (19 * A) + (6900000 * (treeQueryOverhead : ENNReal)) * (A + B) :=
          add_le_add (queryOverhead_enn_ge _) le_rfl
      _ = (6900019 * (treeQueryOverhead : ENNReal)) * A + (6900000 * (treeQueryOverhead : ENNReal)) * B := by ring
      _ ≤ (7000000 * (treeQueryOverhead : ENNReal)) * A + (7000000 * (treeQueryOverhead : ENNReal)) * B :=
          add_le_add (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
            (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
      _ = (7000000 * (treeQueryOverhead : ENNReal)) * (A + B) := by ring

/-- One accepted certificate round via `LVComp.repeatUntil`, guaranteed to halve `U` and succeed
in `≤ (14000000 * (treeQueryOverhead : ENNReal)) * (|U| + t * log^3(t + 2))` expected operations. -/
private noncomputable def certRound (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    LVComp ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ) :=
  LVComp.repeatUntil (certRoundRaw G U hSimple hU) (by
    have h := certRoundRaw_successProb_ge_half G U hSimple hU
    exact lt_of_lt_of_le (by norm_num) h)

private theorem certRound_spec (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    LVComp.AlwaysCorrect (certRound G U hSimple hU) (fun res =>
      SimpleEdgeList G res.2.1 ∧
      (∀ e ∈ res.2.1, e ∈ U) ∧
      2 * res.2.1.length ≤ U.length ∧
      res.2.2.length ≤ 1120 * G.t * uParam G.t ∧
      (∀ e ∈ U, e ∈ res.2.1 ∨
        ∃ hlt : res.1 e < res.2.2.length,
          let lam := res.2.2[res.1 e]'hlt
          lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧
          ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam)) ∧
    LVComp.expectedCost (certRound G U hSimple hU) ≤
      (14000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
  refine ⟨LVComp.repeatUntil_alwaysCorrect _ _ _ (certRoundRaw_sound G U hSimple hU), ?_⟩
  have hwald := LVComp.repeatUntil_expectedCost_le (certRoundRaw G U hSimple hU)
    (lt_of_lt_of_le (by norm_num) (certRoundRaw_successProb_ge_half G U hSimple hU))
  have hprob := certRoundRaw_successProb_ge_half G U hSimple hU
  have hcost := certRoundRaw_expectedCost_le G U hSimple hU
  calc LVComp.expectedCost (certRound G U hSimple hU)
      ≤ LVComp.expectedCost (certRoundRaw G U hSimple hU) /
          LVComp.successProb (certRoundRaw G U hSimple hU) := hwald
    _ ≤ ((7000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3)) /
          ((1 : ENNReal) / 2) := ENNReal.div_le_div hcost hprob
    _ = (14000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
        rw [div_eq_mul_inv, one_div, inv_inv]; ring

/-! ## Section 6: Outer Loop (`certLoop`) and Final Dictionary Assembly (`nameRoutes`) -/

/-- Base-case assignment when `U.length ≤ 32 * G.t`: assign every edge `e ∈ U` its own weight `G.a e`. -/
private noncomputable def assignBaseAux (G : PivotGraph) :
    List (Fin G.M) → (Fin G.M → ℕ) → List ℝ → Comp ((Fin G.M → ℕ) × List ℝ)
  | [], assign, recW => Comp.pure (assign, recW)
  | e :: rest, assign, recW =>
    let pos := recW.length
    Comp.bind (Comp.emitN .arrayWrite 2 (Function.update assign e pos, recW ++ [G.a e])) fun st =>
      assignBaseAux G rest st.1 st.2

private theorem assignBaseAux_spec (G : PivotGraph) :
    ∀ (es : List (Fin G.M)) (assign : Fin G.M → ℕ) (recW : List ℝ),
      es.Nodup →
      let res := (assignBaseAux G es assign recW).val
      res.2.length = recW.length + es.length ∧
      (∀ i (hi : i < recW.length) (hi' : i < res.2.length), res.2[i]'hi' = recW[i]'hi) ∧
      (∀ e, e ∉ es → res.1 e = assign e) ∧
      (∀ e ∈ es, ∃ hlt : res.1 e < res.2.length, res.2[res.1 e]'hlt = G.a e) ∧
      (assignBaseAux G es assign recW).cost = 2 * es.length := by
  intro es
  induction es with
  | nil =>
    intro assign recW _
    simp [assignBaseAux]
  | cons x rest ih =>
    intro assign recW hnd
    obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    unfold assignBaseAux
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, List.length_cons]
    have hih := ih (Function.update assign x recW.length) (recW ++ [G.a x]) hrest_nd
    have hlen1 : (recW ++ [G.a x]).length = recW.length + 1 := by simp
    refine ⟨by have := hih.1; omega, fun i hi hi' => ?_, fun e he => ?_, fun e he => ?_, by omega⟩
    · have h1 := hih.2.1 i (by rw [hlen1]; omega) hi'
      rw [h1, List.getElem_append_left hi]
    · have hne : e ≠ x := fun h => he (h ▸ List.mem_cons_self ..)
      have hnr : e ∉ rest := fun h => he (List.mem_cons_of_mem _ h)
      rw [hih.2.2.1 e hnr, Function.update_of_ne hne]
    · rcases List.mem_cons.mp he with rfl | hr
      · have hass : (assignBaseAux G rest (Function.update assign e recW.length) (recW ++ [G.a e])).val.1 e =
            recW.length := by rw [hih.2.2.1 e hx_not, Function.update_self]
        have hlt : (assignBaseAux G rest (Function.update assign e recW.length) (recW ++ [G.a e])).val.1 e <
            (assignBaseAux G rest (Function.update assign e recW.length) (recW ++ [G.a e])).val.2.length := by
          rw [hass, hih.1, hlen1]; omega
        refine ⟨hlt, ?_⟩
        have h1 := hih.2.1 recW.length (by rw [hlen1]; omega) (by rw [hih.1, hlen1]; omega)
        have h2 : (recW ++ [G.a e])[recW.length]'(by rw [hlen1]; omega) = G.a e := by
          rw [List.getElem_append_right (le_refl _)]; simp
        simpa [hass, h2] using h1
      · exact hih.2.2.2.1 e hr

/-- Merge qualified assignments from a round with the recursive loop output on `remaining`,
shifting recursive dictionary indices by `roundRec.length` in `O(|U|)` operations. -/
private def mergeRoundAssign {M : ℕ} (offset : ℕ)
    (roundAssign recAssign : Fin M → ℕ) :
    List (Fin M) → (Fin M → ℕ) → Comp (Fin M → ℕ)
  | [], acc => Comp.pure acc
  | e :: rest, acc =>
    Comp.bind (Comp.emitN .arrayWrite 2 (Function.update acc e (offset + recAssign e))) fun acc' =>
      mergeRoundAssign offset roundAssign recAssign rest acc'

private theorem mergeRoundAssign_spec {M : ℕ} (offset : ℕ)
    (roundAssign recAssign : Fin M → ℕ) :
    ∀ (rem : List (Fin M)) (acc : Fin M → ℕ),
      let res := (mergeRoundAssign offset roundAssign recAssign rem acc).val
      (∀ e ∈ rem, res e = offset + recAssign e) ∧
      (∀ e, e ∉ rem → res e = acc e) ∧
      (mergeRoundAssign offset roundAssign recAssign rem acc).cost = 2 * rem.length := by
  intro rem
  induction rem with
  | nil => intro acc; simp [mergeRoundAssign]
  | cons x rest ih =>
    intro acc
    unfold mergeRoundAssign
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, List.length_cons]
    have hih := ih (Function.update acc x (offset + recAssign x))
    refine ⟨fun e he => ?_, fun e he => ?_, by omega⟩
    · rcases List.mem_cons.mp he with rfl | hr
      · by_cases her : e ∈ rest
        · exact hih.1 e her
        · rw [hih.2.1 e her, Function.update_self]
      · exact hih.1 e hr
    · have hne : e ≠ x := fun h => he (h ▸ List.mem_cons_self ..)
      have hnr : e ∉ rest := fun h => he (List.mem_cons_of_mem _ h)
      rw [hih.2.1 e hnr, Function.update_of_ne hne]

/-- Outer certificate-assignment loop of Algorithm 4 (with explicit recursion bound `fuel`
initialized to `U.length`, halving `U.length` on every accepted round). -/
noncomputable def certLoopAux (G : PivotGraph) :
    ℕ → (U : List (Fin G.M)) → SimpleEdgeList G U →
    LVComp ((Fin G.M → ℕ) × List ℝ)
  | 0, U, _ => LVComp.ofComp (assignBaseAux G U (fun _ => 0) [])
  | fuel + 1, U, hSimple =>
    if hU : 32 * G.t < U.length then
      LVComp.seq (certRound G U hSimple hU) fun r =>
        if hrem : SimpleEdgeList G r.2.1 then
          LVComp.seq (certLoopAux G fuel r.2.1 hrem) fun recOut =>
            LVComp.ofComp (
              Comp.bind (mergeRoundAssign r.2.2.length r.1 recOut.1 r.2.1 r.1) fun merged =>
              Comp.bind (Comp.emitN .arrayWrite recOut.2.length (r.2.2 ++ recOut.2)) fun allRec =>
                Comp.pure (merged, allRec))
        else
          LVComp.ofComp (assignBaseAux G U (fun _ => 0) [])
    else
      LVComp.ofComp (assignBaseAux G U (fun _ => 0) [])

theorem certLoopAux_spec (G : PivotGraph) :
    ∀ (fuel : ℕ) (U : List (Fin G.M)) (hSimple : SimpleEdgeList G U),
      U.length ≤ fuel →
      LVComp.AlwaysCorrect (certLoopAux G fuel U hSimple) (fun out =>
        out.2.length ≤ (Nat.log 2 U.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t ∧
        ∀ e ∈ U, ∃ hlt : out.1 e < out.2.length,
          let lam := out.2[out.1 e]'hlt
          lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧
          ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam) ∧
      LVComp.expectedCost (certLoopAux G fuel U hSimple) ≤
        (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
        (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length + 1 : ℕ) : ENNReal) *
          (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
  intro fuel
  induction fuel with
  | zero =>
    intro U hSimple hlen
    have hnil : U = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    unfold certLoopAux
    refine ⟨LVComp.ofComp_alwaysCorrect _ _ ⟨by simp [assignBaseAux], fun _ h => absurd h List.not_mem_nil⟩, ?_⟩
    rw [LVComp.ofComp_expectedCost]
    simp [assignBaseAux]
  | succ fuel ih =>
    intro U hSimple hfuel
    unfold certLoopAux
    by_cases hU : 32 * G.t < U.length
    · rw [dif_pos hU]
      have hround := certRound_spec G U hSimple hU
      have hU_ge2 : 2 ≤ U.length := by
        have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
        omega
      have ht2 : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
      have hu2 : 2 ≤ uParam G.t := uParam_ge_two ht2
      -- Helper for any valid round output `r`
      let P_round : ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ) → Prop := fun r =>
        SimpleEdgeList G r.2.1 ∧
        (∀ e ∈ r.2.1, e ∈ U) ∧
        2 * r.2.1.length ≤ U.length ∧
        r.2.2.length ≤ 1120 * G.t * uParam G.t ∧
        (∀ e ∈ U, e ∈ r.2.1 ∨
          ∃ hlt : r.1 e < r.2.2.length,
            let lam := r.2.2[r.1 e]'hlt
            lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧
            ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam)
      -- Key logarithmic halving lemma for `r.2.1.length ≤ U.length / 2`
      have hlog_drop : ∀ m : ℕ, 2 * m ≤ U.length →
          (Nat.log 2 m + 1) + 1 ≤ Nat.log 2 U.length + 1 ∨ m = 0 := by
        intro m hm
        by_cases hm0 : m = 0
        · exact Or.inr hm0
        · left
          have h1 : Nat.log 2 m ≤ Nat.log 2 (U.length / 2) := Nat.log_mono_right (by omega)
          have h2 : Nat.log 2 (U.length / 2) + 1 = Nat.log 2 U.length :=
            (Nat.log_of_one_lt_of_le (by norm_num) hU_ge2).symm
          omega
      refine ⟨?_, ?_⟩
      · -- AlwaysCorrect
        refine LVComp.seq_alwaysCorrect _ _ P_round _ hround.1 (fun r hr => ?_)
        rw [dif_pos hr.1]
        have hrem_le : r.2.1.length ≤ fuel := by omega
        have hih := ih r.2.1 hr.1 hrem_le
        refine LVComp.seq_alwaysCorrect _ _ _ _ hih.1 (fun recOut hrec => ?_)
        refine LVComp.ofComp_alwaysCorrect _ _ ?_
        change (r.2.2 ++ recOut.2).length ≤ (Nat.log 2 U.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t ∧
          ∀ e ∈ U, ∃ hlt : (mergeRoundAssign r.2.2.length r.1 recOut.1 r.2.1 r.1).val e < (r.2.2 ++ recOut.2).length,
            let lam := (r.2.2 ++ recOut.2)[(mergeRoundAssign r.2.2.length r.1 recOut.1 r.2.1 r.1).val e]'hlt
            lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam
        have hmrg := mergeRoundAssign_spec r.2.2.length r.1 recOut.1 r.2.1 r.1
        refine ⟨?_, fun e heU => ?_⟩
        · rw [List.length_append]
          rcases hlog_drop r.2.1.length hr.2.2.1 with hdrop | hm0
          · have h1 : (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t + 1120 * G.t * uParam G.t =
                ((Nat.log 2 r.2.1.length + 1) + 1) * 1120 * G.t * uParam G.t := by ring
            have h2 : ((Nat.log 2 r.2.1.length + 1) + 1) * 1120 * G.t * uParam G.t ≤
                (Nat.log 2 U.length + 1) * 1120 * G.t * uParam G.t :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdrop))
            have := hr.2.2.2.1; have := hrec.1
            omega
          · have hlog1 : 1 ≤ Nat.log 2 U.length := Nat.log_pos (by norm_num) hU_ge2
            have hrec0 : recOut.2.length ≤ 1120 * G.t * uParam G.t + 32 * G.t := by
              have := hrec.1; rw [hm0, Nat.log_zero_right] at this; simpa using this
            have h2 : 2 * 1120 * G.t * uParam G.t ≤ (Nat.log 2 U.length + 1) * 1120 * G.t * uParam G.t :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
            have := hr.2.2.2.1
            have h2eq : 2 * 1120 * G.t * uParam G.t = 1120 * G.t * uParam G.t + 1120 * G.t * uParam G.t := by ring
            omega
        · by_cases her : e ∈ r.2.1
          · obtain ⟨hlt_rec, hrg, hle, hwalk⟩ := hrec.2 e her
            have hm_eq := hmrg.1 e her
            have hlt : (mergeRoundAssign r.2.2.length r.1 recOut.1 r.2.1 r.1).val e < (r.2.2 ++ recOut.2).length := by
              rw [hm_eq, List.length_append]; omega
            refine ⟨hlt, ?_⟩
            have hget : (r.2.2 ++ recOut.2)[(mergeRoundAssign r.2.2.length r.1 recOut.1 r.2.1 r.1).val e]'hlt =
                recOut.2[recOut.1 e]'hlt_rec := by
              simpa [hm_eq, List.getElem_append_right] using
                (List.getElem_append_right (l₁ := r.2.2) (l₂ := recOut.2) (i := r.2.2.length + recOut.1 e)
                  (Nat.le_add_right _ _))
            dsimp only; rw [hget]; exact ⟨hrg, hle, hwalk⟩
          · rcases hr.2.2.2.2 e heU with hrem' | ⟨hlt_r, hrg, hle, hwalk⟩
            · exact absurd hrem' her
            · have hm_eq := hmrg.2.1 e her
              have hlt : (mergeRoundAssign r.2.2.length r.1 recOut.1 r.2.1 r.1).val e < (r.2.2 ++ recOut.2).length := by
                rw [hm_eq, List.length_append]; omega
              refine ⟨hlt, ?_⟩
              have hget : (r.2.2 ++ recOut.2)[(mergeRoundAssign r.2.2.length r.1 recOut.1 r.2.1 r.1).val e]'hlt =
                  r.2.2[r.1 e]'hlt_r := by
                simpa [hm_eq] using List.getElem_append_left (bs := recOut.2) hlt_r
              dsimp only; rw [hget]; exact ⟨hrg, hle, hwalk⟩
      · -- Expected cost
        let X : ENNReal := (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3
        refine LVComp.seq_expectedCost_le _ _ P_round
          ((14000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + X))
          ((14000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
            (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (3500 * (treeQueryOverhead : ENNReal)) * X)
          hround.1 hround.2 (fun r hr => ?_) |>.trans ?_
        · rw [dif_pos hr.1]
          have hrem_le : r.2.1.length ≤ fuel := by omega
          have hih := ih r.2.1 hr.1 hrem_le
          have hrem_half : 2 * r.2.1.length ≤ U.length := hr.2.2.1
          by_cases hm0 : r.2.1.length = 0
          · have hrem_nil : r.2.1 = [] := List.eq_nil_of_length_eq_zero hm0
            have hnil_spec : ∀ (L : List (Fin G.M)) (hL : SimpleEdgeList G L), L = [] →
                LVComp.expectedCost (certLoopAux G fuel L hL) = 0 ∧
                LVComp.AlwaysCorrect (certLoopAux G fuel L hL) (fun recOut => recOut.2.length = 0) := by
              rintro L hL rfl
              cases fuel with
              | zero =>
                exact ⟨by simp [certLoopAux, LVComp.ofComp_expectedCost, assignBaseAux],
                  LVComp.ofComp_alwaysCorrect _ _ (by simp [assignBaseAux])⟩
              | succ f' =>
                unfold certLoopAux
                have hnot : ¬ 32 * G.t < ([] : List (Fin G.M)).length := by simp
                rw [dif_neg hnot]
                exact ⟨by simp [LVComp.ofComp_expectedCost, assignBaseAux],
                  LVComp.ofComp_alwaysCorrect _ _ (by simp [assignBaseAux])⟩
            obtain ⟨hih_c, hih_0⟩ := hnil_spec r.2.1 hr.1 hrem_nil
            refine LVComp.seq_expectedCost_le _ _ (fun recOut => recOut.2.length = 0) 0 0 hih_0 (by rw [hih_c])
              (fun recOut h0 => ?_) |>.trans (by simp)
            rw [LVComp.ofComp_expectedCost]
            simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
            rw [(mergeRoundAssign_spec r.2.2.length r.1 recOut.1 r.2.1 r.1).2.2, hm0, h0]
            simp
          · have hdrop : Nat.log 2 r.2.1.length + 1 ≤ Nat.log 2 U.length := by
              rcases hlog_drop r.2.1.length hrem_half with h | h
              · omega
              · exact absurd h hm0
            have hrec_len_bd : ∀ recOut : (Fin G.M → ℕ) × List ℝ,
                recOut.2.length ≤ (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t →
                recOut.2.length ≤ 3500 * (G.t * (uParam G.t) ^ 3) := by
              intro recOut hrl
              have hU_sq : U.length ≤ G.t * G.t := hSimple.length_le_sq
              have hpow : G.t + 2 ≤ 2 ^ uParam G.t := Nat.le_pow_clog (by norm_num) (G.t + 2)
              have hU_lt : U.length < 2 ^ (2 * uParam G.t) := by
                have h1 : (G.t + 2) ^ 2 ≤ (2 ^ uParam G.t) ^ 2 := Nat.pow_le_pow_left hpow 2
                rw [← pow_mul, mul_comm (uParam G.t) 2] at h1
                nlinarith
              have hlogU_le : Nat.log 2 U.length ≤ 2 * uParam G.t := by
                have hlt := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hU_lt
                omega
              have h1 : (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t ≤
                  2240 * (G.t * (uParam G.t) ^ 2) := by
                calc (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t
                    ≤ (2 * uParam G.t) * 1120 * G.t * uParam G.t :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
                  _ = 2240 * (G.t * (uParam G.t) ^ 2) := by ring
              have h2 : G.t * (uParam G.t) ^ 2 ≤ G.t * (uParam G.t) ^ 3 :=
                Nat.mul_le_mul_left G.t (Nat.pow_le_pow_right (by omega) (by norm_num))
              have h3 : G.t ≤ G.t * (uParam G.t) ^ 3 :=
                Nat.le_mul_of_pos_right G.t (by positivity)
              omega
            refine LVComp.seq_expectedCost_le _ _
              (fun recOut => recOut.2.length ≤ (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t)
              ((28000010 * (treeQueryOverhead : ENNReal)) * (r.2.1.length : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 r.2.1.length + 1 : ℕ) : ENNReal) * X))
              ((treeQueryOverhead : ENNReal) * (U.length : ENNReal) + (3500 * (treeQueryOverhead : ENNReal)) * X)
              (fun c hc => (hih.1 c hc).1) (by simpa only [X, mul_assoc] using hih.2) (fun recOut hrl => ?_) |>.trans ?_
            · rw [LVComp.ofComp_expectedCost]
              simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
              have hmrg_c := (mergeRoundAssign_spec r.2.2.length r.1 recOut.1 r.2.1 r.1).2.2
              have hrl' := hrec_len_bd recOut hrl
              have hnat : (mergeRoundAssign r.2.2.length r.1 recOut.1 r.2.1 r.1).cost + recOut.2.length ≤
                  U.length + 3500 * (G.t * (uParam G.t) ^ 3) := by omega
              dsimp only [X]
              apply le_trans (show _ ≤ (U.length : ENNReal) + 3500 * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) by exact_mod_cast hnat)
              convert queryOverhead_enn_ge ((U.length : ENNReal) + 3500 * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3)) using 1 <;> ring
            · have h2r : (28000010 * (treeQueryOverhead : ENNReal)) * (r.2.1.length : ENNReal) ≤ (14000005 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) := by
                have hnat : 28000010 * r.2.1.length ≤ 14000005 * U.length := by omega
                have hb : (28000010 : ENNReal) * (r.2.1.length : ENNReal) ≤ 14000005 * (U.length : ENNReal) := by exact_mod_cast hnat
                simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hb zero_le
              have hlog_enn : ((Nat.log 2 r.2.1.length + 1 : ℕ) : ENNReal) ≤ ((Nat.log 2 U.length : ℕ) : ENNReal) := by
                exact_mod_cast hdrop
              calc ((28000010 * (treeQueryOverhead : ENNReal)) * (r.2.1.length : ENNReal) +
                      (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 r.2.1.length + 1 : ℕ) : ENNReal) * X)) +
                    ((treeQueryOverhead : ENNReal) * (U.length : ENNReal) + (3500 * (treeQueryOverhead : ENNReal)) * X)
                  ≤ ((14000005 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) + (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X)) +
                    ((treeQueryOverhead : ENNReal) * (U.length : ENNReal) + (3500 * (treeQueryOverhead : ENNReal)) * X) :=
                    add_le_add (add_le_add h2r (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hlog_enn zero_le) zero_le)) le_rfl
                _ = (14000006 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                      (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (3500 * (treeQueryOverhead : ENNReal)) * X := by ring
                _ ≤ (14000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                      (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (3500 * (treeQueryOverhead : ENNReal)) * X :=
                    add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le) le_rfl) le_rfl
        · calc (14000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + X) +
                ((14000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                  (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (3500 * (treeQueryOverhead : ENNReal)) * X)
              = (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (14003500 * (treeQueryOverhead : ENNReal)) * X := by ring
            _ ≤ (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (14005000 * (treeQueryOverhead : ENNReal)) * X :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
            _ = (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length + 1 : ℕ) : ENNReal) * (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
                dsimp only [X]; push_cast; ring
    · -- Base case: `U.length ≤ 32 * G.t`
      rw [dif_neg hU]
      have hU_le : U.length ≤ 32 * G.t := Nat.le_of_not_lt hU
      have hba := assignBaseAux_spec G U (fun _ => 0) [] hSimple.nodup
      refine ⟨LVComp.ofComp_alwaysCorrect _ _ ⟨?_, fun e heU => ?_⟩, ?_⟩
      · rw [hba.1]; simp; omega
      · obtain ⟨hlt, hget⟩ := hba.2.2.2.1 e heU
        refine ⟨hlt, ?_⟩
        dsimp only
        rw [hget]
        refine ⟨⟨e, rfl⟩, le_refl _, ⟨.cons e (Or.inl ⟨rfl, rfl⟩) (.nil _), ?_⟩⟩
        simp only [PivotGraph.Walk.len, add_zero]
        have hP1 := certP_ge_one G
        have ha := G.a_pos e
        nlinarith
      · rw [LVComp.ofComp_expectedCost, hba.2.2.2.2]
        calc ((2 * U.length : ℕ) : ENNReal) = 2 * (U.length : ENNReal) := by push_cast; ring
          _ ≤ (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) := mul_le_mul_of_nonneg_right (calc (2 : ENNReal) ≤ 28000010 := by norm_num
            _ ≤ _ := queryOverhead_enn_ge 28000010 |>.trans_eq (mul_comm _ _)) zero_le
          _ ≤ _ := le_self_add

/-- Coalesce adjacent equal weights from a sorted list of `(weight, origIdx)` pairs into a sorted
dictionary `dict : List ℝ` and index map `oldToDict : Fin R → ℕ`, costing `3 * xs.length` ops. -/
private noncomputable def coalesceScan {R : ℕ} :
    List (ℝ × Fin R) → Option ℝ → List ℝ → (Fin R → ℕ) → Comp (List ℝ × (Fin R → ℕ))
  | [], _, dict, idxMap => Comp.pure (dict, idxMap)
  | (w, orig) :: rest, none, dict, idxMap =>
    let pos := dict.length
    Comp.bind (Comp.emitN .arrayWrite 3 (dict ++ [w], Function.update idxMap orig pos)) fun st =>
      coalesceScan rest (some w) st.1 st.2
  | (w, orig) :: rest, some lastW, dict, idxMap =>
    Comp.bind (Comp.realLe w lastW) fun eqFlag =>
      if eqFlag then
        let pos := dict.length - 1
        Comp.bind (Comp.emitN .arrayWrite 2 (Function.update idxMap orig pos)) fun m' =>
          coalesceScan rest (some lastW) dict m'
      else
        let pos := dict.length
        Comp.bind (Comp.emitN .arrayWrite 2 (dict ++ [w], Function.update idxMap orig pos)) fun st =>
          coalesceScan rest (some w) st.1 st.2

private theorem coalesceScan_spec {R : ℕ} :
    ∀ (xs : List (ℝ × Fin R)) (last : Option ℝ) (dict : List ℝ) (idxMap : Fin R → ℕ)
      (seen : Finset (Fin R)),
      xs.Pairwise (fun a b => a.1 ≤ b.1) →
      (xs.map Prod.snd).Nodup →
      (∀ p ∈ xs, p.2 ∉ seen) →
      dict.Pairwise (· ≤ ·) →
      (∀ i ∈ seen, ∃ hlt : idxMap i < dict.length, dict[idxMap i]'hlt = dict[idxMap i]'hlt) →
      (match last with
        | none => dict = []
        | some lw =>
          ∃ hpos : 0 < dict.length, dict[dict.length - 1]'(by omega) = lw ∧
            (∀ d ∈ dict, d ≤ lw) ∧ (∀ p ∈ xs, lw ≤ p.1)) →
      let res := (coalesceScan xs last dict idxMap).val
      res.1.Pairwise (· ≤ ·) ∧
      dict.length ≤ res.1.length ∧
      res.1.length ≤ dict.length + xs.length ∧
      (∀ k (hk : k < dict.length) (hk' : k < res.1.length), res.1[k]'hk' = dict[k]'hk) ∧
      (∀ i ∈ seen, res.2 i = idxMap i) ∧
      (∀ p ∈ xs, ∃ hlt : res.2 p.2 < res.1.length, res.1[res.2 p.2]'hlt = p.1) ∧
      (coalesceScan xs last dict idxMap).cost = 3 * xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro last dict idxMap seen _ _ _ hsort _ _
    simp [coalesceScan, hsort]
  | cons hd rest ih =>
    intro last dict idxMap seen hpair hnd hdisj hsort hseen hlast
    rcases hd with ⟨w, orig⟩
    obtain ⟨hw_le, hrest_pair⟩ := List.pairwise_cons.mp hpair
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨horig_not, hrest_nd⟩ := hnd
    have horig_rest : ∀ p ∈ rest, p.2 ≠ orig := fun p hp h => horig_not (List.mem_map.mpr ⟨p, hp, h⟩)
    have hdisj_next : ∀ p ∈ rest, p.2 ∉ insert orig seen := by
      intro p hp hm
      rcases Finset.mem_insert.mp hm with h | hs
      · exact horig_rest p hp h
      · exact hdisj p (List.mem_cons_of_mem _ hp) hs
    cases last with
    | none =>
      have hdict_nil : dict = [] := hlast
      subst hdict_nil
      unfold coalesceScan
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost,
        List.length_nil, List.nil_append, List.length_cons]
      have hih := ih (some w) [w] (Function.update idxMap orig 0) (insert orig seen) hrest_pair hrest_nd
        hdisj_next (List.pairwise_singleton _ _)
        (fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hs
          · exact ⟨by simp, rfl⟩
          · obtain ⟨hlt, _⟩ := hseen i hs; simp at hlt)
        ⟨by simp, by simp, fun d hd => by simp [List.mem_singleton.mp hd], hw_le⟩
      have hlen1 : 1 ≤ (coalesceScan rest (some w) [w] (Function.update idxMap orig 0)).val.1.length := hih.2.1
      refine ⟨hih.1, Nat.zero_le _, by have := hih.2.2.1; simp at this; omega,
        fun _ hk _ => absurd hk (Nat.not_lt_zero _),
        fun i hi => ?_, fun p hp => ?_, by omega⟩
      · have hne : i ≠ orig := fun h => hdisj (w, orig) (List.mem_cons_self ..) (h ▸ hi)
        rw [hih.2.2.2.2.1 i (Finset.mem_insert_of_mem hi), Function.update_of_ne hne]
      · rcases List.mem_cons.mp hp with rfl | hpr
        · have hidx_eq : (coalesceScan rest (some w) [w] (Function.update idxMap orig 0)).val.2 orig = 0 := by
            rw [hih.2.2.2.2.1 orig (Finset.mem_insert_self ..), Function.update_self]
          refine ⟨by rw [hidx_eq]; omega, ?_⟩
          have hget := hih.2.2.2.1 0 (by simp) (by omega)
          simpa [hidx_eq] using hget
        · exact hih.2.2.2.2.2.1 p hpr
    | some lw =>
      obtain ⟨hdict_pos, hlast_get, hdict_le, hlw_le⟩ := hlast
      have hlw_w : lw ≤ w := hlw_le (w, orig) (List.mem_cons_self ..)
      by_cases hweq : w ≤ lw
      · have hflag : (Comp.realLe w lw).val = true := decide_eq_true hweq
        unfold coalesceScan
        simp only [Comp.bind_val', Comp.bind_cost', Comp.realLe_cost, hflag, ↓reduceIte,
          Comp.emitN_val, Comp.emitN_cost, List.length_cons]
        have hw_eq_lw : w = lw := le_antisymm hweq hlw_w
        have hih := ih (some lw) dict (Function.update idxMap orig (dict.length - 1)) (insert orig seen)
          hrest_pair hrest_nd hdisj_next hsort
          (fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hs
            · exact ⟨by simp; omega, rfl⟩
            · have hne : i ≠ orig := fun h => hdisj (w, orig) (List.mem_cons_self ..) (h ▸ hs)
              obtain ⟨hlt, _⟩ := hseen i hs
              exact ⟨by simp [Function.update_of_ne hne, hlt], rfl⟩)
          ⟨hdict_pos, hlast_get, hdict_le, fun p hp => hlw_le p (List.mem_cons_of_mem _ hp)⟩
        refine ⟨hih.1, hih.2.1, by have := hih.2.2.1; omega, hih.2.2.2.1,
          fun i hi => ?_, fun p hp => ?_, by omega⟩
        · have hne : i ≠ orig := fun h => hdisj (w, orig) (List.mem_cons_self ..) (h ▸ hi)
          rw [hih.2.2.2.2.1 i (Finset.mem_insert_of_mem hi), Function.update_of_ne hne]
        · rcases List.mem_cons.mp hp with rfl | hpr
          · have hidx_eq : (coalesceScan rest (some lw) dict (Function.update idxMap orig (dict.length - 1))).val.2 orig =
                dict.length - 1 := by
              rw [hih.2.2.2.2.1 orig (Finset.mem_insert_self ..), Function.update_self]
            have hlt : dict.length - 1 < dict.length := by omega
            refine ⟨by rw [hidx_eq]; have := hih.2.1; omega, ?_⟩
            have hget := hih.2.2.2.1 (dict.length - 1) hlt (by have := hih.2.1; omega)
            simpa [hidx_eq, hw_eq_lw, hlast_get] using hget
          · exact hih.2.2.2.2.2.1 p hpr
      · have hflag : (Comp.realLe w lw).val = false := decide_eq_false hweq
        unfold coalesceScan
        simp only [Comp.bind_val', Comp.bind_cost', Comp.realLe_cost, hflag, Bool.false_eq_true,
          ↓reduceIte, Comp.emitN_val, Comp.emitN_cost, List.length_cons]
        have hdict_sort' : (dict ++ [w]).Pairwise (· ≤ ·) := by
          rw [List.pairwise_append]
          refine ⟨hsort, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]
          exact (hdict_le a ha).trans hlw_w
        have hlen' : (dict ++ [w]).length = dict.length + 1 := by simp
        have hih := ih (some w) (dict ++ [w]) (Function.update idxMap orig dict.length) (insert orig seen)
          hrest_pair hrest_nd hdisj_next hdict_sort'
          (fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hs
            · exact ⟨by simp, rfl⟩
            · have hne : i ≠ orig := fun h => hdisj (w, orig) (List.mem_cons_self ..) (h ▸ hs)
              obtain ⟨hlt, _⟩ := hseen i hs
              exact ⟨by simp [Function.update_of_ne hne]; omega, rfl⟩)
          ⟨by omega, by simp [List.getElem_append_right], fun d hd => by
            rcases List.mem_append.mp hd with hdd | hdw
            · exact (hdict_le d hdd).trans hlw_w
            · rw [List.mem_singleton.mp hdw], hw_le⟩
        refine ⟨hih.1, by have := hih.2.1; omega, by have := hih.2.2.1; omega,
          fun k hk hk' => ?_, fun i hi => ?_, fun p hp => ?_, by omega⟩
        · have h1 := hih.2.2.2.1 k (by rw [hlen']; omega) hk'
          rw [h1, List.getElem_append_left hk]
        · have hne : i ≠ orig := fun h => hdisj (w, orig) (List.mem_cons_self ..) (h ▸ hi)
          rw [hih.2.2.2.2.1 i (Finset.mem_insert_of_mem hi), Function.update_of_ne hne]
        · rcases List.mem_cons.mp hp with rfl | hpr
          · have hidx_eq : (coalesceScan rest (some w) (dict ++ [w]) (Function.update idxMap orig dict.length)).val.2 orig =
                dict.length := by
              rw [hih.2.2.2.2.1 orig (Finset.mem_insert_self ..), Function.update_self]
            refine ⟨by rw [hidx_eq]; have := hih.2.1; omega, ?_⟩
            have h1 := hih.2.2.2.1 dict.length (by rw [hlen']; omega) (by have := hih.2.1; omega)
            have h2 : (dict ++ [w])[dict.length]'(by rw [hlen']; omega) = w := by
              rw [List.getElem_append_right (le_refl _)]; simp
            simpa [hidx_eq, h2] using h1
          · exact hih.2.2.2.2.2.1 p hpr

/-- Sort and coalesce recorded weights `recW : List ℝ` into a sorted dictionary `dict : List ℝ`
and map every index `i : Fin recW.length` to its position in `dict`, costing
`O(|recW| * log(|recW| + 2))` operations. -/
noncomputable def buildDictionary (recW : List ℝ) : Comp (List ℝ × (Fin recW.length → ℕ)) :=
  let indexed := (List.finRange recW.length).map fun i => (recW[i.val]'i.isLt, i)
  Comp.bind (Comp.emitN .arrayRead recW.length indexed) fun idxList =>
  Comp.bind (mergeSortComp Prod.fst idxList) fun sorted =>
    coalesceScan sorted none [] (fun _ => 0)

theorem buildDictionary_spec (recW : List ℝ) :
    let res := (buildDictionary recW).val
    res.1.Pairwise (· ≤ ·) ∧
    res.1.length ≤ recW.length ∧
    (∀ i : Fin recW.length, ∃ hlt : res.2 i < res.1.length, res.1[res.2 i]'hlt = recW[i.val]'i.isLt) ∧
    (buildDictionary recW).cost ≤ (3 * Nat.clog 2 (recW.length + 2) + 4) * recW.length := by
  dsimp only
  set indexed := (List.finRange recW.length).map fun i => (recW[i.val]'i.isLt, i)
  have hidx_len : indexed.length = recW.length := by simp [indexed]
  have hidx_nd : (indexed.map Prod.snd).Nodup := by
    have : indexed.map Prod.snd = List.finRange recW.length := by
      simp [indexed, List.map_map, Function.comp_def]
    rw [this]; exact List.nodup_finRange _
  set sorted := (mergeSortComp Prod.fst indexed).val
  have hperm : sorted.Perm indexed := mergeSortComp_perm Prod.fst indexed
  have hsort : sorted.Pairwise (fun a b => a.1 ≤ b.1) := mergeSortComp_sorted Prod.fst indexed
  have hsnd_nd : (sorted.map Prod.snd).Nodup := (hperm.map Prod.snd).nodup_iff.mpr hidx_nd
  have hslen : sorted.length = recW.length := by rw [hperm.length_eq, hidx_len]
  have hcs := coalesceScan_spec sorted none [] (fun _ => 0) ∅ hsort hsnd_nd
    (fun _ _ => Finset.notMem_empty _) List.Pairwise.nil (fun _ h => absurd h (Finset.notMem_empty _)) rfl
  unfold buildDictionary
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  refine ⟨hcs.1, by have := hcs.2.2.1; simp [hslen] at this; exact this, fun i => ?_, ?_⟩
  · have hmem : (recW[i.val]'i.isLt, i) ∈ sorted :=
      hperm.symm.subset (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    exact hcs.2.2.2.2.2.1 (recW[i.val]'i.isLt, i) hmem
  · have hc1 := mergeSortComp_cost_le Prod.fst indexed
    rw [hidx_len] at hc1
    have hc2 := hcs.2.2.2.2.2.2
    rw [hslen] at hc2
    have hmul : (3 * Nat.clog 2 (recW.length + 2) + 4) * recW.length =
        3 * Nat.clog 2 (recW.length + 2) * recW.length + 4 * recW.length := by ring
    change recW.length + ((mergeSortComp Prod.fst indexed).cost + (coalesceScan sorted none [] (fun _ => 0)).cost) ≤ _
    omega

/-! Operational entry points with erased accepted-round certificates. -/
noncomputable def runAcceptedCertificateRound (G : PivotGraph) (U : List (Fin G.M))
    (simple : SimpleEdgeList G U) (large : 32*G.t<U.length) :
    LVComp ((Fin G.M→ℕ)×List (Fin G.M)×List ℝ) := certRound G U simple large

theorem runAcceptedCertificateRound_simple (G : PivotGraph) (U : List (Fin G.M))
    (simple : SimpleEdgeList G U) (large : 32*G.t<U.length) :
    LVComp.AlwaysCorrect (runAcceptedCertificateRound G U simple large)
      (fun result =>SimpleEdgeList G result.2.1) :=
  fun result supported =>((certRound_spec G U simple large).1 result supported).1

noncomputable def runBaseCertificateAssignments (G : PivotGraph) (U : List (Fin G.M)) :
    Comp ((Fin G.M→ℕ)×List ℝ) := assignBaseAux G U (fun _=>0) []

def mergeCertificateAssignments {M : ℕ} (offset : ℕ) (assignment recursive : Fin M→ℕ)
    (remaining : List (Fin M)) : Comp (Fin M→ℕ) :=
  mergeRoundAssign offset assignment recursive remaining assignment

/-! Public proof interfaces for the retained sampled-record round. -/
noncomputable abbrev storedRoundQualify := @qualifyByGroups
alias storedRoundQualify_spec := qualifyByGroups_spec
noncomputable abbrev storedRoundSimpleEdgeWeight := @simpleEdgeWeight
alias storedRoundSimpleEdgeWeight_eq := simpleEdgeWeight_eq
alias storedRoundSimpleEdgeWeight_pos := simpleEdgeWeight_pos
alias storedRoundSubWalkToPivotWalk := subWalk_to_pivotWalk
alias storedRoundSampleGraph_spec := sampleEdgesLV_spec
alias storedRoundMemSupportOfComp := mem_support_ofComp_iff
alias storedRoundMemSupportSeq := mem_support_seq_iff
alias storedRoundQueryOverhead := queryOverhead_enn_ge
noncomputable abbrev storedLoopBaseAux := @assignBaseAux
alias storedLoopBaseAux_spec := assignBaseAux_spec
abbrev storedLoopMergeAux := @mergeRoundAssign
alias storedLoopMergeAux_spec := mergeRoundAssign_spec

end SSSP.Routing
