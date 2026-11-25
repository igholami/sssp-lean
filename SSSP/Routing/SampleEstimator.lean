import SSSP.Routing.BandQuotients
import SSSP.Routing.PrunedDijkstra
import SSSP.Routing.CriticalEdges
import SSSP.Model.Asymptotics
import Mathlib.Tactic

/-!
# Sample Distance Estimator — Algorithm 5 and Lemma 6.7 (`lem:estimate`)

Implements **Algorithm 5 (`estimateSample`)** and proves **Lemma 6.7
(`estimateSample_spec`, `estimateSample_spec_linear`)**:
table size `O(t * log(t + 2))`, exact disconnection detection, unconditional
upper bound `d_S(x, y) ≤ Z`, conditional expectation
`E[Z | S] ≤ 256 * u^2 * d_S(x, y)`, and expected `LVComp` cost
`O(h + t * log^3(t + 2))`.
-/

set_option autoImplicit false

namespace SSSP.Routing

open SSSP.Model SSSP.Primitives
open scoped Classical

/-! ## Section 7: Algorithm 5 (`estimateSample`) and Lemma 6.7 (`lem:estimate`) -/

/-! ### 7A. Monotone Contraction Sweep for All Band Quotients -/

/-- State carried across the monotone band contraction sweep. -/
private structure SweepState (t : ℕ) where
  uf : SmallLargeUF t
  remForest : List (Fin t × Fin t)
  remSorted : List (Fin t × Fin t)

/-- Invariant of the monotone contraction sweep after processing `k` bands. -/
private structure SweepInv {t : ℕ} (S : SampleGraph t)
    (sortedEdges forestEdges : List (Fin t × Fin t))
    (anchors : List ℝ) (k : ℕ) (hk : k ≤ anchors.length) (st : SweepState t) : Prop where
  sl : SLInv (if h0 : k = 0 then ∅
    else (forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
      (fun e => (TParam t : ℝ) ^ 2 * S.w e < anchors[k - 1]'(by omega))) st.uf
  remF_sort : st.remForest.Pairwise (fun p q => S.w s(p.1, p.2) ≤ S.w s(q.1, q.2))
  remF_union :
    (if h0 : k = 0 then ∅
      else (forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
        (fun e => (TParam t : ℝ) ^ 2 * S.w e < anchors[k - 1]'(by omega))) ∪
    (st.remForest.map fun p => s(p.1, p.2)).toFinset =
    (forestEdges.map fun p => s(p.1, p.2)).toFinset
  remS_eq : st.remSorted =
    if h0 : k = 0 then sortedEdges
    else sortedEdges.filter (fun p => decide (anchors[k - 1]'(by omega) ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2)))
  remS_sort : st.remSorted.Pairwise (fun p q => S.w s(p.1, p.2) ≤ S.w s(q.1, q.2))

private theorem two_pow_two_clog_eq_TParam_sq (t : ℕ) :
    (2 : ℝ) ^ (2 * Nat.clog 2 (4 * t)) = (TParam t : ℝ) ^ 2 := by
  unfold TParam
  push_cast
  rw [← pow_mul, mul_comm]

private theorem two_clog_four_t_le {t : ℕ} (ht : 2 ≤ t) :
    2 * Nat.clog 2 (4 * t) ≤ 4 * uParam t := by
  have hu2 : 2 ≤ uParam t := uParam_ge_two ht
  have hpow : t + 2 ≤ 2 ^ uParam t := Nat.le_pow_clog (by norm_num) (t + 2)
  have h4t : 4 * t ≤ 2 ^ (uParam t + 2) := by
    rw [pow_add]; norm_num; omega
  have hclog : Nat.clog 2 (4 * t) ≤ uParam t + 2 := Nat.clog_le_of_le_pow h4t
  omega

private structure SweepRes {t : ℕ} (S : SampleGraph t) (anchors : List ℝ) (k : ℕ) where
  qds : ∀ b : Fin anchors.length, b.val < k → QuotientData S anchors[b.val]
  state : SweepState t

/-- Single band step of the monotone contraction sweep (non-recursive so Lean elaborates fast!). -/
private noncomputable def buildQuotientsStep {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (sortedEdges : List (Fin t × Fin t))
    (hperm_s : sortedEdges.Perm S.edgeList)
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1])
    (forestEdges : List (Fin t × Fin t))
    (hf_light : ∀ (W : ℝ) (x y : Fin t),
      SubReachable (S.E.filter fun e => S.w e < W) x y ↔
      SubReachable ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter fun e => S.w e < W) x y)
    (k : ℕ) (hk : k + 1 ≤ anchors.length)
    (prev : SweepRes S anchors k)
    (hprev : SweepInv S sortedEdges forestEdges anchors k (by omega) prev.state) :
    Comp { r : SweepRes S anchors (k + 1) // SweepInv S sortedEdges forestEdges anchors (k + 1) hk r.state } := by
  let t2Exp := 2 * Nat.clog 2 (4 * t)
  have hT2_eq : (2 : ℝ) ^ t2Exp = (TParam t : ℝ) ^ 2 := two_pow_two_clog_eq_TParam_sq t
  have hT2_pos : (0 : ℝ) < (TParam t : ℝ) ^ 2 := by
    have hT : 4 * t ≤ TParam t := TParam_ge
    have : (0 : ℝ) < (TParam t : ℝ) := by exact_mod_cast (show 0 < TParam t by omega)
    positivity
  let a := anchors[k]'(by omega)
  have ha : 0 < a := hpos a (List.getElem_mem (by omega))
  let c1Comp := contractBelow S.w t2Exp a prev.state.uf prev.state.remForest
  let c1 := c1Comp.val
  let c2Comp := dropBelow S.w t2Exp a prev.state.remSorted
  let c2 := c2Comp.val
  let upComp := Comp.doubleReal t2Exp a
  let up := upComp.val
  let winComp := takeUpTo S.w up c2
  let win := winComp.val
  have hprev_lt_a : ∀ (h0 : k ≠ 0), anchors[k - 1]'(by omega) ≤ a := by
    intro h0
    have hst := hstep (k - 1) (by omega)
    have hidx : (k - 1) + 1 = k := by omega
    have hT1 : (1 : ℝ) ≤ (TParam t : ℝ) := by
      have := TParam_ge (t := t); exact_mod_cast (show 1 ≤ TParam t by omega)
    have hap : 0 < anchors[k - 1]'(by omega) := hpos _ (List.getElem_mem (by omega))
    have hle1 : anchors[k - 1]'(by omega) ≤ (TParam t : ℝ) * anchors[k - 1]'(by omega) := by nlinarith
    have hle2 : (TParam t : ℝ) * anchors[k - 1]'(by omega) ≤ a := by simpa [a, hidx] using hst
    exact hle1.trans hle2
  let Eprev : Finset (Sym2 (Fin t)) :=
    if h0 : k = 0 then ∅
    else (forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
      (fun e => (TParam t : ℝ) ^ 2 * S.w e < anchors[k - 1]'(by omega))
  have hEprev_lt : ∀ e ∈ Eprev, (2 : ℝ) ^ t2Exp * S.w e < a := by
    intro e he; rw [hT2_eq]
    by_cases h0 : k = 0
    · simp [Eprev, h0] at he
    · simp only [Eprev, h0, ↓reduceDIte, Finset.mem_filter] at he
      exact lt_of_lt_of_le he.2 (hprev_lt_a h0)
  have hc1 := contractBelow_spec S.w t2Exp a prev.state.remForest Eprev prev.state.uf
    hprev.sl hEprev_lt hprev.remF_sort
  have hfilt_F : (Eprev ∪ (prev.state.remForest.map fun p => s(p.1, p.2)).toFinset).filter
      (fun e => (2 : ℝ) ^ t2Exp * S.w e < a) =
      (forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
        (fun e => (TParam t : ℝ) ^ 2 * S.w e < a) := by
    rw [hprev.remF_union]; ext e; simp [hT2_eq]
  have huf_sl : SLInv ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
      (fun e => (TParam t : ℝ) ^ 2 * S.w e < a)) c1.1 := by
    rw [← hfilt_F]; exact hc1.1
  have huf_equiv : ∀ x y, c1.1.comp x = c1.1.comp y ↔
      SubReachable (S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2) x y := by
    intro x y
    rw [huf_sl.equiv_reach, hf_light (a / (TParam t : ℝ) ^ 2) x y]
    have hset : ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
          fun e => (TParam t : ℝ) ^ 2 * S.w e < a) =
        ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
          fun e => S.w e < a / (TParam t : ℝ) ^ 2) := by
      ext e; simp only [Finset.mem_filter, and_congr_right_iff]
      intro _; rw [lt_div_iff₀ hT2_pos, mul_comm]
    rw [hset]
  have hc2 := dropBelow_spec S.w t2Exp a prev.state.remSorted hprev.remS_sort
  have hc2_eq : c2 = sortedEdges.filter (fun p => decide (a ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2))) := by
    change (dropBelow S.w t2Exp a prev.state.remSorted).val = _
    rw [hc2.1, hprev.remS_eq]
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte]; congr 1; funext p; simp [hT2_eq]
    · simp only [h0, ↓reduceDIte, List.filter_filter]; congr 1; funext p; rw [hT2_eq]
      have hle := hprev_lt_a h0
      by_cases ha_le : a ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2)
      · have hp_le : anchors[k - 1]'(by omega) ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2) := hle.trans ha_le
        simp [ha_le, hp_le]
      · simp [ha_le]
  have hwin_spec := takeUpTo_spec S.w up c2 hc2.2.1
  have hup_eq : up = (TParam t : ℝ) ^ 2 * a := by
    change (Comp.doubleReal t2Exp a).val = _; rw [Comp.doubleReal_val, hT2_eq]
  have hwin_eq : win = sortedEdges.filter (fun p =>
      decide (a ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2) ∧ S.w s(p.1, p.2) ≤ (TParam t : ℝ) ^ 2 * a)) := by
    change (takeUpTo S.w up c2).val = _
    rw [hwin_spec.1, hc2_eq, hup_eq, List.filter_filter]
    congr 1; funext p
    by_cases h1' : a ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2) <;>
      by_cases h2' : S.w s(p.1, p.2) ≤ (TParam t : ℝ) ^ 2 * a <;> simp [h1', h2']
  have hwin_nodup : (win.map fun p => s(p.1, p.2)).Nodup := by
    have hsub : win.Sublist sortedEdges := hwin_eq ▸ List.filter_sublist
    exact ((hperm_s.map _).nodup_iff.mpr S.edgeList_nodup).sublist (hsub.map _)
  have hwin_iff : ∀ e : Sym2 (Fin t),
      (∃ p ∈ win, s(p.1, p.2) = e) ↔
      e ∈ S.E ∧ a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a := by
    intro e; rw [hwin_eq, S.mem_E_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hp
      refine ⟨⟨p, hperm_s.subset hp.1, rfl⟩, ?_, hp.2.2⟩
      rw [div_le_iff₀ hT2_pos, mul_comm]; exact hp.2.1
    · rintro ⟨⟨p, hp, rfl⟩, hlo, hhi⟩
      refine ⟨p, ?_, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨hperm_s.symm.subset hp, ?_, hhi⟩
      rw [div_le_iff₀ hT2_pos, mul_comm] at hlo; exact hlo
  let qdComp := buildQuotientAt S a ha c1.1 huf_equiv win hwin_nodup hwin_iff
  let qd := qdComp.val
  have hinv_next : SweepInv S sortedEdges forestEdges anchors (k + 1) hk ⟨c1.1, c1.2, c2⟩ := by
    refine ⟨by simpa [a] using huf_sl, hc1.2.2.1, ?_, by simpa [a] using hc2_eq, hc2.2.1⟩
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    have h2 : (forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
          (fun e => (TParam t : ℝ) ^ 2 * S.w e < a) ∪ (c1.2.map fun p => s(p.1, p.2)).toFinset =
        (forestEdges.map fun p => s(p.1, p.2)).toFinset := by
      have hun := hc1.2.2.2.1
      ext e; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | hr)
        · exact h
        · have hmem : e ∈ Eprev ∪ (prev.state.remForest.map fun p => s(p.1, p.2)).toFinset := by
            rw [hun]; exact Finset.mem_union_right _ hr
          rwa [hprev.remF_union] at hmem
      · intro h
        by_cases hlt : (TParam t : ℝ) ^ 2 * S.w e < a
        · exact Or.inl ⟨h, hlt⟩
        · right
          have hmem : e ∈ Eprev ∪ (prev.state.remForest.map fun p => s(p.1, p.2)).toFinset := by
            rwa [hprev.remF_union]
          rw [hun] at hmem
          rcases Finset.mem_union.mp hmem with hf | hr
          · exfalso; have hlt' := (Finset.mem_filter.mp hf).2; rw [hT2_eq] at hlt'; exact hlt hlt'
          · exact hr
    simpa [a] using h2
  exact
    Comp.bind c1Comp fun _ =>
    Comp.bind c2Comp fun _ =>
    Comp.bind upComp fun _ =>
    Comp.bind winComp fun _ =>
    Comp.bind qdComp fun _ =>
      Comp.pure ⟨⟨fun b hb =>
          if hlt : b.val < k then prev.qds b hlt
          else
            have hq_eq : anchors[k]'(by omega) = anchors[b.val]'b.isLt := by
              congr 1; omega
            cast (by dsimp only [a]; rw [hq_eq]) qd,
        ⟨c1.1, c1.2, c2⟩⟩, hinv_next⟩

private theorem buildQuotientsStep_cost_le {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (sortedEdges : List (Fin t × Fin t))
    (hperm_s : sortedEdges.Perm S.edgeList)
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1])
    (forestEdges : List (Fin t × Fin t))
    (hf_light : ∀ (W : ℝ) (x y : Fin t),
      SubReachable (S.E.filter fun e => S.w e < W) x y ↔
      SubReachable ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter fun e => S.w e < W) x y)
    (k : ℕ) (hk : k + 1 ≤ anchors.length)
    (prev : SweepRes S anchors k)
    (hprev : SweepInv S sortedEdges forestEdges anchors k (by omega) prev.state) :
    let t2Exp := 2 * Nat.clog 2 (4 * t)
    let a := anchors[k]'(by omega)
    let res := buildQuotientsStep ht S sortedEdges hperm_s anchors hpos hstep forestEdges hf_light k hk prev hprev
    res.cost + 2 * slPotential res.val.1.state.uf +
      (t2Exp + 8) * res.val.1.state.remForest.length +
      (t2Exp + 1) * res.val.1.state.remSorted.length ≤
    2 * slPotential prev.state.uf +
      (t2Exp + 8) * prev.state.remForest.length +
      (t2Exp + 1) * prev.state.remSorted.length +
      (3 * t2Exp + 3) +
      21 * (S.E.filter fun e => a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a).card := by
  dsimp only
  set t2Exp := 2 * Nat.clog 2 (4 * t)
  set a := anchors[k]'(by omega)
  have hT2_eq : (2 : ℝ) ^ t2Exp = (TParam t : ℝ) ^ 2 := two_pow_two_clog_eq_TParam_sq t
  have hT2_pos : (0 : ℝ) < (TParam t : ℝ) ^ 2 := by
    have hT : 4 * t ≤ TParam t := TParam_ge
    have : (0 : ℝ) < (TParam t : ℝ) := by exact_mod_cast (show 0 < TParam t by omega)
    positivity
  have hprev_lt_a : ∀ (h0 : k ≠ 0), anchors[k - 1]'(by omega) ≤ a := by
    intro h0
    have hst := hstep (k - 1) (by omega)
    have hidx : (k - 1) + 1 = k := by omega
    have hT1 : (1 : ℝ) ≤ (TParam t : ℝ) := by
      have := TParam_ge (t := t); exact_mod_cast (show 1 ≤ TParam t by omega)
    have hap : 0 < anchors[k - 1]'(by omega) := hpos _ (List.getElem_mem (by omega))
    have hle1 : anchors[k - 1]'(by omega) ≤ (TParam t : ℝ) * anchors[k - 1]'(by omega) := by nlinarith
    have hle2 : (TParam t : ℝ) * anchors[k - 1]'(by omega) ≤ a := by simpa [a, hidx] using hst
    exact hle1.trans hle2
  let Eprev : Finset (Sym2 (Fin t)) :=
    if h0 : k = 0 then ∅
    else (forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
      (fun e => (TParam t : ℝ) ^ 2 * S.w e < anchors[k - 1]'(by omega))
  have hEprev_lt : ∀ e ∈ Eprev, (2 : ℝ) ^ t2Exp * S.w e < a := by
    intro e he; rw [hT2_eq]
    by_cases h0 : k = 0
    · simp [Eprev, h0] at he
    · simp only [Eprev, h0, ↓reduceDIte, Finset.mem_filter] at he
      exact lt_of_lt_of_le he.2 (hprev_lt_a h0)
  have hc1_all := contractBelow_spec S.w t2Exp a prev.state.remForest Eprev prev.state.uf
    hprev.sl hEprev_lt hprev.remF_sort
  have hc1 := hc1_all.2.2.2.2.2
  have hc2 := dropBelow_spec S.w t2Exp a prev.state.remSorted hprev.remS_sort
  set c1 := (contractBelow S.w t2Exp a prev.state.uf prev.state.remForest).val
  set c2 := (dropBelow S.w t2Exp a prev.state.remSorted).val
  set up := (Comp.doubleReal t2Exp a).val
  have hwin_sp := takeUpTo_spec S.w up c2 hc2.2.1
  set win := (takeUpTo S.w up c2).val
  have hup_eq : up = (TParam t : ℝ) ^ 2 * a := by
    change (Comp.doubleReal t2Exp a).val = _; rw [Comp.doubleReal_val, hT2_eq]
  have hc2_eq : c2 = sortedEdges.filter (fun p => decide (a ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2))) := by
    have h1 := hc2.1; rw [hprev.remS_eq] at h1
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte] at h1; rw [h1]; congr 1; funext p; simp [hT2_eq]
    · simp only [h0, ↓reduceDIte, List.filter_filter] at h1
      rw [h1]; congr 1; funext p; rw [hT2_eq]
      have hle := hprev_lt_a h0
      by_cases ha_le : a ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2)
      · have hp_le : anchors[k - 1]'(by omega) ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2) := hle.trans ha_le
        simp [ha_le, hp_le]
      · simp [ha_le]
  have hwin_eq : win = sortedEdges.filter (fun p =>
      decide (a ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2) ∧ S.w s(p.1, p.2) ≤ (TParam t : ℝ) ^ 2 * a)) := by
    have h1 := hwin_sp.1; rw [hc2_eq, hup_eq, List.filter_filter] at h1
    rw [h1]; congr 1; funext p
    by_cases h1' : a ≤ (TParam t : ℝ) ^ 2 * S.w s(p.1, p.2) <;>
      by_cases h2' : S.w s(p.1, p.2) ≤ (TParam t : ℝ) ^ 2 * a <;> simp [h1', h2']
  have hwin_nodup : (win.map fun p => s(p.1, p.2)).Nodup := by
    have hsub : win.Sublist sortedEdges := hwin_eq ▸ List.filter_sublist
    exact ((hperm_s.map _).nodup_iff.mpr S.edgeList_nodup).sublist (hsub.map _)
  have hwin_iff : ∀ e : Sym2 (Fin t),
      (∃ p ∈ win, s(p.1, p.2) = e) ↔
      e ∈ S.E ∧ a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a := by
    intro e; rw [hwin_eq, S.mem_E_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hp
      refine ⟨⟨p, hperm_s.subset hp.1, rfl⟩, ?_, hp.2.2⟩
      rw [div_le_iff₀ hT2_pos, mul_comm]; exact hp.2.1
    · rintro ⟨⟨p, hp, rfl⟩, hlo, hhi⟩
      refine ⟨p, ?_, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨hperm_s.symm.subset hp, ?_, hhi⟩
      rw [div_le_iff₀ hT2_pos, mul_comm] at hlo; exact hlo
  have huf_equiv : ∀ x y, c1.1.comp x = c1.1.comp y ↔
      SubReachable (S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2) x y := by
    intro x y
    have hfilt_F : (Eprev ∪ (prev.state.remForest.map fun p => s(p.1, p.2)).toFinset).filter
        (fun e => (2 : ℝ) ^ t2Exp * S.w e < a) =
        (forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
          (fun e => S.w e < a / (TParam t : ℝ) ^ 2) := by
      rw [hprev.remF_union]; ext e; simp only [Finset.mem_filter, and_congr_right_iff]
      intro _; rw [hT2_eq, lt_div_iff₀ hT2_pos, mul_comm]
    have hsl : SLInv ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter
        (fun e => S.w e < a / (TParam t : ℝ) ^ 2)) c1.1 := by
      rw [← hfilt_F]; exact hc1_all.1
    rw [hsl.equiv_reach, hf_light (a / (TParam t : ℝ) ^ 2) x y]
  have hwin_len_le : win.length ≤
      (S.E.filter fun e => a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a).card := by
    have hsub : (win.map fun p => s(p.1, p.2)).toFinset ⊆
        S.E.filter (fun e => a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a) := by
      intro e he; simp only [List.mem_toFinset, List.mem_map] at he
      exact Finset.mem_filter.mpr ((hwin_iff e).mp he)
    calc win.length = (win.map fun p => s(p.1, p.2)).length := (List.length_map _).symm
      _ = (win.map fun p => s(p.1, p.2)).toFinset.card := (List.toFinset_card_of_nodup hwin_nodup).symm
      _ ≤ _ := Finset.card_le_card hsub
  unfold buildQuotientsStep
  simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost, Comp.doubleReal_cost, add_zero]
  have hqd_cost := buildQuotientAt_cost_le S a (hpos a (List.getElem_mem (by omega))) c1.1
    huf_equiv win hwin_nodup hwin_iff
  have hwin_c := hwin_sp.2
  have hc2_c := hc2.2.2.2
  change ((contractBelow S.w t2Exp a prev.state.uf prev.state.remForest).cost +
    ((dropBelow S.w t2Exp a prev.state.remSorted).cost +
    (t2Exp + ((takeUpTo S.w up c2).cost +
    (buildQuotientAt S a (hpos a (List.getElem_mem (by omega))) c1.1 huf_equiv win hwin_nodup hwin_iff).cost)))) +
    2 * slPotential c1.1 + (t2Exp + 8) * c1.2.length + (t2Exp + 1) * c2.length ≤ _
  omega

/-- Sweep bands `0 .. k - 1` monotonically in `Comp`, building `QuotientData S anchors[b]` for
every `b < k` in amortized `O((t + |E(S)|) * log(t + 2))` total operations. -/
private noncomputable def buildQuotientsSweep {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (sortedEdges : List (Fin t × Fin t))
    (hperm_s : sortedEdges.Perm S.edgeList)
    (hsort_s : sortedEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)))
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1])
    (forestEdges : List (Fin t × Fin t))
    (hf_sort : forestEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)))
    (hf_light : ∀ (W : ℝ) (x y : Fin t),
      SubReachable (S.E.filter fun e => S.w e < W) x y ↔
      SubReachable ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter fun e => S.w e < W) x y) :
    ∀ (k : ℕ) (hk : k ≤ anchors.length),
      Comp { r : SweepRes S anchors k // SweepInv S sortedEdges forestEdges anchors k hk r.state }
  | 0, hk =>
    Comp.pure ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), ⟨slInit t, forestEdges, sortedEdges⟩⟩,
      ⟨by simp [slInit_inv], hf_sort, by simp, by simp, hsort_s⟩⟩
  | k + 1, hk =>
    Comp.bind (buildQuotientsSweep ht S sortedEdges hperm_s hsort_s anchors hpos hstep
      forestEdges hf_sort hf_light k (by omega)) fun prev =>
      buildQuotientsStep ht S sortedEdges hperm_s anchors hpos hstep forestEdges hf_light k hk prev.1 prev.2

private theorem buildQuotientsSweep_cost_le {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (sortedEdges : List (Fin t × Fin t))
    (hperm_s : sortedEdges.Perm S.edgeList)
    (hsort_s : sortedEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)))
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1])
    (forestEdges : List (Fin t × Fin t))
    (hf_sort : forestEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)))
    (hf_light : ∀ (W : ℝ) (x y : Fin t),
      SubReachable (S.E.filter fun e => S.w e < W) x y ↔
      SubReachable ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter fun e => S.w e < W) x y) :
    let t2Exp := 2 * Nat.clog 2 (4 * t)
    ∀ (k : ℕ) (hk : k ≤ anchors.length),
      let res := buildQuotientsSweep ht S sortedEdges hperm_s hsort_s anchors hpos hstep
        forestEdges hf_sort hf_light k hk
      res.cost + 2 * slPotential res.val.1.state.uf +
        (t2Exp + 8) * res.val.1.state.remForest.length +
        (t2Exp + 1) * res.val.1.state.remSorted.length ≤
      2 * slPotential (slInit t) +
        (t2Exp + 8) * forestEdges.length +
        (t2Exp + 1) * sortedEdges.length +
        k * (3 * t2Exp + 3) +
        21 * ∑ i : Fin anchors.length,
          if i.val < k then
            (S.E.filter fun e => anchors[i.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[i.val]).card
          else 0 := by
  dsimp only
  set t2Exp := 2 * Nat.clog 2 (4 * t)
  intro k
  induction k with
  | zero =>
    intro hk
    simp [buildQuotientsSweep]
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    set prevComp := buildQuotientsSweep ht S sortedEdges hperm_s hsort_s anchors hpos hstep
      forestEdges hf_sort hf_light k (by omega)
    have hst := buildQuotientsStep_cost_le ht S sortedEdges hperm_s anchors hpos hstep
      forestEdges hf_light k hk prevComp.val.1 prevComp.val.2
    have hsum_step :
        (∑ i : Fin anchors.length,
          if i.val < k + 1 then
            (S.E.filter fun e => anchors[i.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[i.val]).card
          else 0) =
        (∑ i : Fin anchors.length,
          if i.val < k then
            (S.E.filter fun e => anchors[i.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[i.val]).card
          else 0) +
        (S.E.filter fun e => anchors[k] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
          S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[k]).card := by
      have hsplit : ∀ i : Fin anchors.length,
          (if i.val < k + 1 then
            (S.E.filter fun e => anchors[i.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[i.val]).card
           else 0) =
          (if i.val < k then
            (S.E.filter fun e => anchors[i.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[i.val]).card
           else 0) +
          (if i = ⟨k, hk⟩ then
            (S.E.filter fun e => anchors[k] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[k]).card
           else 0) := by
        intro i
        by_cases hlt : i.val < k
        · have hne : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hlt1 : i.val < k + 1 := by omega
          simp [hlt, hne, hlt1]
        · by_cases heq : i = ⟨k, hk⟩
          · subst heq; simp
          · have hnot1 : ¬ i.val < k + 1 := by
              have : i.val ≠ k := fun h => heq (Fin.ext h)
              omega
            simp [hlt, heq, hnot1]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp
    unfold buildQuotientsSweep
    simp only [Comp.bind_val', Comp.bind_cost']
    rw [hsum_step, Nat.mul_add 21]
    have hmul : (k + 1) * (3 * (2 * Nat.clog 2 (4 * t)) + 3) =
        k * (3 * (2 * Nat.clog 2 (4 * t)) + 3) + (3 * (2 * Nat.clog 2 (4 * t)) + 3) := by ring
    dsimp only [t2Exp] at hih hst ⊢
    rw [hmul]
    dsimp only [prevComp] at hih hst
    omega

/-- Build all band quotients `qds : ∀ b : Fin anchors.length, QuotientData S anchors[b.val]`
in `≤ 150 * (t + S.E.card) * uParam t` operations. -/
noncomputable def buildAllQuotients {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (sortedEdges : List (Fin t × Fin t))
    (hperm_s : sortedEdges.Perm S.edgeList)
    (hsort_s : sortedEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)))
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1])
    (forestEdges : List (Fin t × Fin t))
    (hf_sort : forestEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)))
    (hf_light : ∀ (W : ℝ) (x y : Fin t),
      SubReachable (S.E.filter fun e => S.w e < W) x y ↔
      SubReachable ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter fun e => S.w e < W) x y) :
    Comp (∀ b : Fin anchors.length, QuotientData S anchors[b.val]) :=
  Comp.bind (buildQuotientsSweep ht S sortedEdges hperm_s hsort_s anchors hpos hstep
    forestEdges hf_sort hf_light anchors.length (le_refl _)) fun res =>
    Comp.pure (fun b => res.1.qds b b.isLt)

theorem buildAllQuotients_cost_le {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (sortedEdges : List (Fin t × Fin t))
    (hperm_s : sortedEdges.Perm S.edgeList)
    (hsort_s : sortedEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)))
    (anchors : List ℝ) (hlen_a : anchors.length ≤ S.E.card) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1])
    (forestEdges : List (Fin t × Fin t)) (hf_len : forestEdges.length ≤ t)
    (hf_sort : forestEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)))
    (hf_light : ∀ (W : ℝ) (x y : Fin t),
      SubReachable (S.E.filter fun e => S.w e < W) x y ↔
      SubReachable ((forestEdges.map fun p => s(p.1, p.2)).toFinset.filter fun e => S.w e < W) x y) :
    (buildAllQuotients ht S sortedEdges hperm_s hsort_s anchors hpos hstep
      forestEdges hf_sort hf_light).cost ≤ 150 * (t + S.E.card) * uParam t := by
  have hsw := buildQuotientsSweep_cost_le ht S sortedEdges hperm_s hsort_s anchors hpos hstep
    forestEdges hf_sort hf_light anchors.length (le_refl _)
  set t2Exp := 2 * Nat.clog 2 (4 * t)
  have ht2_le : t2Exp ≤ 4 * uParam t := two_clog_four_t_le ht
  have hu2 : 2 ≤ uParam t := uParam_ge_two ht
  have hpot : slPotential (slInit t) ≤ t * Nat.clog 2 (t + 1) := slPotential_le (slInit t)
  have hclog_le : Nat.clog 2 (t + 1) ≤ uParam t := Nat.clog_mono_right 2 (by omega)
  have hpot' : slPotential (slInit t) ≤ t * uParam t :=
    hpot.trans (Nat.mul_le_mul_left t hclog_le)
  have hlen_s : sortedEdges.length = S.E.card := by
    rw [hperm_s.length_eq, S.edgeList_length]
  have hT2 : (2 : ℝ) ≤ (TParam t : ℝ) := by
    have := TParam_ge (t := t); exact_mod_cast (show 2 ≤ TParam t by omega)
  have hsum_win : (∑ i : Fin anchors.length,
        if i.val < anchors.length then
          (S.E.filter fun e => anchors[i.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
            S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[i.val]).card
        else 0) ≤ 5 * S.E.card := by
    calc _ = ∑ i : Fin anchors.length,
            (S.E.filter fun e => anchors[i.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[i.val]).card := by
            refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
      _ = ∑ i : Fin anchors.length, ∑ e ∈ S.E,
            if anchors[i.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
               S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[i.val] then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ e ∈ S.E, ∑ i : Fin anchors.length,
            if anchors[i.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
               S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[i.val] then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ S.E, 5 := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            exact card_bands_containing_weight_le_five hT2 (S.w_pos e he) hpos hstep
      _ = 5 * S.E.card := by simp [mul_comm]
  unfold buildAllQuotients
  simp only [Comp.bind_cost', Comp.pure_cost, add_zero]
  have h1 : (t2Exp + 8) * forestEdges.length ≤ (8 * uParam t) * t :=
    Nat.mul_le_mul (by omega) hf_len
  have h2 : (t2Exp + 1) * sortedEdges.length ≤ (5 * uParam t) * S.E.card := by
    rw [hlen_s]; exact Nat.mul_le_mul (by omega) (le_refl _)
  have h3 : anchors.length * (3 * t2Exp + 3) ≤ S.E.card * (14 * uParam t) :=
    Nat.mul_le_mul hlen_a (by omega)
  have h4 : 21 * (5 * S.E.card) ≤ 53 * S.E.card * uParam t := by
    have : 105 * S.E.card ≤ 53 * S.E.card * 2 := by omega
    calc 21 * (5 * S.E.card) = 105 * S.E.card := by ring
      _ ≤ 53 * S.E.card * 2 := this
      _ ≤ 53 * S.E.card * uParam t := Nat.mul_le_mul_left _ hu2
  have h5 : 150 * (t + S.E.card) * uParam t = 150 * t * uParam t + 150 * S.E.card * uParam t := by ring
  have h6 : 2 * (t * uParam t) + 8 * uParam t * t ≤ 150 * t * uParam t := by nlinarith
  have h7 : 5 * uParam t * S.E.card + S.E.card * (14 * uParam t) + 53 * S.E.card * uParam t ≤
      150 * S.E.card * uParam t := by nlinarith
  omega

/-! ### 7B. Hierarchical Partition Tree Construction (`buildPartitionTree`) -/

/-- Lexicographic order on pairs `(a, b) : Fin v × Fin v`. -/
private def pairLexLe {v : ℕ} (p q : Fin v × Fin v) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

private theorem pairLexLe_trans {v : ℕ} {a b c : Fin v × Fin v}
    (h1 : pairLexLe a b) (h2 : pairLexLe b c) : pairLexLe a c := by
  rcases h1 with h1lt | ⟨h1eq, h1le⟩
  · rcases h2 with h2lt | ⟨h2eq, _⟩
    · exact Or.inl (lt_trans h1lt h2lt)
    · exact Or.inl (h2eq ▸ h1lt)
  · rcases h2 with h2lt | ⟨h2eq, h2le⟩
    · exact Or.inl (h1eq.symm ▸ h2lt)
    · exact Or.inr ⟨h1eq.trans h2eq, le_trans h1le h2le⟩

private theorem pairLexLe_antisymm {v : ℕ} {a b : Fin v × Fin v}
    (h1 : pairLexLe a b) (h2 : pairLexLe b a) : a = b := by
  rcases h1 with h1lt | ⟨h1eq, h1le⟩
  · rcases h2 with h2lt | ⟨h2eq, _⟩
    · exact absurd (lt_trans h1lt h2lt) (lt_irrefl _)
    · exact absurd h1lt (by rw [h2eq]; exact lt_irrefl _)
  · rcases h2 with h2lt | ⟨_, h2le⟩
    · exact absurd h2lt (by rw [h1eq]; exact lt_irrefl _)
    · exact Prod.ext h1eq (le_antisymm h1le h2le)

/-- Scan a lexicographically sorted list of vertices `Fin v`, assigning every contiguous run of
equal `(prevPart x, curCenter x)` pairs the run's head vertex `rep : Fin v` as its new part ID,
and recording `parentOf rep = prevPart rep`. -/
private def assignRunReps {v : ℕ} (prevPart curCenter : Fin v → Fin v) :
    List (Fin v) → Option (Fin v × Fin v × Fin v) → (Fin v → Fin v) → (Fin v → Fin v) →
      Comp ((Fin v → Fin v) × (Fin v → Fin v))
  | [], _, partMap, parMap => Comp.pure (partMap, parMap)
  | x :: rest, cur, partMap, parMap =>
    Comp.bind (Comp.emitN .arrayRead 2 ()) fun _ =>
      match cur with
      | some (rep, k1, k2) =>
        if k1 = prevPart x ∧ k2 = curCenter x then
          Comp.bind (Comp.emit .arrayWrite (Function.update partMap x rep)) fun pm' =>
            assignRunReps prevPart curCenter rest (some (rep, k1, k2)) pm' parMap
        else
          Comp.bind (Comp.emitN .arrayWrite 2
            (Function.update partMap x x, Function.update parMap x (prevPart x))) fun maps' =>
            assignRunReps prevPart curCenter rest (some (x, prevPart x, curCenter x)) maps'.1 maps'.2
      | none =>
        Comp.bind (Comp.emitN .arrayWrite 2
          (Function.update partMap x x, Function.update parMap x (prevPart x))) fun maps' =>
          assignRunReps prevPart curCenter rest (some (x, prevPart x, curCenter x)) maps'.1 maps'.2

private theorem assignRunReps_spec {v : ℕ} (prevPart curCenter : Fin v → Fin v) :
    let key : Fin v → Fin v × Fin v := fun x => (prevPart x, curCenter x)
    ∀ (xs : List (Fin v)) (cur : Option (Fin v × Fin v × Fin v))
      (partMap parMap : Fin v → Fin v) (seen : Finset (Fin v)),
      xs.Nodup →
      xs.Pairwise (fun a b => pairLexLe (key a) (key b)) →
      (∀ s ∈ seen, s ∉ xs) →
      (∀ s ∈ seen, ∀ y ∈ xs, pairLexLe (key s) (key y)) →
      (∀ s ∈ seen, partMap s ∈ seen ∧ key (partMap s) = key s ∧ parMap (partMap s) = prevPart s) →
      (∀ s1 ∈ seen, ∀ s2 ∈ seen, partMap s1 = partMap s2 ↔ key s1 = key s2) →
      (match cur with
        | none => seen = ∅
        | some (rep, k1, k2) =>
          rep ∈ seen ∧ key rep = (k1, k2) ∧ partMap rep = rep ∧ parMap rep = k1 ∧
          (∀ s ∈ seen, pairLexLe (key s) (k1, k2)) ∧
          ∀ s ∈ seen, key s = (k1, k2) → partMap s = rep) →
      let res := (assignRunReps prevPart curCenter xs cur partMap parMap).val
      (∀ s ∈ seen ∪ xs.toFinset, key (res.1 s) = key s ∧ res.2 (res.1 s) = prevPart s) ∧
      (∀ s1 ∈ seen ∪ xs.toFinset, ∀ s2 ∈ seen ∪ xs.toFinset, res.1 s1 = res.1 s2 ↔ key s1 = key s2) ∧
      (assignRunReps prevPart curCenter xs cur partMap parMap).cost ≤ 4 * xs.length := by
  dsimp only
  set key : Fin v → Fin v × Fin v := fun x => (prevPart x, curCenter x)
  intro xs
  induction xs with
  | nil =>
    intro cur partMap parMap seen _ _ _ _ hseen hbij _
    simp only [assignRunReps, Comp.pure_val, Comp.pure_cost, List.toFinset_nil, Finset.union_empty,
      List.length_nil, mul_zero]
    exact ⟨fun s hs => ⟨(hseen s hs).2.1, (hseen s hs).2.2⟩, hbij, le_refl 0⟩
  | cons x rest ih =>
    intro cur partMap parMap seen hnd hpair hdisj hord hseen hbij hcur
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not_rest, hrest_nd⟩ := hnd
    obtain ⟨hx_le_rest, hrest_pair⟩ := List.pairwise_cons.mp hpair
    have hx_not_seen : x ∉ seen := fun h => hdisj x h (List.mem_cons_self ..)
    have hunion_eq : seen ∪ (x :: rest).toFinset = insert x seen ∪ rest.toFinset := by
      ext z; simp [or_left_comm]
    have hdisj_next : ∀ s ∈ insert x seen, s ∉ rest := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hx_not_rest
      · exact fun hr => hdisj s hs' (List.mem_cons_of_mem _ hr)
    have hord_next : ∀ s ∈ insert x seen, ∀ y ∈ rest, pairLexLe (key s) (key y) := by
      intro s hs y hy
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hx_le_rest y hy
      · exact hord s hs' y (List.mem_cons_of_mem _ hy)
    -- Helper lemma for the "start new run at `x`" branch (when `∀ s ∈ seen, key s ≠ key x`).
    have hnewRun : (∀ s ∈ seen, key s ≠ key x) →
        let pm' := Function.update partMap x x
        let par' := Function.update parMap x (prevPart x)
        (∀ s ∈ insert x seen, pm' s ∈ insert x seen ∧ key (pm' s) = key s ∧ par' (pm' s) = prevPart s) ∧
        (∀ s1 ∈ insert x seen, ∀ s2 ∈ insert x seen, pm' s1 = pm' s2 ↔ key s1 = key s2) ∧
        (x ∈ insert x seen ∧ key x = (prevPart x, curCenter x) ∧ pm' x = x ∧ par' x = prevPart x ∧
          (∀ s ∈ insert x seen, pairLexLe (key s) (prevPart x, curCenter x)) ∧
          ∀ s ∈ insert x seen, key s = (prevPart x, curCenter x) → pm' s = x) := by
      intro hfresh
      refine ⟨fun s hs => ?_, fun s1 hs1 s2 hs2 => ?_,
        Finset.mem_insert_self x seen, rfl, by simp, by simp, fun s hs => ?_, fun s hs hks => ?_⟩
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp
        · have hsx : s ≠ x := fun h => hx_not_seen (h ▸ hs')
          have hp_mem : partMap s ∈ seen := (hseen s hs').1
          have hp_ne_x : partMap s ≠ x := fun h => hx_not_seen (h ▸ hp_mem)
          simp only [Function.update_of_ne hsx, Function.update_of_ne hp_ne_x]
          exact ⟨Finset.mem_insert_of_mem hp_mem, (hseen s hs').2.1, (hseen s hs').2.2⟩
      · rcases Finset.mem_insert.mp hs1 with h1 | hs1' <;>
          rcases Finset.mem_insert.mp hs2 with h2 | hs2'
        · rw [h1, h2]; simp
        · rw [h1]
          have hs2x : s2 ≠ x := fun h => hx_not_seen (h ▸ hs2')
          have hp2_ne : partMap s2 ≠ x := fun h => hx_not_seen (h ▸ (hseen s2 hs2').1)
          simp only [Function.update_self, Function.update_of_ne hs2x]
          exact ⟨fun h => absurd h.symm hp2_ne, fun h => absurd h.symm (hfresh s2 hs2')⟩
        · rw [h2]
          have hs1x : s1 ≠ x := fun h => hx_not_seen (h ▸ hs1')
          have hp1_ne : partMap s1 ≠ x := fun h => hx_not_seen (h ▸ (hseen s1 hs1').1)
          simp only [Function.update_self, Function.update_of_ne hs1x]
          exact ⟨fun h => absurd h hp1_ne, fun h => absurd h (hfresh s1 hs1')⟩
        · have hs1x : s1 ≠ x := fun h => hx_not_seen (h ▸ hs1')
          have hs2x : s2 ≠ x := fun h => hx_not_seen (h ▸ hs2')
          simp only [Function.update_of_ne hs1x, Function.update_of_ne hs2x]
          exact hbij s1 hs1' s2 hs2'
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact Or.inr ⟨rfl, le_refl _⟩
        · exact hord s hs' x (List.mem_cons_self ..)
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp
        · exact absurd hks (hfresh s hs')
    cases cur with
    | none =>
      unfold assignRunReps
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, List.length_cons]
      have hfresh : ∀ s ∈ seen, key s ≠ key x := by
        intro s hs; rw [hcur] at hs; simp at hs
      obtain ⟨h1, h2, h3⟩ := hnewRun hfresh
      have hih := ih (some (x, prevPart x, curCenter x)) (Function.update partMap x x)
        (Function.update parMap x (prevPart x)) (insert x seen) hrest_nd hrest_pair hdisj_next hord_next
        h1 h2 h3
      rw [hunion_eq]
      exact ⟨hih.1, hih.2.1, by have := hih.2.2; omega⟩
    | some triple =>
      rcases triple with ⟨rep, k1, k2⟩
      obtain ⟨hrep_seen, hrep_key, hrep_pm, hrep_par, hrep_max, hrep_all⟩ := hcur
      unfold assignRunReps
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, List.length_cons]
      by_cases hsame : k1 = prevPart x ∧ k2 = curCenter x
      · rw [if_pos hsame]
        simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        have hkx_eq : key x = (k1, k2) := Prod.ext hsame.1.symm hsame.2.symm
        have h1 : ∀ s ∈ insert x seen,
            Function.update partMap x rep s ∈ insert x seen ∧
            key (Function.update partMap x rep s) = key s ∧
            parMap (Function.update partMap x rep s) = prevPart s := by
          intro s hs
          rcases Finset.mem_insert.mp hs with hsx_eq | hs'
          · rw [hsx_eq]; simp only [Function.update_self]
            exact ⟨Finset.mem_insert_of_mem hrep_seen, hrep_key.trans hkx_eq.symm, hrep_par.trans hsame.1⟩
          · have hsx : s ≠ x := fun h => hx_not_seen (h ▸ hs')
            simp only [Function.update_of_ne hsx]
            exact ⟨Finset.mem_insert_of_mem (hseen s hs').1, (hseen s hs').2.1, (hseen s hs').2.2⟩
        have h2 : ∀ s1 ∈ insert x seen, ∀ s2 ∈ insert x seen,
            Function.update partMap x rep s1 = Function.update partMap x rep s2 ↔ key s1 = key s2 := by
          intro s1 hs1 s2 hs2
          rcases Finset.mem_insert.mp hs1 with h1' | hs1' <;>
            rcases Finset.mem_insert.mp hs2 with h2' | hs2'
          · rw [h1', h2']; simp
          · rw [h1']
            have hs2x : s2 ≠ x := fun h => hx_not_seen (h ▸ hs2')
            simp only [Function.update_self, Function.update_of_ne hs2x]
            constructor
            · intro h; rw [hkx_eq, ← hrep_key, h, (hseen s2 hs2').2.1]
            · intro h; exact (hrep_all s2 hs2' (h.symm.trans hkx_eq)).symm
          · rw [h2']
            have hs1x : s1 ≠ x := fun h => hx_not_seen (h ▸ hs1')
            simp only [Function.update_self, Function.update_of_ne hs1x]
            constructor
            · intro h; rw [hkx_eq, ← hrep_key, ← h, (hseen s1 hs1').2.1]
            · intro h; exact hrep_all s1 hs1' (h.trans hkx_eq)
          · have hs1x : s1 ≠ x := fun h => hx_not_seen (h ▸ hs1')
            have hs2x : s2 ≠ x := fun h => hx_not_seen (h ▸ hs2')
            simp only [Function.update_of_ne hs1x, Function.update_of_ne hs2x]
            exact hbij s1 hs1' s2 hs2'
        have h3 : rep ∈ insert x seen ∧ key rep = (k1, k2) ∧
            Function.update partMap x rep rep = rep ∧ parMap rep = k1 ∧
            (∀ s ∈ insert x seen, pairLexLe (key s) (k1, k2)) ∧
            ∀ s ∈ insert x seen, key s = (k1, k2) → Function.update partMap x rep s = rep := by
          have hrx : rep ≠ x := fun h => hx_not_seen (h ▸ hrep_seen)
          refine ⟨Finset.mem_insert_of_mem hrep_seen, hrep_key, by simp [Function.update_of_ne hrx, hrep_pm],
            hrep_par, fun s hs => ?_, fun s hs hks => ?_⟩
          · rcases Finset.mem_insert.mp hs with hsx_eq | hs'
            · rw [hsx_eq, hkx_eq]; exact Or.inr ⟨rfl, le_refl _⟩
            · exact hrep_max s hs'
          · rcases Finset.mem_insert.mp hs with hsx_eq | hs'
            · rw [hsx_eq]; simp
            · have hsx : s ≠ x := fun h => hx_not_seen (h ▸ hs')
              simp only [Function.update_of_ne hsx]; exact hrep_all s hs' hks
        have hih := ih (some (rep, k1, k2)) (Function.update partMap x rep) parMap
          (insert x seen) hrest_nd hrest_pair hdisj_next hord_next h1 h2 h3
        rw [hunion_eq]
        exact ⟨hih.1, hih.2.1, by have := hih.2.2; omega⟩
      · rw [if_neg hsame]
        simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
        have hkx_ne : key x ≠ (k1, k2) := by
          intro h; apply hsame
          exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
        have hfresh : ∀ s ∈ seen, key s ≠ key x := by
          intro s hs hks
          have hle1 : pairLexLe (key x) (k1, k2) := hks ▸ hrep_max s hs
          have hle2 : pairLexLe (k1, k2) (key x) := hrep_key ▸ hord rep hrep_seen x (List.mem_cons_self ..)
          exact hkx_ne (pairLexLe_antisymm hle1 hle2)
        obtain ⟨h1, h2, h3⟩ := hnewRun hfresh
        have hih := ih (some (x, prevPart x, curCenter x)) (Function.update partMap x x)
          (Function.update parMap x (prevPart x)) (insert x seen) hrest_nd hrest_pair hdisj_next hord_next
          h1 h2 h3
        rw [hunion_eq]
        exact ⟨hih.1, hih.2.1, by have := hih.2.2; omega⟩

/-- Refine partition IDs `prevPart : Fin v → Fin v` by `curCenter : Fin v → Fin v` in `O(v)`
operations via two stable `countingSort` passes plus a linear run-representative scan. -/
private def refineLevel (v : ℕ) (prevPart curCenter : Fin v → Fin v) :
    Comp ((Fin v → Fin v) × (Fin v → Fin v)) :=
  Comp.bind (countingSort v curCenter (List.finRange v)) fun xs1 =>
  Comp.bind (countingSort v prevPart xs1) fun xs2 =>
    assignRunReps prevPart curCenter xs2 none id id

private theorem refineLevel_spec (v : ℕ) (prevPart curCenter : Fin v → Fin v) :
    let res := (refineLevel v prevPart curCenter).val
    (∀ x : Fin v, res.2 (res.1 x) = prevPart x) ∧
    (∀ x y : Fin v, res.1 x = res.1 y ↔ prevPart x = prevPart y ∧ curCenter x = curCenter y) ∧
    (refineLevel v prevPart curCenter).cost ≤ 32 * v := by
  set xs1 := (countingSort v curCenter (List.finRange v)).val
  set xs2 := (countingSort v prevPart xs1).val
  have hperm1 : xs1.Perm (List.finRange v) := countingSort_perm v curCenter (List.finRange v)
  have hperm2 : xs2.Perm xs1 := countingSort_perm v prevPart xs1
  have hperm : xs2.Perm (List.finRange v) := hperm2.trans hperm1
  have hnd : xs2.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange v)
  have hlen1 : xs1.length = v := by rw [hperm1.length_eq, List.length_finRange]
  have hlen2 : xs2.length = v := by rw [hperm.length_eq, List.length_finRange]
  have hsort1 : xs1.Pairwise (fun a b => curCenter a ≤ curCenter b) :=
    countingSort_sorted v curCenter (List.finRange v)
  have hsort2 : xs2.Pairwise (fun a b => prevPart a ≤ prevPart b) :=
    countingSort_sorted v prevPart xs1
  -- Combine `hsort2` and stability of `countingSort` to get lexicographic `Pairwise`.
  have hpair_lex : xs2.Pairwise (fun a b => pairLexLe (prevPart a, curCenter a) (prevPart b, curCenter b)) := by
    have hfilt_pair : ∀ j : Fin v, (xs2.filter fun x => decide (prevPart x = j)).Pairwise
        (fun a b => curCenter a ≤ curCenter b) := by
      intro j
      rw [countingSort_stable v prevPart xs1 j]
      exact hsort1.filter _
    -- Prove from `hsort2` + `hfilt_pair` by `List.pairwise_iff_getElem`!
    rw [List.pairwise_iff_getElem] at hsort2 ⊢
    intro i j hi hj hij
    have hle := hsort2 i j hi hj hij
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      -- Map indices `i < j` into `xs2.filter (prevPart · = prevPart xs2[i])`!
      set p := prevPart xs2[i]
      have hfp := hfilt_pair p
      -- Use a quick list lemma: if `a` appears before `b` in `l` and both satisfy `P`, then `a` precedes `b` in `l.filter P`.
      have hfilter_order : ∀ {α : Type} (l : List α) (P : α → Bool) (R : α → α → Prop),
          (l.filter P).Pairwise R →
          ∀ (i1 i2 : ℕ) (h1 : i1 < l.length) (h2 : i2 < l.length),
            i1 < i2 → P l[i1] = true → P l[i2] = true → R l[i1] l[i2] := by
        intro α l P R
        induction l with
        | nil => intro _ _ _ h1; simp at h1
        | cons hd tl ihl =>
          intro hpw i1 i2 h1 h2 hlt hp1 hp2
          cases i1 with
          | zero =>
            cases i2 with
            | zero => omega
            | succ j2 =>
              simp only [List.getElem_cons_zero] at hp1 ⊢
              simp only [List.getElem_cons_succ] at hp2 ⊢
              rw [List.filter_cons, if_pos hp1, List.pairwise_cons] at hpw
              exact hpw.1 _ (List.mem_filter.mpr ⟨List.getElem_mem (by simp at h2; omega), hp2⟩)
          | succ j1 =>
            cases i2 with
            | zero => omega
            | succ j2 =>
              simp only [List.getElem_cons_succ] at hp1 hp2 ⊢
              have hpw' : (tl.filter P).Pairwise R := by
                rw [List.filter_cons] at hpw
                split_ifs at hpw
                · exact (List.pairwise_cons.mp hpw).2
                · exact hpw
              exact ihl hpw' j1 j2 (by simp at h1; omega) (by simp at h2; omega) (by omega) hp1 hp2
      exact hfilter_order xs2 (fun x => decide (prevPart x = p)) (fun a b => curCenter a ≤ curCenter b)
        hfp i j hi hj hij (by simp [p]) (by simp [p, heq])
  have hrun := assignRunReps_spec prevPart curCenter xs2 none id id ∅ hnd hpair_lex
    (by simp) (by simp) (by simp) (by simp) rfl
  have huniv : (∅ : Finset (Fin v)) ∪ xs2.toFinset = Finset.univ := by
    ext x; simp only [Finset.empty_union, List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hperm.symm.subset (List.mem_finRange x)
  unfold refineLevel
  simp only [Comp.bind_val', Comp.bind_cost']
  refine ⟨fun x => (hrun.1 x (huniv ▸ Finset.mem_univ x)).2,
    fun x y => by
      have h := hrun.2.1 x (huniv ▸ Finset.mem_univ x) y (huniv ▸ Finset.mem_univ y)
      simpa [Prod.mk.injEq] using h, ?_⟩
  have hc1 := countingSort_cost_le v curCenter (List.finRange v)
  have hc2 := countingSort_cost_le v prevPart xs1
  have hc3 := hrun.2.2
  rw [List.length_finRange] at hc1
  rw [hlen1] at hc2
  rw [hlen2] at hc3
  change (countingSort v curCenter (List.finRange v)).cost +
    ((countingSort v prevPart xs1).cost + (assignRunReps prevPart curCenter xs2 none id id).cost) ≤ 32 * v
  omega

/-- Top-down refinement loop over `d = 0 .. k - 1` (for `k ≤ L`, `0 < L`), producing
`partIds : ∀ d < k, Fin v → Fin v` and `parIds : ∀ d < k, Fin v → Fin v`. -/
private structure LevelData (v k : ℕ) where
  partId : Fin k → Fin v → Fin v
  parId : Fin k → Fin v → Fin v

private def buildLevelsAux (v L : ℕ) (hL : 0 < L) (centers : Fin L → Fin v → Fin v) :
    ∀ (k : ℕ), 0 < k → k ≤ L → Comp (LevelData v k)
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, _ =>
    Comp.emitN .arrayWrite v
      ⟨fun _ => centers ⟨L - 1, by omega⟩, fun _ => id⟩
  | k + 2, _, hk =>
    Comp.bind (buildLevelsAux v L hL centers (k + 1) (Nat.succ_pos k) (by omega)) fun prev =>
    Comp.bind (refineLevel v (prev.partId ⟨k, Nat.lt_succ_self k⟩)
        (centers ⟨L - 1 - (k + 1), by omega⟩)) fun ref =>
      Comp.pure
        ⟨fun d => if hd : d.val < k + 1 then prev.partId ⟨d.val, hd⟩ else ref.1,
         fun d => if hd : d.val < k + 1 then prev.parId ⟨d.val, hd⟩ else ref.2⟩

private theorem buildLevelsAux_spec (v L : ℕ) (hL : 0 < L) (centers : Fin L → Fin v → Fin v) :
    ∀ (k : ℕ) (hk0 : 0 < k) (hkL : k ≤ L),
      let res := (buildLevelsAux v L hL centers k hk0 hkL).val
      (∀ (d : Fin k) (x y : Fin v),
        res.partId d x = res.partId d y ↔
          ∀ (r : ℕ) (hr : r ≤ d.val),
            centers ⟨L - 1 - r, by omega⟩ x = centers ⟨L - 1 - r, by omega⟩ y) ∧
      (∀ (d : ℕ) (hd : d + 1 < k) (x : Fin v),
        res.parId ⟨d + 1, hd⟩ (res.partId ⟨d + 1, hd⟩ x) = res.partId ⟨d, by omega⟩ x) ∧
      (buildLevelsAux v L hL centers k hk0 hkL).cost ≤ 32 * k * v := by
  intro k
  induction k with
  | zero => intro hk0; exact absurd hk0 (Nat.lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero =>
      intro hk0 hkL
      simp only [buildLevelsAux, Comp.emitN_val, Comp.emitN_cost]
      refine ⟨fun d x y => ?_, fun d hd => by omega, by omega⟩
      have hd0 : d.val = 0 := by omega
      constructor
      · intro h r hr
        have hr0 : r = 0 := by omega
        subst hr0; simpa using h
      · intro h; simpa using h 0 (Nat.zero_le _)
    | succ k =>
      intro hk0 hkL
      have hih := ih (Nat.succ_pos k) (by omega)
      set prev := (buildLevelsAux v L hL centers (k + 1) (Nat.succ_pos k) (by omega)).val
      have href := refineLevel_spec v (prev.partId ⟨k, Nat.lt_succ_self k⟩)
        (centers ⟨L - 1 - (k + 1), by omega⟩)
      unfold buildLevelsAux
      simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost, add_zero]
      refine ⟨fun d x y => ?_, fun d hd x => ?_, ?_⟩
      · by_cases hlt : d.val < k + 1
        · simp only [hlt, ↓reduceDIte]
          exact hih.1 ⟨d.val, hlt⟩ x y
        · have hdeq : d.val = k + 1 := by omega
          simp only [hlt, ↓reduceDIte]
          rw [href.2.1 x y, hih.1 ⟨k, Nat.lt_succ_self k⟩ x y]
          constructor
          · rintro ⟨hprev, hcur⟩ r hr
            have hr_le : r ≤ k + 1 := by omega
            rcases Nat.lt_or_eq_of_le hr_le with hrlt | rfl
            · exact hprev r (by dsimp; omega)
            · exact hcur
          · intro hall
            have h1 : ∀ (r : ℕ) (hr : r ≤ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).val),
                centers ⟨L - 1 - r, by omega⟩ x = centers ⟨L - 1 - r, by omega⟩ y :=
              fun r hr => hall r (by dsimp at hr; omega)
            have h2 := hall (k + 1) (by omega)
            exact ⟨h1, h2⟩
      · by_cases hlt : d + 1 < k + 1
        · simp only [hlt, ↓reduceDIte]
          have hlt0 : d < k + 1 := by omega
          simp only [hlt0, ↓reduceDIte]
          exact hih.2.1 d hlt x
        · have hdeq : d = k := by omega
          have hnot : ¬ (d + 1 < k + 1) := hlt
          have hlt0 : d < k + 1 := by omega
          simp only [hnot, hlt0, ↓reduceDIte]
          have hfin : (⟨d, hlt0⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hdeq
          rw [hfin]
          exact href.1 x
      · have hc1 := hih.2.2
        have hc2 := href.2.2
        have hmul : 32 * (k + 1 + 1) * v = 32 * (k + 1) * v + 32 * v := by ring
        change (buildLevelsAux v L hL centers (k + 1) (Nat.succ_pos k) (by omega)).cost +
          (refineLevel v (prev.partId ⟨k, Nat.lt_succ_self k⟩)
            (centers ⟨L - 1 - (k + 1), by omega⟩)).cost ≤ _
        omega

/-- Build the `L` scale bounds `4 * (2 ^ s * a) + a` for `s = 0 .. L - 1` in `O(L^2)` ops. -/
private noncomputable def computeScaleBounds (a : ℝ) :
    ∀ (k : ℕ), Comp (Fin k → ℝ)
  | 0 => Comp.pure (fun i => Fin.elim0 i)
  | k + 1 =>
    Comp.bind (computeScaleBounds a k) fun prev =>
    Comp.bind (Comp.doubleReal (k + 2) a) fun fourDelta =>
    Comp.bind (Comp.realAdd fourDelta a) fun bound =>
      Comp.pure (fun i => if hi : i.val < k then prev ⟨i.val, hi⟩ else bound)

private theorem computeScaleBounds_spec (a : ℝ) :
    ∀ k : ℕ,
      (∀ s : Fin k, (computeScaleBounds a k).val s = 4 * ((2 : ℝ) ^ s.val * a) + a) ∧
      (computeScaleBounds a k).cost ≤ k * (k + 3) := by
  intro k
  induction k with
  | zero => simp [computeScaleBounds]
  | succ k ih =>
    unfold computeScaleBounds
    simp only [Comp.bind_val', Comp.bind_cost', Comp.doubleReal_val, Comp.doubleReal_cost,
      Comp.realAdd_val, Comp.realAdd_cost, Comp.pure_val, Comp.pure_cost, add_zero]
    refine ⟨fun s => ?_, ?_⟩
    · by_cases hs : s.val < k
      · simp only [hs, ↓reduceDIte]; exact ih.1 ⟨s.val, hs⟩
      · have hseq : s.val = k := by omega
        simp only [hs, ↓reduceDIte, hseq]
        rw [pow_add]; norm_num; ring
    · have := ih.2
      have hmul : (k + 1) * (k + 1 + 3) = k * (k + 3) + (2 * k + 4) := by ring
      omega

private theorem sub_one_sub_lt {L x : ℕ} (hL : 0 < L) : L - 1 - x < L := by
  have := Nat.sub_le (L - 1) x; omega

private theorem mul_add_lt_succ_mul {L v x : ℕ} (hx : x < v) : L * v + x < (L + 1) * v := by
  rw [add_mul, one_mul]; omega

/-- Build the `RootedForest ((L + 1) * v)` and `L * v`-entry bound table for a quotient on `v`
vertices, `L > 0` scales, anchor `a`, and center assignments `centers : Fin L → Fin v → Fin v`. -/
private noncomputable def buildPartitionTree (v L : ℕ) (hL : 0 < L) (a : ℝ)
    (centers : Fin L → Fin v → Fin v) :
    Comp (RootedForest ((L + 1) * v) × List ℝ) :=
  let lvlComp := buildLevelsAux v L hL centers L hL (le_refl L)
  let lvls := lvlComp.val
  let bndComp := computeScaleBounds a L
  let bnds := bndComp.val
  let F : RootedForest ((L + 1) * v) :=
    if hv : v = 0 then
      { parent := fun z => absurd z.isLt (by simp [hv])
        depth := fun _ => 0
        depth_root := fun _ _ => rfl
        depth_parent := fun z => absurd z.isLt (by simp [hv]) }
    else
      have hv_pos : 0 < v := Nat.pos_of_ne_zero hv
      { parent := fun z =>
          let d := z.val / v
          let r := z.val % v
          have hr : r < v := Nat.mod_lt _ hv_pos
          if hd0 : d = 0 then none
          else if hdL : d < L then
            let p := lvls.parId ⟨d, hdL⟩ ⟨r, hr⟩
            some ⟨(d - 1) * v + p.val, by
              have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
              have h1 : (d - 1) * v + p.val < d * v := by
                have := p.isLt
                have hdm : d * v = (d - 1) * v + v := by
                  conv_lhs => rw [show d = (d - 1) + 1 by omega, add_mul, one_mul]
                omega
              have h2 : d * v ≤ (L + 1) * v := Nat.mul_le_mul_right v (by omega)
              omega⟩
          else
            let p := lvls.partId ⟨L - 1, by omega⟩ ⟨r, hr⟩
            some ⟨(L - 1) * v + p.val, by
              have h1 : (L - 1) * v + p.val < L * v := by
                have := p.isLt
                have hLm : L * v = (L - 1) * v + v := by
                  conv_lhs => rw [show L = (L - 1) + 1 by omega, add_mul, one_mul]
                omega
              have h2 : L * v ≤ (L + 1) * v := Nat.mul_le_mul_right v (by omega)
              omega⟩
        depth := fun z => z.val / v
        depth_root := fun z hz => by
          dsimp only at hz
          by_cases hd0 : z.val / v = 0
          · exact hd0
          · simp only [hd0, ↓reduceDIte] at hz
            split_ifs at hz <;> cases hz
        depth_parent := fun z p hp => by
          dsimp only at hp
          by_cases hd0 : z.val / v = 0
          · simp [hd0] at hp
          · simp only [hd0, ↓reduceDIte] at hp
            by_cases hdL : z.val / v < L
            · simp only [hdL, ↓reduceDIte, Option.some.injEq] at hp
              have hd1 : 1 ≤ z.val / v := Nat.pos_of_ne_zero hd0
              have hdiv : p.val / v = z.val / v - 1 := by
                rw [← hp]
                dsimp only
                rw [mul_comm _ v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt (lvls.parId _ _).isLt, add_zero]
              omega
            · simp only [hdL, ↓reduceDIte, Option.some.injEq] at hp
              have hd_eq : z.val / v = L := by
                have hlt : z.val / v < L + 1 := (Nat.div_lt_iff_lt_mul hv_pos).mpr z.isLt
                omega
              have hdiv : p.val / v = L - 1 := by
                rw [← hp]
                dsimp only
                rw [mul_comm _ v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt (lvls.partId _ _).isLt, add_zero]
              omega }
  let tbl : List ℝ :=
    (List.finRange (L * v)).map fun (idx : Fin (L * v)) =>
      if hv : v = 0 then 0
      else bnds ⟨L - 1 - idx.val / v, sub_one_sub_lt hL⟩
  Comp.bind lvlComp fun _ =>
  Comp.bind bndComp fun _ =>
  Comp.bind (Comp.emitN .arrayWrite ((L + 1) * v) F) fun F' =>
  Comp.bind (Comp.emitN .arrayWrite (L * v) tbl) fun tbl' =>
    Comp.pure (F', tbl')

private theorem buildPartitionTree_spec (v L : ℕ) (hL : 0 < L) (a : ℝ)
    (centers : Fin L → Fin v → Fin v) :
    let res := (buildPartitionTree v L hL a centers).val
    let F := res.1
    let tbl := res.2
    tbl.length = L * v ∧
    (∀ idx : Fin (L * v),
      tbl[idx.val]'(by rw [show tbl.length = L * v from by simp [tbl, res, buildPartitionTree]]; exact idx.isLt) =
        4 * ((2 : ℝ) ^ (L - 1 - idx.val / v) * a) + a) ∧
    (∀ (x y : Fin v), x ≠ y → centers ⟨L - 1, by omega⟩ x = centers ⟨L - 1, by omega⟩ y →
      ∃ node : Fin ((L + 1) * v),
        F.lca ⟨L * v + x.val, mul_add_lt_succ_mul x.isLt⟩
              ⟨L * v + y.val, mul_add_lt_succ_mul y.isLt⟩ = some node ∧
        node.val < L * v ∧
        let s := L - 1 - node.val / v
        centers ⟨s, sub_one_sub_lt hL⟩ x = centers ⟨s, sub_one_sub_lt hL⟩ y ∧
        (0 < s → centers ⟨s - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (sub_one_sub_lt hL)⟩ x ≠
                 centers ⟨s - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (sub_one_sub_lt hL)⟩ y)) ∧
    (buildPartitionTree v L hL a centers).cost ≤ 35 * L * v + L * (L + 3) + v := by
  have hlvls := buildLevelsAux_spec v L hL centers L hL (le_refl L)
  have hbnds := computeScaleBounds_spec a L
  set lvls := (buildLevelsAux v L hL centers L hL (le_refl L)).val
  set bnds := (computeScaleBounds a L).val
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [buildPartitionTree]
  · intro idx
    have hv_ne : v ≠ 0 := by intro h0; have := idx.isLt; simp [h0] at this
    simp only [buildPartitionTree, Comp.bind_val', Comp.emitN_val, Comp.pure_val,
      List.getElem_map, List.getElem_finRange, hv_ne, ↓reduceDIte]
    exact hbnds.1 ⟨L - 1 - idx.val / v, sub_one_sub_lt hL⟩
  · intro x y hxy htop_eq
    have hv_pos : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    have hv_ne : v ≠ 0 := Nat.ne_of_gt hv_pos
    set F := (buildPartitionTree v L hL a centers).val.1
    have hF_depth : ∀ z : Fin ((L + 1) * v), F.depth z = z.val / v := by
      intro z; simp [F, buildPartitionTree, hv_ne]
    have hanc : ∀ (z : Fin v) (d : ℕ) (hd : d < L),
        F.ancestorAt ⟨L * v + z.val, mul_add_lt_succ_mul z.isLt⟩ d =
          ⟨d * v + (lvls.partId ⟨d, hd⟩ z).val, by
            have := (lvls.partId ⟨d, hd⟩ z).isLt
            have h1 : d * v + (lvls.partId ⟨d, hd⟩ z).val < (d + 1) * v := by rw [add_mul, one_mul]; omega
            have h2 : (d + 1) * v ≤ (L + 1) * v := Nat.mul_le_mul_right v (by omega)
            omega⟩ := by
      intro z d hd
      suffices hdown : ∀ (gap : ℕ) (hgap : gap < L),
          F.ancestorUp ⟨L * v + z.val, mul_add_lt_succ_mul z.isLt⟩ (gap + 1) =
            ⟨(L - 1 - gap) * v + (lvls.partId ⟨L - 1 - gap, by omega⟩ z).val, by
              have := (lvls.partId ⟨L - 1 - gap, by omega⟩ z).isLt
              have h1 : (L - 1 - gap) * v + (lvls.partId ⟨L - 1 - gap, by omega⟩ z).val < (L - gap) * v := by
                have hLm : (L - gap) * v = (L - 1 - gap) * v + v := by
                  conv_lhs => rw [show L - gap = (L - 1 - gap) + 1 by omega, add_mul, one_mul]
                omega
              have h2 : (L - gap) * v ≤ (L + 1) * v := Nat.mul_le_mul_right v (by omega)
              omega⟩ by
        unfold RootedForest.ancestorAt
        have hdz : F.depth ⟨L * v + z.val, mul_add_lt_succ_mul z.isLt⟩ = L := by
          rw [hF_depth]; dsimp only
          rw [mul_comm L v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt z.isLt, add_zero]
        rw [hdz]
        have hgap_eq : L - d = (L - 1 - d) + 1 := by omega
        rw [hgap_eq]
        have hres := hdown (L - 1 - d) (by omega)
        have hsub : L - 1 - (L - 1 - d) = d := by omega
        ext; simpa [hsub] using congrArg Fin.val hres
      intro gap
      induction gap with
      | zero =>
        intro _
        rw [RootedForest.ancestorUp]
        have hpar_leaf : F.parent ⟨L * v + z.val, mul_add_lt_succ_mul z.isLt⟩ =
            some ⟨(L - 1) * v + (lvls.partId ⟨L - 1, by omega⟩ z).val, by
              have := (lvls.partId ⟨L - 1, by omega⟩ z).isLt
              have h1 : (L - 1) * v + (lvls.partId ⟨L - 1, by omega⟩ z).val < L * v := by
                have hLm : L * v = (L - 1) * v + v := by
                  conv_lhs => rw [show L = (L - 1) + 1 by omega, add_mul, one_mul]
                omega
              have h2 : L * v ≤ (L + 1) * v := Nat.mul_le_mul_right v (by omega)
              omega⟩ := by
          have hdiv : (L * v + z.val) / v = L := by
            rw [mul_comm L v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt z.isLt, add_zero]
          have hmod : (L * v + z.val) % v = z.val := by
            rw [mul_comm L v, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
          have hL0 : L ≠ 0 := by omega
          have hnotL : ¬ (L < L) := Nat.lt_irrefl L
          simp only [F, buildPartitionTree, Comp.bind_val', Comp.emitN_val, Comp.pure_val,
            hv_ne, ↓reduceDIte, hdiv, hL0, hnotL]
          congr 1; ext; dsimp only
          have hz_fin : (⟨(L * v + z.val) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) = z := Fin.ext hmod
          rw [hz_fin]
        rw [hpar_leaf]; rfl
      | succ g ihg =>
        intro hg
        rw [show g + 1 + 1 = (g + 1) + 1 from rfl, ← RootedForest.ancestorUp_add]
        rw [ihg (by omega)]
        set dcur := L - 1 - g
        set curId := lvls.partId ⟨dcur, by omega⟩ z
        have hdcur_pos : dcur ≠ 0 := by omega
        have hdcur_lt : dcur < L := by omega
        have hpar_int : F.parent ⟨dcur * v + curId.val, by
            have := curId.isLt
            have h1 : dcur * v + curId.val < (dcur + 1) * v := by rw [add_mul, one_mul]; omega
            have h2 : (dcur + 1) * v ≤ (L + 1) * v := Nat.mul_le_mul_right v (by omega)
            omega⟩ =
          some ⟨(dcur - 1) * v + (lvls.partId ⟨dcur - 1, by omega⟩ z).val, by
            have := (lvls.partId ⟨dcur - 1, by omega⟩ z).isLt
            have h1 : (dcur - 1) * v + (lvls.partId ⟨dcur - 1, by omega⟩ z).val < dcur * v := by
              have hdm : dcur * v = (dcur - 1) * v + v := by
                conv_lhs => rw [show dcur = (dcur - 1) + 1 by omega, add_mul, one_mul]
              omega
            have h2 : dcur * v ≤ (L + 1) * v := Nat.mul_le_mul_right v (by omega)
            omega⟩ := by
          have hdiv : (dcur * v + curId.val) / v = dcur := by
            rw [mul_comm dcur v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt curId.isLt, add_zero]
          have hmod : (dcur * v + curId.val) % v = curId.val := by
            rw [mul_comm dcur v, Nat.mul_add_mod, Nat.mod_eq_of_lt curId.isLt]
          simp only [F, buildPartitionTree, Comp.bind_val', Comp.emitN_val, Comp.pure_val,
            hv_ne, ↓reduceDIte, hdiv, hdcur_pos, hdcur_lt]
          congr 1; ext; dsimp only
          have hcur_fin : (⟨(dcur * v + curId.val) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) = curId :=
            Fin.ext hmod
          rw [hcur_fin]
          have hpar_eq := hlvls.2.1 (dcur - 1) (by omega) z
          have hsub1 : dcur - 1 + 1 = dcur := by omega
          have hpar_eq' : lvls.parId ⟨dcur, hdcur_lt⟩ (lvls.partId ⟨dcur, hdcur_lt⟩ z) =
              lvls.partId ⟨dcur - 1, by omega⟩ z := by
            simpa [hsub1] using hpar_eq
          rw [hpar_eq']
        rw [RootedForest.ancestorUp, hpar_int]
        rfl
    set lx : Fin ((L + 1) * v) := ⟨L * v + x.val, mul_add_lt_succ_mul x.isLt⟩
    set ly : Fin ((L + 1) * v) := ⟨L * v + y.val, mul_add_lt_succ_mul y.isLt⟩
    have hdx : F.depth lx = L := by
      rw [hF_depth]; dsimp only [lx]; rw [mul_comm L v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt x.isLt, add_zero]
    have hdy : F.depth ly = L := by
      rw [hF_depth]; dsimp only [ly]; rw [mul_comm L v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt y.isLt, add_zero]
    have hsame : F.sameComponent lx ly := by
      unfold RootedForest.sameComponent RootedForest.rootOf
      rw [hanc x 0 hL, hanc y 0 hL]
      have hp0 : lvls.partId ⟨0, hL⟩ x = lvls.partId ⟨0, hL⟩ y := by
        rw [hlvls.1 ⟨0, hL⟩ x y]
        intro r hr
        have hr0 : r = 0 := by dsimp at hr; omega
        subst hr0; exact htop_eq
      congr 1; simp [hp0]
    have hlca_ne : F.lca lx ly ≠ none := by
      rw [ne_eq, F.lca_eq_none_iff]; exact not_not.mpr hsame
    obtain ⟨node, hnode⟩ := Option.ne_none_iff_exists'.mp hlca_ne
    have hnode_common := F.lca_is_common_ancestor hnode
    have hnode_anc_x : F.IsAncestor node lx := hnode_common.1
    have hnode_anc_y : F.IsAncestor node ly := hnode_common.2
    have hnode_max : ∀ w, F.IsAncestor w lx → F.IsAncestor w ly → F.depth w ≤ F.depth node :=
      fun w hx hy => F.lca_greatest_depth hnode w hx hy
    have hnode_ne_lx : node ≠ lx := by
      intro h; rw [h] at hnode_anc_y
      have hly : F.ancestorAt ly (F.depth lx) = lx := hnode_anc_y.2
      have hdeq : F.depth lx = F.depth ly := hdx.trans hdy.symm
      rw [hdeq, F.ancestorAt_depth] at hly
      have := congrArg Fin.val hly
      dsimp only [lx, ly] at this
      exact hxy (Fin.ext (by omega))
    have hd_lt_L : node.val / v < L := by
      have hle : F.depth node ≤ F.depth lx := hnode_anc_x.1
      rw [hF_depth, hdx] at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have h1 : F.ancestorAt lx (F.depth node) = node := hnode_anc_x.2
        have hdeq : F.depth node = F.depth lx := by rw [hF_depth, heq, hdx]
        rw [hdeq, F.ancestorAt_depth] at h1
        exact hnode_ne_lx h1.symm
    have hnode_lt : node.val < L * v := (Nat.div_lt_iff_lt_mul hv_pos).mp hd_lt_L
    set d := node.val / v
    have hanc_x_eq : F.ancestorAt lx d = node := by
      have := hnode_anc_x.2; rwa [hF_depth node] at this
    have hanc_y_eq : F.ancestorAt ly d = node := by
      have := hnode_anc_y.2; rwa [hF_depth node] at this
    have hpart_d_eq : lvls.partId ⟨d, hd_lt_L⟩ x = lvls.partId ⟨d, hd_lt_L⟩ y := by
      have h1 : F.ancestorAt lx d = F.ancestorAt ly d := hanc_x_eq.trans hanc_y_eq.symm
      rw [hanc x d hd_lt_L, hanc y d hd_lt_L] at h1
      have hval := congrArg Fin.val h1
      dsimp only at hval
      exact Fin.ext (by omega)
    have hall_le_d : ∀ r (hr : r ≤ d),
        centers ⟨L - 1 - r, by omega⟩ x = centers ⟨L - 1 - r, by omega⟩ y :=
      (hlvls.1 ⟨d, hd_lt_L⟩ x y).mp hpart_d_eq
    refine ⟨node, hnode, hnode_lt, hall_le_d d (le_refl d), fun hs_pos => ?_⟩
    intro hsame_next
    have hd1_lt : d + 1 < L := by omega
    have hpart_d1_eq : lvls.partId ⟨d + 1, hd1_lt⟩ x = lvls.partId ⟨d + 1, hd1_lt⟩ y := by
      rw [hlvls.1 ⟨d + 1, hd1_lt⟩ x y]
      intro r hr
      have hr' : r ≤ d + 1 := hr
      rcases Nat.lt_or_eq_of_le hr' with hrlt | rfl
      · exact hall_le_d r (by omega)
      · have heq_idx : (⟨L - 1 - (d + 1), sub_one_sub_lt hL⟩ : Fin L) =
            ⟨L - 1 - d - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (sub_one_sub_lt hL)⟩ := by
          ext; dsimp; omega
        rw [heq_idx]; exact hsame_next
    have hanc_d1_eq : F.ancestorAt lx (d + 1) = F.ancestorAt ly (d + 1) := by
      rw [hanc x (d + 1) hd1_lt, hanc y (d + 1) hd1_lt]
      exact Fin.ext (by dsimp only; rw [hpart_d1_eq])
    set w := F.ancestorAt lx (d + 1)
    have hwx : F.IsAncestor w lx := F.isAncestor_ancestorAt (by rw [hdx]; omega)
    have hwy : F.IsAncestor w ly := by rw [hanc_d1_eq]; exact F.isAncestor_ancestorAt (by rw [hdy]; omega)
    have hdw_le := hnode_max w hwx hwy
    have hdw : F.depth w = d + 1 := by
      dsimp only [w]; rw [F.depth_ancestorAt (by rw [hdx]; omega)]
    rw [hdw, hF_depth] at hdw_le
    omega
  · unfold buildPartitionTree
    simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
    have hc1 := hlvls.2.2
    have hc2 := hbnds.2
    have hmul : (L + 1) * v = L * v + v := by ring
    have hmul2 : 35 * L * v = 32 * L * v + L * v + L * v + L * v := by ring
    omega

/-! ### 7C. Sampling All Scales for One Band and Linearity of Expectation -/

/-- Sample center assignment at a single scale `r : Fin (ellParam t + 1)` on pre-scaled graph
`Qscaled` (scaled by `H = HParam t`) for anchor `a > 0`. -/
private noncomputable def sampleOneScale (t : ℕ) (Qscaled : Multigraph) (a : ℝ) (ha : 0 < a)
    (r : Fin (ellParam t + 1)) : LVComp (Fin Qscaled.n → Fin Qscaled.n) :=
  LVComp.seq (LVComp.ofComp (Comp.doubleReal r.val a)) fun delta =>
  LVComp.seq (uniformFinLV (HParam t) (HParam_pos t)) fun j =>
  LVComp.seq (LVComp.ofComp (scaleNatReal (HParam t + j.val) delta)) fun Rscaled =>
    have hRnn : 0 ≤ (HParam t + j.val : ℕ) * ((2 : ℝ) ^ r.val * a) := by positivity
    if hR : 0 ≤ Rscaled then
      assignCentersScale Qscaled Rscaled hR
    else
      assignCentersScale Qscaled 0 (le_refl 0)

private theorem sampleOneScale_spec {t : ℕ} (ht : 2 ≤ t) (Q : Multigraph) (hn : Q.n ≤ t)
    (a : ℝ) (ha : 0 < a) (r : Fin (ellParam t + 1)) :
    let hExp := Nat.clog 2 ((16 * t) ^ 5)
    let Qs := scaleGraphPow2Val Q hExp
    let Δ := (2 : ℝ) ^ r.val * a
    valPMF (sampleOneScale t Qs a ha r) =
      (LVComp.uniformFinPMF (HParam t) (HParam_pos t)).bind (fun j =>
        LVComp.pmfMap (fun π => firstCoveringCenter Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π)
          (uniformPermPMF Q.n)) ∧
    LVComp.expectedCost (sampleOneScale t Qs a ha r) ≤
      (400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2)) + 200 * (uParam t : ENNReal) := by
  dsimp only
  set hExp := Nat.clog 2 ((16 * t) ^ 5)
  set Qs := scaleGraphPow2Val Q hExp
  set Δ := (2 : ℝ) ^ r.val * a
  have hH_eq : (2 : ℝ) ^ hExp = (HParam t : ℝ) := by unfold HParam hExp; push_cast; rfl
  have hH_pos : (0 : ℝ) < (HParam t : ℝ) := by exact_mod_cast (HParam_pos t)
  have hΔ_pos : 0 < Δ := by positivity
  have hR_eq : ∀ j : Fin (HParam t),
      ((HParam t + j.val : ℕ) : ℝ) * Δ =
        (HParam t : ℝ) * (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) := by
    intro j; push_cast; field_simp
  have hR_nn : ∀ j : Fin (HParam t), 0 ≤ ((HParam t + j.val : ℕ) : ℝ) * Δ := fun _ => by positivity
  have hfirst_eq : ∀ (j : Fin (HParam t)) (π : Equiv.Perm (Fin Q.n)),
      firstCoveringCenter Qs.dist (((HParam t + j.val : ℕ) : ℝ) * Δ) π =
        firstCoveringCenter Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π := by
    intro j π
    rw [hR_eq j]
    have hsc := firstCoveringCenter_scaleGraph Q ((2 : ℝ) ^ hExp) (by positivity)
      (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π
    simpa only [Qs, scaleGraphPow2Val, hH_eq] using hsc
  constructor
  · unfold sampleOneScale
    rw [valPMF_seq, valPMF_ofComp, Comp.doubleReal_val, PMF.pure_bind]
    rw [valPMF_seq, valPMF_uniformFinLV]
    congr 1; funext j
    rw [valPMF_seq, valPMF_ofComp, scaleNatReal_val, PMF.pure_bind]
    have hnn : 0 ≤ ((HParam t + j.val : ℕ) : ℝ) * Δ := hR_nn j
    rw [dif_pos hnn, valPMF_assignCentersScale]
    dsimp only [LVComp.pmfMap]
    congr 1; funext π
    congr 1
    exact hfirst_eq j π
  · unfold sampleOneScale
    rw [seq_expectedCost_exact, valPMF_ofComp, Comp.doubleReal_val, tsum_eq_single Δ (by
      intro b hb; rw [PMF.pure_apply, if_neg hb, zero_mul])]
    rw [PMF.pure_apply_self, one_mul]
    rw [seq_expectedCost_exact, valPMF_uniformFinLV]
    have hc_dbl : LVComp.expectedCost (LVComp.ofComp (Comp.doubleReal r.val a)) = (r.val : ENNReal) := by
      simp [LVComp.expectedCost, LVComp.ofComp, Comp.doubleReal_cost]
    have hc_uf : LVComp.expectedCost (uniformFinLV (HParam t) (HParam_pos t)) ≤ 4 :=
      uniformFinLV_expectedCost_le (HParam t) (HParam_pos t)
    have hr_le : r.val ≤ 7 * uParam t := by
      have := ellParam_add_one_le ht; omega
    have hu2 : 2 ≤ uParam t := uParam_ge_two ht
    have hH_le_pow : HParam t < 2 * (16 * t) ^ 5 := by
      have hpos : 1 < (16 * t) ^ 5 := by
        have : 32 ≤ 16 * t := by omega
        nlinarith [Nat.pow_le_pow_left this 5]
      have hclog_pos : 0 < hExp := Nat.clog_pos (by norm_num) hpos
      have hlt : 2 ^ (hExp - 1) < (16 * t) ^ 5 :=
        (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
      have hpow : HParam t = 2 * 2 ^ (hExp - 1) := by
        change 2 ^ hExp = 2 * 2 ^ (hExp - 1)
        conv_lhs => rw [show hExp = (hExp - 1) + 1 by omega, pow_succ]
        ring
      omega
    have hlog_Hj : ∀ j : Fin (HParam t), Nat.clog 2 (HParam t + j.val + 1) ≤ 30 * uParam t := by
      intro j
      have hpow_u : t + 2 ≤ 2 ^ uParam t := Nat.le_pow_clog (by norm_num) (t + 2)
      have h16t : 16 * t ≤ 2 ^ (uParam t + 4) := by rw [pow_add]; norm_num; omega
      have h5 : (16 * t) ^ 5 ≤ 2 ^ (5 * uParam t + 20) := by
        calc (16 * t) ^ 5 ≤ (2 ^ (uParam t + 4)) ^ 5 := Nat.pow_le_pow_left h16t 5
          _ = 2 ^ (5 * uParam t + 20) := by rw [← pow_mul]; ring_nf
      have hbound : HParam t + j.val + 1 ≤ 2 ^ (5 * uParam t + 23) := by
        have hpow23 : 2 ^ (5 * uParam t + 23) = 8 * 2 ^ (5 * uParam t + 20) := by
          rw [pow_add]; norm_num; ring
        have hj := j.isLt
        omega
      have hc := Nat.clog_le_of_le_pow hbound
      omega
    have hinner_le : ∀ j : Fin (HParam t),
        LVComp.expectedCost (LVComp.seq (LVComp.ofComp (scaleNatReal (HParam t + j.val) Δ)) fun Rscaled =>
          if hR : 0 ≤ Rscaled then assignCentersScale Qs Rscaled hR
          else assignCentersScale Qs 0 (le_refl 0)) ≤
        400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 185 * (uParam t : ENNReal) := by
      intro j
      rw [seq_expectedCost_exact, valPMF_ofComp, scaleNatReal_val, tsum_eq_single (((HParam t + j.val : ℕ) : ℝ) * Δ) (by
        intro b hb; rw [PMF.pure_apply, if_neg hb, zero_mul])]
      rw [PMF.pure_apply_self, one_mul, dif_pos (hR_nn j)]
      have hsc_c : LVComp.expectedCost (LVComp.ofComp (scaleNatReal (HParam t + j.val) Δ)) ≤
          185 * (uParam t : ENNReal) := by
        have h1 : LVComp.expectedCost (LVComp.ofComp (scaleNatReal (HParam t + j.val) Δ)) =
            ((scaleNatReal (HParam t + j.val) Δ).cost : ENNReal) := by
          simp [LVComp.expectedCost, LVComp.ofComp]
        rw [h1]
        have h2 := scaleNatReal_cost_le (HParam t + j.val) Δ
        have h3 := hlog_Hj j
        have h4 : (scaleNatReal (HParam t + j.val) Δ).cost ≤ 185 * uParam t := by omega
        exact_mod_cast h4
      have hrec := (lem_record_min ht Qs hn (((HParam t + j.val : ℕ) : ℝ) * Δ) (hR_nn j)).2
      rw [add_comm]
      exact add_le_add hrec hsc_c
    have htsum_j :
        (∑' j : Fin (HParam t), LVComp.uniformFinPMF (HParam t) (HParam_pos t) j *
          LVComp.expectedCost (LVComp.seq (LVComp.ofComp (scaleNatReal (HParam t + j.val) Δ)) fun Rscaled =>
            if hR : 0 ≤ Rscaled then assignCentersScale Qs Rscaled hR
            else assignCentersScale Qs 0 (le_refl 0))) ≤
        400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 185 * (uParam t : ENNReal) := by
      calc _ ≤ ∑' j : Fin (HParam t), LVComp.uniformFinPMF (HParam t) (HParam_pos t) j *
              (400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 185 * (uParam t : ENNReal)) :=
            ENNReal.tsum_le_tsum fun j => mul_le_mul_of_nonneg_left (hinner_le j) zero_le
        _ = (∑' j : Fin (HParam t), LVComp.uniformFinPMF (HParam t) (HParam_pos t) j) * _ :=
            ENNReal.tsum_mul_right
        _ = 1 * _ := by rw [PMF.tsum_coe]
        _ = _ := one_mul _
    rw [hc_dbl]
    have hrem : (r.val : ENNReal) + (4 + 185 * (uParam t : ENNReal)) ≤ 200 * (uParam t : ENNReal) := by
      have h1 : r.val + 4 + 185 * uParam t ≤ 200 * uParam t := by omega
      have h2 : ((r.val + 4 + 185 * uParam t : ℕ) : ENNReal) ≤ ((200 * uParam t : ℕ) : ENNReal) :=
        Nat.cast_le.mpr h1
      simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using h2
    calc (r.val : ENNReal) +
          (LVComp.expectedCost (uniformFinLV (HParam t) (HParam_pos t)) +
            ∑' j, LVComp.uniformFinPMF (HParam t) (HParam_pos t) j * _)
        ≤ (r.val : ENNReal) +
          (4 + (400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 185 * (uParam t : ENNReal))) :=
          add_le_add le_rfl (add_le_add hc_uf htsum_j)
      _ = 400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) +
          ((r.val : ENNReal) + (4 + 185 * (uParam t : ENNReal))) := by ring
      _ ≤ 400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 200 * (uParam t : ENNReal) :=
          add_le_add le_rfl hrem

/-- Support characterization for `LVComp.seq` and `LVComp.ofComp`. -/
private theorem mem_support_ofComp_iff {α : Type} (c0 c : Comp α) :
    c ∈ (LVComp.ofComp c0).support ↔ c = c0 := by
  unfold LVComp.ofComp; rw [PMF.mem_support_pure_iff]

private theorem mem_support_seq_iff {α β : Type} (p : LVComp α) (f : α → LVComp β) (c : Comp β) :
    c ∈ (LVComp.seq p f).support ↔
      ∃ c1 ∈ p.support, ∃ c2 ∈ (f c1.val).support, c = Comp.bind c1 (fun _ => c2) := by
  unfold LVComp.seq
  rw [PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨c1, hc1, hc2⟩
    rw [LVComp.mem_support_pmfMap_iff] at hc2
    obtain ⟨c2, hc2s, rfl⟩ := hc2
    exact ⟨c1, hc1, c2, hc2s, rfl⟩
  · rintro ⟨c1, hc1, c2, hc2, rfl⟩
    refine ⟨c1, hc1, ?_⟩
    rw [LVComp.mem_support_pmfMap_iff]
    exact ⟨c2, hc2, rfl⟩

/-- Sample center assignments across the first `k ≤ ellParam t + 1` scales independently. -/
private noncomputable def sampleScalesAux (t : ℕ) (Qscaled : Multigraph) (a : ℝ) (ha : 0 < a) :
    ∀ (k : ℕ), k ≤ ellParam t + 1 → LVComp (Fin k → Fin Qscaled.n → Fin Qscaled.n)
  | 0, _ => LVComp.ofComp (Comp.pure fun i => Fin.elim0 i)
  | k + 1, hk =>
    LVComp.seq (sampleScalesAux t Qscaled a ha k (by omega)) fun prev =>
    LVComp.seq (sampleOneScale t Qscaled a ha ⟨k, hk⟩) fun cur =>
      LVComp.ofComp (Comp.pure fun r =>
        if hr : r.val < k then prev ⟨r.val, hr⟩ else cur)

/-- Linearity of expectation over independently sampled scales, plus expected cost bound. -/
private theorem sampleScalesAux_spec {t : ℕ} (ht : 2 ≤ t) (Q : Multigraph) (hn : Q.n ≤ t)
    (a : ℝ) (ha : 0 < a) :
    let hExp := Nat.clog 2 ((16 * t) ^ 5)
    let Qs := scaleGraphPow2Val Q hExp
    ∀ (k : ℕ) (hk : k ≤ ellParam t + 1),
      (∀ c ∈ (sampleScalesAux t Qs a ha k hk).support, ∀ r : Fin k,
        ∃ (j : Fin (HParam t)) (π : Equiv.Perm (Fin Q.n)),
          c.val r = firstCoveringCenter Q.dist
            (((2 : ℝ) ^ r.val * a) * (1 + (j.val : ℝ) / (HParam t : ℝ))) π) ∧
      (∀ (f : Fin k → (Fin Q.n → Fin Q.n) → ENNReal),
        (∑' c, sampleScalesAux t Qs a ha k hk c * (∑ r : Fin k, f r (c.val r))) =
        ∑ r : Fin k, ∑' cs, sampleOneScale t Qs a ha ⟨r.val, by omega⟩ cs * f r cs.val) ∧
      LVComp.expectedCost (sampleScalesAux t Qs a ha k hk) ≤
        (k : ENNReal) * (400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) +
          200 * (uParam t : ENNReal)) := by
  dsimp only
  set hExp := Nat.clog 2 ((16 * t) ^ 5)
  set Qs := scaleGraphPow2Val Q hExp
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun _ _ r => Fin.elim0 r, fun f => by simp [sampleScalesAux], by
      simp [sampleScalesAux, LVComp.expectedCost, LVComp.ofComp]⟩
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hone := sampleOneScale_spec ht Q hn a ha ⟨k, hk⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c hc r
      unfold sampleScalesAux at hc
      rw [mem_support_seq_iff] at hc
      obtain ⟨c1, hc1, c2, hc2, rfl⟩ := hc
      rw [mem_support_seq_iff] at hc2
      obtain ⟨c3, hc3, c4, hc4, rfl⟩ := hc2
      rw [mem_support_ofComp_iff] at hc4
      subst hc4
      simp only [Comp.bind_val', Comp.pure_val]
      by_cases hr : r.val < k
      · simp only [hr, ↓reduceDIte]
        exact hih.1 c1 hc1 ⟨r.val, hr⟩
      · have hreq : r.val = k := by omega
        simp only [hr, ↓reduceDIte, hreq]
        have hv_mem : c3.val ∈ (valPMF (sampleOneScale t Qs a ha ⟨k, hk⟩)).support := by
          unfold valPMF
          rw [LVComp.mem_support_pmfMap_iff]
          exact ⟨c3, hc3, rfl⟩
        rw [hone.1, PMF.mem_support_bind_iff] at hv_mem
        obtain ⟨j, _, hj⟩ := hv_mem
        rw [LVComp.mem_support_pmfMap_iff] at hj
        obtain ⟨π, _, hπ⟩ := hj
        exact ⟨j, π, by simpa using hπ.symm⟩
    · intro f
      rw [tsum_valPMF_mul (sampleScalesAux t Qs a ha (k + 1) hk) (fun v => ∑ r : Fin (k + 1), f r (v r))]
      unfold sampleScalesAux
      rw [valPMF_seq]
      simp_rw [valPMF_seq, valPMF_ofComp, Comp.pure_val]
      have hbind_sum : ∀ {α β : Type} (p : PMF α) (q : α → PMF β) (g : β → ENNReal),
          (∑' b : β, (p.bind q) b * g b) = ∑' a : α, p a * ∑' b : β, q a b * g b := by
        intro α β p q g
        simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]
        congr 1; funext a
        simp_rw [mul_assoc, ENNReal.tsum_mul_left]
      rw [hbind_sum]
      have hstep : ∀ prev : Fin k → Fin Qs.n → Fin Qs.n,
          (∑' v : Fin (k + 1) → Fin Qs.n → Fin Qs.n,
            ((valPMF (sampleOneScale t Qs a ha ⟨k, hk⟩)).bind fun cur =>
              PMF.pure (fun r : Fin (k + 1) => if hr : r.val < k then prev ⟨r.val, hr⟩ else cur)) v *
            ∑ r : Fin (k + 1), f r (v r)) =
          (∑ r : Fin k, f ⟨r.val, by omega⟩ (prev r)) +
          ∑' cur : Fin Qs.n → Fin Qs.n, valPMF (sampleOneScale t Qs a ha ⟨k, hk⟩) cur *
            f ⟨k, Nat.lt_succ_self k⟩ cur := by
        intro prev
        rw [hbind_sum]
        have hcur : ∀ cur : Fin Qs.n → Fin Qs.n,
            (∑' v, PMF.pure (fun r : Fin (k + 1) => if hr : r.val < k then prev ⟨r.val, hr⟩ else cur) v *
              ∑ r : Fin (k + 1), f r (v r)) =
            (∑ r : Fin k, f ⟨r.val, by omega⟩ (prev r)) + f ⟨k, Nat.lt_succ_self k⟩ cur := by
          intro cur
          rw [tsum_eq_single (fun r : Fin (k + 1) => if hr : r.val < k then prev ⟨r.val, hr⟩ else cur) (by
            intro v hv; rw [PMF.pure_apply, if_neg hv, zero_mul])]
          rw [PMF.pure_apply_self, one_mul, Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Fin.castSucc, Fin.castAdd, Fin.val_castLE, r.isLt, ↓reduceDIte]
            congr 1
          · simp [Fin.last]
        simp_rw [hcur, mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      simp_rw [hstep, mul_add]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [← tsum_valPMF_mul (sampleScalesAux t Qs a ha k (by omega)) (fun prev => ∑ r : Fin k, f ⟨r.val, by omega⟩ (prev r)),
          ← tsum_valPMF_mul (sampleOneScale t Qs a ha ⟨k, hk⟩) (fun cur => f ⟨k, Nat.lt_succ_self k⟩ cur),
          hih.2.1 (fun r => f ⟨r.val, by omega⟩)]
      rw [Fin.sum_univ_castSucc]
      rfl
    · unfold sampleScalesAux
      rw [seq_expectedCost_exact]
      have hinner : ∀ prev : Fin k → Fin Q.n → Fin Q.n,
          LVComp.expectedCost (LVComp.seq (sampleOneScale t Qs a ha ⟨k, hk⟩) fun cur =>
            LVComp.ofComp (Comp.pure fun r : Fin (k + 1) => if hr : r.val < k then prev ⟨r.val, hr⟩ else cur)) ≤
          400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 200 * (uParam t : ENNReal) := by
        intro prev
        rw [seq_expectedCost_exact]
        have hz : ∀ cur : Fin Q.n → Fin Q.n, LVComp.expectedCost (LVComp.ofComp (Comp.pure fun r : Fin (k + 1) =>
            if hr : r.val < k then prev ⟨r.val, hr⟩ else cur)) = 0 := by
          intro _; simp [LVComp.expectedCost, LVComp.ofComp]
        simp_rw [hz, mul_zero, tsum_zero, add_zero]
        exact hone.2
      calc _ ≤ LVComp.expectedCost (sampleScalesAux t Qs a ha k (by omega)) +
              ∑' prev, valPMF (sampleScalesAux t Qs a ha k (by omega)) prev *
                (400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 200 * (uParam t : ENNReal)) :=
            add_le_add le_rfl (ENNReal.tsum_le_tsum fun prev => mul_le_mul_of_nonneg_left (hinner prev) zero_le)
        _ = LVComp.expectedCost (sampleScalesAux t Qs a ha k (by omega)) +
              (400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 200 * (uParam t : ENNReal)) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ (k : ENNReal) * (400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 200 * (uParam t : ENNReal)) +
              (400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 200 * (uParam t : ENNReal)) :=
            add_le_add hih.2.2 le_rfl
        _ = ((k + 1 : ℕ) : ENNReal) * _ := by push_cast; ring

/-- Data produced for a single band `b`: its partition forest, LCA query index, and `L * v`
upper-bound table. -/
private structure BandIndex (v L : ℕ) where
  forest : RootedForest ((L + 1) * v)
  tq : TreeQueryIndex forest
  table : List ℝ
  table_len : table.length = L * v

/-- Build the randomized FRT partition tree & LCA index for a single band quotient `qd`. -/
private noncomputable def buildBandIndex {t : ℕ} (S : SampleGraph t) (a : ℝ) (ha : 0 < a)
    (qd : QuotientData S a) : LVComp (BandIndex qd.Q.n (ellParam t + 1)) :=
  let hExp := Nat.clog 2 ((16 * t) ^ 5)
  let scComp := scaleGraphPow2 qd.Q hExp
  let Qs := scaleGraphPow2Val qd.Q hExp
  LVComp.seq (LVComp.ofComp scComp) fun _ =>
  LVComp.seq (sampleScalesAux t Qs a ha (ellParam t + 1) (le_refl _)) fun centers =>
    let ptComp := buildPartitionTree qd.Q.n (ellParam t + 1) (Nat.succ_pos _) a centers
    let F := ptComp.val.1
    let tbl := ptComp.val.2
    have hlen : tbl.length = (ellParam t + 1) * qd.Q.n := by
      simp [tbl, ptComp, buildPartitionTree]
    LVComp.ofComp (
      Comp.bind ptComp fun _ =>
      Comp.bind (buildTreeQueries F) fun tq =>
        Comp.pure ⟨F, tq, tbl, hlen⟩)

/-- Top-scale guarantee: for any connected pair `x', y'` in a band quotient `qd : QuotientData S a`,
their distance is `< 2^(ellParam t) * a`, so every center in their connected component covers both
at scale `ellParam t`, hence `firstCoveringCenter` agrees on `x'` and `y'`! -/
private theorem top_scale_same_center {t : ℕ} (ht : 2 ≤ t) {S : SampleGraph t} {a : ℝ} (ha : 0 < a)
    (qd : QuotientData S a) {x' y' : Fin qd.Q.n} (hreach : qd.Q.Reachable x' y')
    (j : Fin (HParam t)) (π : Equiv.Perm (Fin qd.Q.n)) :
    let R := ((2 : ℝ) ^ ellParam t * a) * (1 + (j.val : ℝ) / (HParam t : ℝ))
    firstCoveringCenter qd.Q.dist R π x' = firstCoveringCenter qd.Q.dist R π y' := by
  intro R
  have hH_pos : (0 : ℝ) < (HParam t : ℝ) := by exact_mod_cast (HParam_pos t)
  have hR_ge : (t : ℝ) * (TParam t : ℝ) ^ 2 * a ≤ R := by
    have hpow : (t : ℝ) * (TParam t : ℝ) ^ 2 ≤ (2 : ℝ) ^ ellParam t := by
      exact_mod_cast ellParam_ge_pow t
    have h1 : (t : ℝ) * (TParam t : ℝ) ^ 2 * a ≤ (2 : ℝ) ^ ellParam t * a :=
      mul_le_mul_of_nonneg_right hpow ha.le
    have h2 : (2 : ℝ) ^ ellParam t * a ≤ R := by
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) / (HParam t : ℝ) := by positivity
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ellParam t := pow_pos (by norm_num : (0 : ℝ) < 2) (ellParam t)
      have hpa_pos : 0 ≤ (2 : ℝ) ^ ellParam t * a := mul_nonneg hpow_pos.le ha.le
      dsimp only [R]; nlinarith
    exact h1.trans h2
  -- Any two reachable vertices in `qd.Q` have distance `≤ t * T^2 * a ≤ R`!
  have hdist_le_R : ∀ u w : Fin qd.Q.n, qd.Q.Reachable u w → qd.Q.dist u w ≤ (R : WithTop ℝ) := by
    intro u w hr
    obtain ⟨d, hd, _, ⟨p, hp⟩, _⟩ := qd.Q.dist_eq_coe_of_reachable hr
    -- Use `p.toPath`? Or `p.edges < qd.Q.n` via simple cycle deletion!
    -- Even simpler: prove by induction on `p.edges` that any walk has a walk of `≤ qd.Q.n` edges and `≤ p.len`!
    -- Wait: `Graph.lean` ALREADY has `dist_eq_coe_of_reachable` returning a geodesic of `< G.n` edges?
    -- Let's check: any simple walk has `edges < qd.Q.n ≤ t`, and every edge of `qd.Q` has weight `≤ T^2 * a`!
    have hsimple : ∃ q : qd.Q.Walk u w, q.edges ≤ qd.Q.n := by
      -- Prove for every reachable pair by well-founded induction on minimal edge count!
      have hmin : ∃ k : ℕ, ∃ q : qd.Q.Walk u w, q.edges = k := ⟨p.edges, p, rfl⟩
      let k := Nat.find hmin
      obtain ⟨q, hq⟩ := Nat.find_spec hmin
      refine ⟨q, ?_⟩
      by_contra hgt; push Not at hgt
      -- `q.support` has length `q.edges + 1 > qd.Q.n`, so by pigeonhole it has a repeated vertex!
      have hnot_nd : ¬ q.support.Nodup := by
        intro hnd
        have hlen : q.support.length ≤ Fintype.card (Fin qd.Q.n) := hnd.length_le_card
        rw [Multigraph.Walk.support_length, Fintype.card_fin] at hlen
        omega
      -- Remove the cycle between the repeated vertex to get a strictly shorter walk (contradicting minimality of `k`)!
      have hcut : ∀ {a b : Fin qd.Q.n} (w0 : qd.Q.Walk a b), ¬ w0.support.Nodup →
          ∃ w1 : qd.Q.Walk a b, w1.edges < w0.edges := by
        intro a b w0
        induction w0 with
        | nil z => intro h; exact absurd (List.nodup_singleton z) h
        | @cons a m b e hs rest ihr =>
          intro hnot
          simp only [Multigraph.Walk.support, List.nodup_cons] at hnot
          push Not at hnot
          by_cases ha_mem : a ∈ rest.support
          · -- Take suffix of `rest` starting from `a`!
            have hsuf : ∀ {x y : Fin qd.Q.n} (r : qd.Q.Walk x y) (z : Fin qd.Q.n),
                z ∈ r.support → ∃ r' : qd.Q.Walk z y, r'.edges ≤ r.edges := by
              intro x y r z
              induction r with
              | nil z0 =>
                intro hz; simp only [Multigraph.Walk.support, List.mem_singleton] at hz
                rw [hz]; exact ⟨.nil z0, le_refl 0⟩
              | cons e' hs' r' ihr' =>
                intro hz; simp only [Multigraph.Walk.support, List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact ⟨.cons e' hs' r', le_refl _⟩
                · obtain ⟨r'', hr''⟩ := ihr' hz'
                  exact ⟨r'', by simp [Multigraph.Walk.edges]; omega⟩
            obtain ⟨r', hr'⟩ := hsuf rest a ha_mem
            exact ⟨r', by simp [Multigraph.Walk.edges]; omega⟩
          · obtain ⟨r', hr'⟩ := ihr (hnot ha_mem)
            exact ⟨.cons e hs r', by simp [Multigraph.Walk.edges]; omega⟩
      obtain ⟨q', hq'⟩ := hcut q hnot_nd
      exact Nat.find_min hmin (hq ▸ hq') ⟨q', rfl⟩
    obtain ⟨q, hq_ed⟩ := hsimple
    have hq_len : q.len ≤ (q.edges : ℝ) * ((TParam t : ℝ) ^ 2 * a) := by
      have hgen : ∀ {u v : Fin qd.Q.n} (w : qd.Q.Walk u v),
          w.len ≤ (w.edges : ℝ) * ((TParam t : ℝ) ^ 2 * a) := by
        intro u v w
        induction w with
        | nil _ => simp [Multigraph.Walk.len, Multigraph.Walk.edges]
        | cons e _ rest ihq =>
          simp only [Multigraph.Walk.len, Multigraph.Walk.edges, Nat.cast_add, Nat.cast_one]
          obtain ⟨_, _, _, _, hle, _, _, hw⟩ := qd.sample_of_edge e
          have hstep1 : qd.Q.w e + rest.len ≤
              (TParam t : ℝ) ^ 2 * a + (rest.edges : ℝ) * ((TParam t : ℝ) ^ 2 * a) := by
            rw [hw]; exact add_le_add hle ihq
          calc qd.Q.w e + rest.len ≤ (TParam t : ℝ) ^ 2 * a + (rest.edges : ℝ) * ((TParam t : ℝ) ^ 2 * a) := hstep1
            _ = ((rest.edges : ℝ) + 1) * ((TParam t : ℝ) ^ 2 * a) := by ring
      exact hgen q
    have hq_le_R : q.len ≤ R := by
      have h1 : (q.edges : ℝ) ≤ (t : ℝ) := by exact_mod_cast (hq_ed.trans qd.v_le_t)
      have h2 : 0 ≤ (TParam t : ℝ) ^ 2 * a := by positivity
      calc q.len ≤ (q.edges : ℝ) * ((TParam t : ℝ) ^ 2 * a) := hq_len
        _ ≤ (t : ℝ) * ((TParam t : ℝ) ^ 2 * a) := mul_le_mul_of_nonneg_right h1 h2
        _ = (t : ℝ) * (TParam t : ℝ) ^ 2 * a := by ring
        _ ≤ R := hR_ge
    exact (qd.Q.dist_le_walk q).trans (WithTop.coe_le_coe.mpr hq_le_R)
  have hcov_iff : ∀ c : Fin qd.Q.n, qd.Q.dist c x' ≤ (R : WithTop ℝ) ↔ qd.Q.dist c y' ≤ (R : WithTop ℝ) := by
    intro c
    constructor
    · intro hcx
      have hrcx : qd.Q.Reachable c x' := by
        by_contra hnr; rw [(qd.Q.dist_eq_top_iff c x').mpr hnr] at hcx
        exact WithTop.coe_ne_top (top_le_iff.mp hcx)
      exact hdist_le_R c y' (qd.Q.reachable_trans hrcx hreach)
    · intro hcy
      have hrcy : qd.Q.Reachable c y' := by
        by_contra hnr; rw [(qd.Q.dist_eq_top_iff c y').mpr hnr] at hcy
        exact WithTop.coe_ne_top (top_le_iff.mp hcy)
      exact hdist_le_R c x' (qd.Q.reachable_trans hrcy (qd.Q.reachable_symm hreach))
  unfold firstCoveringCenter
  have hfilt : (Finset.univ.filter fun k : Fin qd.Q.n => qd.Q.dist (π k) x' ≤ (R : WithTop ℝ)) =
      (Finset.univ.filter fun k : Fin qd.Q.n => qd.Q.dist (π k) y' ≤ (R : WithTop ℝ)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcov_iff]
  have hne : (Finset.univ.filter fun k : Fin qd.Q.n => qd.Q.dist (π k) x' ≤ (R : WithTop ℝ)).Nonempty := by
    refine ⟨π.symm x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Equiv.apply_symm_apply, qd.Q.dist_self]
    exact WithTop.coe_le_coe.mpr (by positivity)
  simp only [hfilt, hfilt ▸ hne, ↓reduceDIte]

/-- Support specification of `buildBandIndex`: unconditional upper bound `d + a ≤ Z`. -/
private theorem buildBandIndex_support {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t) (a : ℝ) (ha : 0 < a)
    (qd : QuotientData S a) :
    let L := ellParam t + 1
    ∀ c ∈ (buildBandIndex S a ha qd).support,
      c.val.table.length = L * qd.Q.n ∧
      (∀ idx : Fin (L * qd.Q.n),
        0 < c.val.table[idx.val]'(by rw [c.val.table_len]; exact idx.isLt)) ∧
      (∀ (x y : Fin t) (x' y' : Fin qd.Q.n) (d : ℝ),
        x' ≠ y' → qd.Q.Reachable x' y' → qd.Q.dist x' y' = (d : WithTop ℝ) →
        ∃ node : Fin ((L + 1) * qd.Q.n),
          c.val.forest.lca ⟨L * qd.Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                           ⟨L * qd.Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ = some node ∧
          ∃ hlt : node.val < L * qd.Q.n,
            d + a ≤ c.val.table[node.val]'(by rw [c.val.table_len]; exact hlt)) := by
  dsimp only
  set L := ellParam t + 1
  set hExp := Nat.clog 2 ((16 * t) ^ 5)
  set Qs := scaleGraphPow2Val qd.Q hExp
  have hsc := sampleScalesAux_spec ht qd.Q qd.v_le_t a ha L (le_refl L)
  have hH_pos : (0 : ℝ) < (HParam t : ℝ) := by exact_mod_cast (HParam_pos t)
  intro c hc
  unfold buildBandIndex at hc
  rw [mem_support_seq_iff] at hc
  obtain ⟨c0, hc0, c1, hc1, rfl⟩ := hc
  rw [mem_support_ofComp_iff] at hc0; subst hc0
  rw [mem_support_seq_iff] at hc1
  obtain ⟨c2, hc2, c3, hc3, rfl⟩ := hc1
  rw [mem_support_ofComp_iff] at hc3; subst hc3
  simp only [Comp.bind_val', Comp.pure_val]
  set centers := c2.val
  have hpt := buildPartitionTree_spec qd.Q.n L (Nat.succ_pos _) a centers
  refine ⟨hpt.1, fun idx => ?_, fun _ _ x' y' d hxy' hreach hd => ?_⟩
  · have hval := hpt.2.1 idx
    change 0 < (buildPartitionTree qd.Q.n L (Nat.succ_pos _) a centers).val.2[idx.val]'_
    rw [hval]; positivity
  · obtain ⟨jtop, πtop, hctop⟩ := hsc.1 c2 hc2 ⟨ellParam t, Nat.lt_succ_self _⟩
    have hsame_top : centers ⟨L - 1, by omega⟩ x' = centers ⟨L - 1, by omega⟩ y' := by
      have hidx : (⟨L - 1, by omega⟩ : Fin L) = ⟨ellParam t, Nat.lt_succ_self _⟩ := by ext; simp [L]
      dsimp only [centers]
      rw [hidx, hctop]
      exact top_scale_same_center ht ha qd hreach jtop πtop
    obtain ⟨node, hnode, hlt, hsame_s, _⟩ := hpt.2.2.1 x' y' hxy' hsame_top
    refine ⟨node, hnode, hlt, ?_⟩
    set s := L - 1 - node.val / qd.Q.n
    have hs_lt : s < L := sub_one_sub_lt (Nat.succ_pos _)
    obtain ⟨js, πs, hcs⟩ := hsc.1 c2 hc2 ⟨s, hs_lt⟩
    set Rs := ((2 : ℝ) ^ s * a) * (1 + (js.val : ℝ) / (HParam t : ℝ))
    have hRs_nn : 0 ≤ Rs := by positivity
    have hRs_lt : Rs ≤ 2 * ((2 : ℝ) ^ s * a) := by
      have hj : (js.val : ℝ) / (HParam t : ℝ) ≤ 1 := by
        rw [div_le_one hH_pos]; exact_mod_cast le_of_lt js.isLt
      have hpa : 0 ≤ (2 : ℝ) ^ s * a := by positivity
      dsimp only [Rs]; nlinarith
    obtain ⟨kx, hkx, hdx_le, _⟩ := firstCoveringCenter_spec qd.Q.dist qd.Q.dist_self hRs_nn πs x'
    obtain ⟨ky, hky, hdy_le, _⟩ := firstCoveringCenter_spec qd.Q.dist qd.Q.dist_self hRs_nn πs y'
    have hcenter_eq : πs kx = πs ky := by
      rw [← hkx, ← hky]
      have h1 : c2.val ⟨s, hs_lt⟩ x' = c2.val ⟨s, hs_lt⟩ y' := hsame_s
      rw [hcs] at h1
      exact h1
    have hd_le_2R : (d : WithTop ℝ) ≤ ((2 * Rs : ℝ) : WithTop ℝ) := by
      calc (d : WithTop ℝ) = qd.Q.dist x' y' := hd.symm
        _ ≤ qd.Q.dist x' (πs kx) + qd.Q.dist (πs kx) y' := qd.Q.dist_triangle _ _ _
        _ = qd.Q.dist (πs kx) x' + qd.Q.dist (πs ky) y' := by rw [qd.Q.dist_comm x', hcenter_eq]
        _ ≤ (Rs : WithTop ℝ) + (Rs : WithTop ℝ) := add_le_add hdx_le hdy_le
        _ = ((2 * Rs : ℝ) : WithTop ℝ) := by rw [← WithTop.coe_add]; congr 1; ring
    have hd_le_4D : d ≤ 4 * ((2 : ℝ) ^ s * a) := by
      have := WithTop.coe_le_coe.mp hd_le_2R; linarith
    have htbl_val := hpt.2.1 ⟨node.val, hlt⟩
    dsimp only at htbl_val
    change d + a ≤ (buildPartitionTree qd.Q.n L (Nat.succ_pos _) a centers).val.2[node.val]'_
    rw [htbl_val]; linarith

/-- Expectation bound of `buildBandIndex`: `E[Z] ≤ 256 * (uParam t)^2 * dS`. -/
private theorem buildBandIndex_expected_bound {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t) (a : ℝ) (ha : 0 < a)
    (qd : QuotientData S a) (x' y' : Fin qd.Q.n) (d dS : ℝ)
    (hxy' : x' ≠ y') (hreach : qd.Q.Reachable x' y') (hd : qd.Q.dist x' y' = (d : WithTop ℝ))
    (ha_le_d : a ≤ d) (hd_le_dS : d ≤ dS) :
    let L := ellParam t + 1
    (∑' c, buildBandIndex S a ha qd c * ENNReal.ofReal (
      match c.val.forest.lca ⟨L * qd.Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                             ⟨L * qd.Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
      | none => 0
      | some node =>
        if hlt : node.val < c.val.table.length then c.val.table[node.val]'hlt else 0)) ≤
    ENNReal.ofReal (256 * (uParam t : ℝ) ^ 2 * dS) := by
  dsimp only
  set L := ellParam t + 1
  set hExp := Nat.clog 2 ((16 * t) ^ 5)
  set Qs := scaleGraphPow2Val qd.Q hExp
  have hsc := sampleScalesAux_spec ht qd.Q qd.v_le_t a ha L (le_refl L)
  have hL_le : L ≤ 7 * uParam t := ellParam_add_one_le ht
  have hu2 : 2 ≤ uParam t := uParam_ge_two ht
  have hH_pos : (0 : ℝ) < (HParam t : ℝ) := by exact_mod_cast (HParam_pos t)
  have hd_nn : 0 ≤ d := le_trans ha.le ha_le_d
  let fSep : Fin L → (Fin qd.Q.n → Fin qd.Q.n) → ENNReal := fun r assign =>
    if r.val < ellParam t ∧ assign x' ≠ assign y' then
      ENNReal.ofReal (8 * ((2 : ℝ) ^ r.val * a))
    else 0
  have hpt_dom : ∀ c2 ∈ (sampleScalesAux t Qs a ha L (le_refl L)).support,
      let pt := (buildPartitionTree qd.Q.n L (Nat.succ_pos _) a c2.val).val
      ENNReal.ofReal (
        match pt.1.lca ⟨L * qd.Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                       ⟨L * qd.Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
        | none => 0
        | some node => if hlt : node.val < pt.2.length then pt.2[node.val]'hlt else 0) ≤
      ENNReal.ofReal (5 * a) + ∑ r : Fin L, fSep r (c2.val r) := by
    intro c2 hc2
    dsimp only
    set centers := c2.val
    have hpt := buildPartitionTree_spec qd.Q.n L (Nat.succ_pos _) a centers
    obtain ⟨jtop, πtop, hctop⟩ := hsc.1 c2 hc2 ⟨ellParam t, Nat.lt_succ_self _⟩
    have hsame_top : centers ⟨L - 1, by omega⟩ x' = centers ⟨L - 1, by omega⟩ y' := by
      have hidx : (⟨L - 1, by omega⟩ : Fin L) = ⟨ellParam t, Nat.lt_succ_self _⟩ := by ext; simp [L]
      dsimp only [centers]
      rw [hidx, hctop]
      exact top_scale_same_center ht ha qd hreach jtop πtop
    obtain ⟨node, hnode, hlt, _, hsep_prev⟩ := hpt.2.2.1 x' y' hxy' hsame_top
    rw [hnode]
    have hlt_len : node.val < (buildPartitionTree qd.Q.n L (Nat.succ_pos _) a centers).val.2.length := by
      rw [hpt.1]; exact hlt
    dsimp only
    rw [dif_pos hlt_len]
    have htbl_val := hpt.2.1 ⟨node.val, hlt⟩
    dsimp only at htbl_val
    rw [htbl_val]
    set s := L - 1 - node.val / qd.Q.n
    by_cases hs0 : s = 0
    · rw [hs0, pow_zero, one_mul]
      have h5 : 4 * a + a = 5 * a := by ring
      rw [h5]; exact le_self_add
    · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      have hsep := hsep_prev hs_pos
      have hs_lt : s < L := sub_one_sub_lt (Nat.succ_pos _)
      let r0 : Fin L := ⟨s - 1, by omega⟩
      have hr0_lt : r0.val < ellParam t := by dsimp only [r0]; omega
      have hterm : fSep r0 (centers r0) = ENNReal.ofReal (8 * ((2 : ℝ) ^ (s - 1) * a)) := by
        dsimp only [fSep, r0]
        rw [if_pos ⟨hr0_lt, hsep⟩]
      have hle_sum : fSep r0 (centers r0) ≤ ∑ r : Fin L, fSep r (centers r) :=
        Finset.single_le_sum (f := fun r => fSep r (centers r)) (fun _ _ => zero_le) (Finset.mem_univ r0)
      have hpow_s : 4 * ((2 : ℝ) ^ s * a) + a ≤ 5 * a + 8 * ((2 : ℝ) ^ (s - 1) * a) := by
        have h2s : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
          ring
        rw [h2s]; linarith
      calc ENNReal.ofReal (4 * ((2 : ℝ) ^ s * a) + a)
          ≤ ENNReal.ofReal (5 * a + 8 * ((2 : ℝ) ^ (s - 1) * a)) := ENNReal.ofReal_le_ofReal hpow_s
        _ = ENNReal.ofReal (5 * a) + ENNReal.ofReal (8 * ((2 : ℝ) ^ (s - 1) * a)) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
        _ = ENNReal.ofReal (5 * a) + fSep r0 (centers r0) := by rw [hterm]
        _ ≤ ENNReal.ofReal (5 * a) + ∑ r : Fin L, fSep r (centers r) := add_le_add le_rfl hle_sum
  have hbind_exp :
      (∑' c, buildBandIndex S a ha qd c * ENNReal.ofReal (
        match c.val.forest.lca ⟨L * qd.Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                               ⟨L * qd.Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
        | none => 0
        | some node => if hlt : node.val < c.val.table.length then c.val.table[node.val]'hlt else 0)) =
      ∑' c2, sampleScalesAux t Qs a ha L (le_refl L) c2 *
        ENNReal.ofReal (
          let pt := (buildPartitionTree qd.Q.n L (Nat.succ_pos _) a c2.val).val
          match pt.1.lca ⟨L * qd.Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                         ⟨L * qd.Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
          | none => 0
          | some node => if hlt : node.val < pt.2.length then pt.2[node.val]'hlt else 0) := by
    let g : BandIndex qd.Q.n (ellParam t + 1) → ENNReal := fun bi => ENNReal.ofReal (
      match bi.forest.lca ⟨L * qd.Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                          ⟨L * qd.Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
      | none => 0
      | some node => if hlt : node.val < bi.table.length then bi.table[node.val]'hlt else 0)
    have hts := tsum_valPMF_mul (buildBandIndex S a ha qd) g
    dsimp only [g] at hts
    rw [hts]
    unfold buildBandIndex
    rw [valPMF_seq, valPMF_ofComp, scaleGraphPow2_val, PMF.pure_bind, valPMF_seq]
    simp_rw [valPMF_ofComp, Comp.bind_val', Comp.pure_val]
    have hmap : ∀ {α β : Type} (p : PMF α) (φ : α → β) (ψ : β → ENNReal),
        (∑' b, (p.bind fun a => PMF.pure (φ a)) b * ψ b) = ∑' a, p a * ψ (φ a) := by
      intro α β p φ ψ
      simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      congr 1; funext a
      rw [tsum_eq_single (φ a) (by intro b hb; rw [PMF.pure_apply, if_neg hb, mul_zero, zero_mul])]
      rw [PMF.pure_apply_self, mul_one]
    rw [hmap, ← tsum_valPMF_mul (sampleScalesAux t Qs a ha L (le_refl L))]
    dsimp only [L]
    refine tsum_congr fun c2 => ?_
    congr 1; congr 1
    cases (buildPartitionTree qd.Q.n (ellParam t + 1) (Nat.succ_pos _) a c2.val).val.1.lca
      ⟨(ellParam t + 1) * qd.Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
      ⟨(ellParam t + 1) * qd.Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
    | none => rfl
    | some node =>
      by_cases hlt : node.val < (buildPartitionTree qd.Q.n (ellParam t + 1) (Nat.succ_pos _) a c2.val).val.2.length <;>
        simp [hlt]
  rw [hbind_exp]
  have hstep1 :
      (∑' c2, sampleScalesAux t Qs a ha L (le_refl L) c2 *
        ENNReal.ofReal (
          let pt := (buildPartitionTree qd.Q.n L (Nat.succ_pos _) a c2.val).val
          match pt.1.lca ⟨L * qd.Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                         ⟨L * qd.Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
          | none => 0
          | some node => if hlt : node.val < pt.2.length then pt.2[node.val]'hlt else 0)) ≤
      ENNReal.ofReal (5 * a) +
      ∑ r : Fin L, ∑' cs, sampleOneScale t Qs a ha r cs * fSep r cs.val := by
    calc _ ≤ ∑' c2, sampleScalesAux t Qs a ha L (le_refl L) c2 *
            (ENNReal.ofReal (5 * a) + ∑ r : Fin L, fSep r (c2.val r)) := by
          refine ENNReal.tsum_le_tsum fun c2 => ?_
          by_cases h0 : sampleScalesAux t Qs a ha L (le_refl L) c2 = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (hpt_dom c2 ((PMF.mem_support_iff _ _).mpr h0)) zero_le
      _ = (∑' c2, sampleScalesAux t Qs a ha L (le_refl L) c2 * ENNReal.ofReal (5 * a)) +
          (∑' c2, sampleScalesAux t Qs a ha L (le_refl L) c2 * ∑ r : Fin L, fSep r (c2.val r)) := by
          simp_rw [mul_add]; rw [ENNReal.tsum_add]
      _ = ENNReal.ofReal (5 * a) + ∑ r : Fin L, ∑' cs, sampleOneScale t Qs a ha r cs * fSep r cs.val := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hsc.2.1 fSep]
  have hscale_bound : ∀ r : Fin L,
      (∑' cs, sampleOneScale t Qs a ha r cs * fSep r cs.val) ≤
      ENNReal.ofReal (if r.val < ellParam t then
        8 * ((2 : ℝ) ^ r.val * a) * (harmonicReal t * (d / ((2 : ℝ) ^ r.val * a) + 1 / (HParam t : ℝ)))
      else 0) := by
    intro r
    by_cases hr : r.val < ellParam t
    · rw [if_pos hr, tsum_valPMF_mul, (sampleOneScale_spec ht qd.Q qd.v_le_t a ha r).1]
      set Δ := (2 : ℝ) ^ r.val * a
      have hΔ_pos : 0 < Δ := by positivity
      have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin qd.Q.n)) : ℝ) := by
        exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin qd.Q.n)))
      have hlem := lem_separate qd.v_le_t (HParam_pos t) qd.Q.dist qd.Q.dist_self qd.Q.dist_comm
        qd.Q.dist_triangle hΔ_pos hd_nn hd
      have hexact :
          (∑' v : Fin qd.Q.n → Fin qd.Q.n,
            ((LVComp.uniformFinPMF (HParam t) (HParam_pos t)).bind fun j =>
              LVComp.pmfMap (fun π => firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π)
                (uniformPermPMF qd.Q.n)) v * fSep r v) =
          ENNReal.ofReal (8 * Δ * ((∑ π : Equiv.Perm (Fin qd.Q.n), ∑ j : Fin (HParam t),
            if firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π x' ≠
               firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π y'
            then (1 : ℝ) else 0) / ((Fintype.card (Equiv.Perm (Fin qd.Q.n)) : ℝ) * (HParam t : ℝ)))) := by
        simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]
        have hinner_j : ∀ j : Fin (HParam t),
            (∑' v, LVComp.uniformFinPMF (HParam t) (HParam_pos t) j *
              LVComp.pmfMap (fun π => firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π)
                (uniformPermPMF qd.Q.n) v * fSep r v) =
            ENNReal.ofReal (8 * Δ) *
              ENNReal.ofReal ((∑ π : Equiv.Perm (Fin qd.Q.n),
                if firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π x' ≠
                   firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π y'
                then (1 : ℝ) else 0) / ((Fintype.card (Equiv.Perm (Fin qd.Q.n)) : ℝ) * (HParam t : ℝ))) := by
          intro j
          simp_rw [mul_assoc, ENNReal.tsum_mul_left, LVComp.pmfMap, PMF.bind_apply, ← ENNReal.tsum_mul_right]
          rw [ENNReal.tsum_comm]
          have hinner_π : ∀ π : Equiv.Perm (Fin qd.Q.n),
              (∑' v, uniformPermPMF qd.Q.n π *
                PMF.pure (firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π) v * fSep r v) =
              ENNReal.ofReal (8 * Δ) * ENNReal.ofReal (
                (if firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π x' ≠
                    firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π y'
                 then (1 : ℝ) else 0) / (Fintype.card (Equiv.Perm (Fin qd.Q.n)) : ℝ)) := by
            intro π
            rw [tsum_eq_single (firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π) (by
              intro v hv; rw [PMF.pure_apply, if_neg hv, mul_zero, zero_mul])]
            rw [PMF.pure_apply_self, mul_one, uniformPermPMF_apply]
            dsimp only [fSep]
            by_cases hne : firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π x' ≠
                firstCoveringCenter qd.Q.dist (Δ * (1 + (j.val : ℝ) / (HParam t : ℝ))) π y'
            · rw [if_pos ⟨hr, hne⟩, if_pos hne, one_div, ENNReal.ofReal_inv_of_pos hcard_pos,
                ENNReal.ofReal_natCast, mul_comm]
            · rw [if_neg (fun h => hne h.2), if_neg hne, zero_div, ENNReal.ofReal_zero, mul_zero, mul_zero]
          simp_rw [hinner_π]
          rw [tsum_fintype, ← Finset.mul_sum,
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div]
          rw [LVComp.uniformFinPMF_apply]
          have hinvH : ((HParam t : ENNReal))⁻¹ = ENNReal.ofReal (1 / (HParam t : ℝ)) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hH_pos, ENNReal.ofReal_natCast]
          rw [hinvH, ← mul_assoc, mul_comm (ENNReal.ofReal (1 / _)), mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        simp_rw [hinner_j]
        rw [tsum_fintype, ← Finset.mul_sum,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          ← Finset.sum_div, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [Finset.sum_comm]
      rw [hexact]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlem (by positivity))
    · rw [if_neg hr, ENNReal.ofReal_zero]
      have hf0 : ∀ cs : Comp (Fin Qs.n → Fin Qs.n), fSep r cs.val = 0 :=
        fun _ => by dsimp only [fSep]; rw [if_neg (fun h => hr h.1)]
      simp [hf0]
  have hsum_real :
      (5 * a + ∑ r : Fin L, if r.val < ellParam t then
        8 * ((2 : ℝ) ^ r.val * a) * (harmonicReal t * (d / ((2 : ℝ) ^ r.val * a) + 1 / (HParam t : ℝ)))
      else 0) ≤ 256 * (uParam t : ℝ) ^ 2 * dS := by
    have hterm_simp : ∀ r : Fin L,
        (if r.val < ellParam t then
          8 * ((2 : ℝ) ^ r.val * a) * (harmonicReal t * (d / ((2 : ℝ) ^ r.val * a) + 1 / (HParam t : ℝ)))
        else 0) =
        if r.val < ellParam t then
          8 * harmonicReal t * d + (8 * harmonicReal t * a / (HParam t : ℝ)) * (2 : ℝ) ^ r.val
        else 0 := by
      intro r
      by_cases hr : r.val < ellParam t
      · rw [if_pos hr, if_pos hr]
        have hne : (2 : ℝ) ^ r.val * a ≠ 0 := by positivity
        field_simp
      · rw [if_neg hr, if_neg hr]
    simp_rw [hterm_simp]
    have hsplit_sum :
        (∑ r : Fin L, if r.val < ellParam t then
          8 * harmonicReal t * d + (8 * harmonicReal t * a / (HParam t : ℝ)) * (2 : ℝ) ^ r.val
        else 0) ≤
        (ellParam t : ℝ) * (8 * harmonicReal t * d) +
          (8 * harmonicReal t * a / (HParam t : ℝ)) *
            (∑ i ∈ Finset.range (ellParam t + 1), (2 : ℝ) ^ i) := by
      have h1 : (∑ r : Fin L, if r.val < ellParam t then
            8 * harmonicReal t * d + (8 * harmonicReal t * a / (HParam t : ℝ)) * (2 : ℝ) ^ r.val
          else 0) =
          (∑ r : Fin L, if r.val < ellParam t then 8 * harmonicReal t * d else 0) +
          (∑ r : Fin L, if r.val < ellParam t then
            (8 * harmonicReal t * a / (HParam t : ℝ)) * (2 : ℝ) ^ r.val else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      rw [h1]
      have hA : (∑ r : Fin L, if r.val < ellParam t then 8 * harmonicReal t * d else 0) =
          (ellParam t : ℝ) * (8 * harmonicReal t * d) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter fun r : Fin L => r.val < ellParam t).card = ellParam t := by
          have heq : (Finset.univ.filter fun r : Fin L => r.val < ellParam t) =
              Finset.univ.erase ⟨ellParam t, Nat.lt_succ_self _⟩ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            constructor
            · intro hlt h; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
            · intro hne; have := r.isLt; have : r.val ≠ ellParam t := fun h => hne (Fin.ext h); omega
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          simp [L]
        exact_mod_cast hcard
      have hB : (∑ r : Fin L, if r.val < ellParam t then
            (8 * harmonicReal t * a / (HParam t : ℝ)) * (2 : ℝ) ^ r.val else 0) ≤
          (8 * harmonicReal t * a / (HParam t : ℝ)) * (∑ i ∈ Finset.range (ellParam t + 1), (2 : ℝ) ^ i) := by
        have hnn_c : 0 ≤ 8 * harmonicReal t * a / (HParam t : ℝ) := by
          have := harmonicReal_nonneg t; positivity
        calc _ ≤ ∑ r : Fin L, (8 * harmonicReal t * a / (HParam t : ℝ)) * (2 : ℝ) ^ r.val := by
              refine Finset.sum_le_sum fun r _ => ?_
              split_ifs
              · exact le_refl _
              · positivity
          _ = (8 * harmonicReal t * a / (HParam t : ℝ)) * ∑ r : Fin L, (2 : ℝ) ^ r.val :=
              (Finset.mul_sum _ _ _).symm
          _ = (8 * harmonicReal t * a / (HParam t : ℝ)) * ∑ i ∈ Finset.range (ellParam t + 1), (2 : ℝ) ^ i := by
              congr 1; exact Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i) L
      linarith
    have hgeom : (∑ i ∈ Finset.range (ellParam t + 1), (2 : ℝ) ^ i) ≤ (HParam t : ℝ) := by
      have := sum_scales_le_HParam ht
      have hcast : ((∑ i ∈ Finset.range (ellParam t + 1), 2 ^ i : ℕ) : ℝ) ≤ (HParam t : ℝ) :=
        Nat.cast_le.mpr this
      simpa [Nat.cast_sum, Nat.cast_pow] using hcast
    have hpart2 : (8 * harmonicReal t * a / (HParam t : ℝ)) *
        (∑ i ∈ Finset.range (ellParam t + 1), (2 : ℝ) ^ i) ≤ 8 * harmonicReal t * a := by
      have hnn : 0 ≤ 8 * harmonicReal t * a := by have := harmonicReal_nonneg t; positivity
      calc _ ≤ (8 * harmonicReal t * a / (HParam t : ℝ)) * (HParam t : ℝ) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 8 * harmonicReal t * a := div_mul_cancel₀ _ (ne_of_gt hH_pos)
    have hht : harmonicReal t ≤ (uParam t : ℝ) := harmonicReal_le_uParam t
    have hht_nn : 0 ≤ harmonicReal t := harmonicReal_nonneg t
    have hell_r : (ellParam t : ℝ) + 1 ≤ 7 * (uParam t : ℝ) := by exact_mod_cast hL_le
    have hu_r : (2 : ℝ) ≤ (uParam t : ℝ) := by exact_mod_cast hu2
    have ha_le_dS : a ≤ dS := ha_le_d.trans hd_le_dS
    have hdS_nn : 0 ≤ dS := le_trans ha.le ha_le_dS
    have hprod : (ellParam t : ℝ) * (8 * harmonicReal t * d) + 8 * harmonicReal t * a ≤
        8 * (uParam t : ℝ) * ((ellParam t : ℝ) + 1) * dS := by
      have hell_nn : (0 : ℝ) ≤ (ellParam t : ℝ) := Nat.cast_nonneg _
      have h1a : 8 * harmonicReal t * d ≤ 8 * harmonicReal t * dS := by nlinarith
      have h1b : (ellParam t : ℝ) * (8 * harmonicReal t * d) ≤
          (ellParam t : ℝ) * (8 * harmonicReal t * dS) := mul_le_mul_of_nonneg_left h1a hell_nn
      have h1 : (ellParam t : ℝ) * (8 * harmonicReal t * d) + 8 * harmonicReal t * a ≤
          (ellParam t : ℝ) * (8 * harmonicReal t * dS) + 8 * harmonicReal t * dS := by nlinarith
      have h2 : (ellParam t : ℝ) * (8 * harmonicReal t * dS) + 8 * harmonicReal t * dS =
          8 * harmonicReal t * ((ellParam t : ℝ) + 1) * dS := by ring
      have hnn1 : 0 ≤ ((ellParam t : ℝ) + 1) * dS := by positivity
      have h3 : 8 * harmonicReal t * (((ellParam t : ℝ) + 1) * dS) ≤
          8 * (uParam t : ℝ) * (((ellParam t : ℝ) + 1) * dS) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn1
      linarith
    have h5a : 5 * a ≤ 5 * dS := by linarith
    have hu_prod : 8 * (uParam t : ℝ) * ((ellParam t : ℝ) + 1) * dS ≤
        56 * (uParam t : ℝ) ^ 2 * dS :=
      mul_le_mul_of_nonneg_right (by nlinarith) hdS_nn
    have h5_u2 : 5 * dS ≤ 5 * (uParam t : ℝ) ^ 2 * dS := by
      have hu2_sq : (1 : ℝ) ≤ (uParam t : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  calc _ ≤ ENNReal.ofReal (5 * a) +
          ∑ r : Fin L, ENNReal.ofReal (if r.val < ellParam t then
            8 * ((2 : ℝ) ^ r.val * a) * (harmonicReal t * (d / ((2 : ℝ) ^ r.val * a) + 1 / (HParam t : ℝ)))
          else 0) :=
        hstep1.trans (add_le_add le_rfl (Finset.sum_le_sum fun r _ => hscale_bound r))
    _ = ENNReal.ofReal (5 * a + ∑ r : Fin L, if r.val < ellParam t then
          8 * ((2 : ℝ) ^ r.val * a) * (harmonicReal t * (d / ((2 : ℝ) ^ r.val * a) + 1 / (HParam t : ℝ)))
        else 0) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => by
          split_ifs
          · have := harmonicReal_nonneg t; positivity
          · exact le_refl 0),
          ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun r _ => by
            split_ifs
            · have := harmonicReal_nonneg t; positivity
            · exact le_refl 0)]
    _ ≤ ENNReal.ofReal (256 * (uParam t : ℝ) ^ 2 * dS) := ENNReal.ofReal_le_ofReal hsum_real

/-- Expected cost bound of `buildBandIndex`. -/
private theorem buildBandIndex_expectedCost_le {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t) (a : ℝ) (ha : 0 < a)
    (qd : QuotientData S a) :
    LVComp.expectedCost (buildBandIndex S a ha qd) ≤
      20000 * ((qd.Q.n + qd.Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
        1500 * (uParam t : ENNReal) ^ 2 + 1200 := by
  set L := ellParam t + 1
  set hExp := Nat.clog 2 ((16 * t) ^ 5)
  set Qs := scaleGraphPow2Val qd.Q hExp
  have hsc := sampleScalesAux_spec ht qd.Q qd.v_le_t a ha L (le_refl L)
  have hL_le : L ≤ 7 * uParam t := ellParam_add_one_le ht
  have hu2 : 2 ≤ uParam t := uParam_ge_two ht
  unfold buildBandIndex
  rw [seq_expectedCost_exact, valPMF_ofComp, scaleGraphPow2_val, tsum_eq_single Qs (by
    intro b hb; rw [PMF.pure_apply, if_neg hb, zero_mul])]
  rw [PMF.pure_apply_self, one_mul, seq_expectedCost_exact]
  have hc_scale : LVComp.expectedCost (LVComp.ofComp (scaleGraphPow2 qd.Q hExp)) ≤
      (qd.Q.m : ENNReal) * (30 * (uParam t : ENNReal)) := by
    have h1 : LVComp.expectedCost (LVComp.ofComp (scaleGraphPow2 qd.Q hExp)) =
        ((scaleGraphPow2 qd.Q hExp).cost : ENNReal) := by
      simp [LVComp.expectedCost, LVComp.ofComp]
    rw [h1]
    have h2 := scaleGraphPow2_cost_le qd.Q hExp
    have hhExp : hExp + 1 ≤ 30 * uParam t := by
      have hpow_u : t + 2 ≤ 2 ^ uParam t := Nat.le_pow_clog (by norm_num) (t + 2)
      have h16t : 16 * t ≤ 2 ^ (uParam t + 4) := by rw [pow_add]; norm_num; omega
      have h5 : (16 * t) ^ 5 ≤ 2 ^ (5 * uParam t + 20) := by
        calc (16 * t) ^ 5 ≤ (2 ^ (uParam t + 4)) ^ 5 := Nat.pow_le_pow_left h16t 5
          _ = 2 ^ (5 * uParam t + 20) := by rw [← pow_mul]; ring_nf
      have hc := Nat.clog_le_of_le_pow h5
      omega
    have h3 : (scaleGraphPow2 qd.Q hExp).cost ≤ qd.Q.m * (30 * uParam t) :=
      h2.trans (Nat.mul_le_mul_left _ hhExp)
    exact_mod_cast h3
  let postTree : (Fin (ellParam t + 1) → Fin Qs.n → Fin Qs.n) → Comp (BandIndex qd.Q.n (ellParam t + 1)) :=
    fun centers =>
      let ptComp := buildPartitionTree qd.Q.n (ellParam t + 1) (Nat.succ_pos _) a centers
      let F := ptComp.val.1
      let tbl := ptComp.val.2
      have hlen : tbl.length = (ellParam t + 1) * qd.Q.n := (buildPartitionTree_spec qd.Q.n _ (Nat.succ_pos _) a centers).1
      Comp.bind ptComp fun _ =>
      Comp.bind (buildTreeQueries F) fun tq =>
        Comp.pure ⟨F, tq, tbl, hlen⟩
  have hc_tree : ∀ centers,
      LVComp.expectedCost (LVComp.ofComp (postTree centers)) ≤
      9100 * ((qd.Q.n : ENNReal) * (uParam t : ENNReal)) + 100 * (uParam t : ENNReal) ^ 2 + 1100 := by
    intro centers
    dsimp only [postTree]
    have hof : ∀ {α : Type} (c : Comp α), LVComp.expectedCost (LVComp.ofComp c) = (c.cost : ENNReal) :=
      fun _ => by simp [LVComp.expectedCost, LVComp.ofComp]
    rw [hof]
    simp only [Comp.bind_cost', Comp.pure_cost, add_zero]
    have h1 := (buildPartitionTree_spec qd.Q.n L (Nat.succ_pos _) a centers).2.2.2
    have h2 := buildTreeQueries_cost_le (buildPartitionTree qd.Q.n L (Nat.succ_pos _) a centers).val.1
    have hnat : (buildPartitionTree qd.Q.n L (Nat.succ_pos _) a centers).cost +
        (buildTreeQueries (buildPartitionTree qd.Q.n L (Nat.succ_pos _) a centers).val.1).cost ≤
        9100 * (qd.Q.n * uParam t) + 100 * (uParam t) ^ 2 + 1100 := by
      have hL1 : (L + 1) * qd.Q.n ≤ 8 * (qd.Q.n * uParam t) := by
        have : L + 1 ≤ 8 * uParam t := by omega
        calc (L + 1) * qd.Q.n ≤ (8 * uParam t) * qd.Q.n := Nat.mul_le_mul_right _ this
          _ = 8 * (qd.Q.n * uParam t) := by ring
      have hL2 : L * (L + 3) ≤ 100 * (uParam t) ^ 2 := by nlinarith
      have hL3 : 35 * L * qd.Q.n + qd.Q.n ≤ 246 * (qd.Q.n * uParam t) := by
        have h1' : 35 * L ≤ 245 * uParam t := by omega
        have h2' : 35 * L * qd.Q.n ≤ 245 * (qd.Q.n * uParam t) := by
          calc 35 * L * qd.Q.n ≤ (245 * uParam t) * qd.Q.n := Nat.mul_le_mul_right _ h1'
            _ = 245 * (qd.Q.n * uParam t) := by ring
        have h3' : qd.Q.n ≤ qd.Q.n * uParam t := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h1100 : 1100 * ((L + 1) * qd.Q.n + 1) ≤ 8800 * (qd.Q.n * uParam t) + 1100 := by
        have := Nat.mul_le_mul_left 1100 hL1; omega
      omega
    exact_mod_cast hnat
  have htsum_tree :
      (∑' centers, valPMF (sampleScalesAux t Qs a ha L (le_refl L)) centers *
        LVComp.expectedCost (LVComp.ofComp (postTree centers))) ≤
      9100 * ((qd.Q.n : ENNReal) * (uParam t : ENNReal)) + 100 * (uParam t : ENNReal) ^ 2 + 1100 := by
    calc _ ≤ ∑' centers, valPMF (sampleScalesAux t Qs a ha L (le_refl L)) centers *
            (9100 * ((qd.Q.n : ENNReal) * (uParam t : ENNReal)) + 100 * (uParam t : ENNReal) ^ 2 + 1100) :=
          ENNReal.tsum_le_tsum fun centers => mul_le_mul_of_nonneg_left (hc_tree centers) zero_le
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hc_sc := hsc.2.2
  have hL_enn : (L : ENNReal) ≤ 7 * (uParam t : ENNReal) := by exact_mod_cast hL_le
  have hu3_nat : uParam t ≤ (uParam t) ^ 3 := by
    calc uParam t = uParam t * 1 := (mul_one _).symm
      _ ≤ uParam t * (uParam t) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (uParam t) ^ 3 := by ring
  have hu3 : (uParam t : ENNReal) ≤ (uParam t : ENNReal) ^ 3 := by exact_mod_cast hu3_nat
  have h1 : (qd.Q.m : ENNReal) * (30 * (uParam t : ENNReal)) ≤
      30 * ((qd.Q.n + qd.Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) := by
    calc (qd.Q.m : ENNReal) * (30 * (uParam t : ENNReal))
        = 30 * ((qd.Q.m : ENNReal) * (uParam t : ENNReal)) := by ring
      _ ≤ 30 * ((qd.Q.n + qd.Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul le_add_self hu3 zero_le zero_le) zero_le
  have h2 : (L : ENNReal) * (400 * ((qd.Q.n + qd.Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) +
        200 * (uParam t : ENNReal)) ≤
      2800 * ((qd.Q.n + qd.Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) + 1400 * (uParam t : ENNReal) ^ 2 := by
    calc _ ≤ (7 * (uParam t : ENNReal)) *
            (400 * ((qd.Q.n + qd.Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) + 200 * (uParam t : ENNReal)) :=
          mul_le_mul_of_nonneg_right hL_enn zero_le
      _ = 2800 * ((qd.Q.n + qd.Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) + 1400 * (uParam t : ENNReal) ^ 2 := by
          ring
  have h3 : 9100 * ((qd.Q.n : ENNReal) * (uParam t : ENNReal)) ≤
      9100 * ((qd.Q.n + qd.Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul le_self_add hu3 zero_le zero_le) zero_le
  set A := (qd.Q.n + qd.Q.m : ENNReal) * (uParam t : ENNReal) ^ 3
  set B := (uParam t : ENNReal) ^ 2
  calc LVComp.expectedCost (LVComp.ofComp (scaleGraphPow2 qd.Q hExp)) +
        (LVComp.expectedCost (sampleScalesAux t Qs a ha L (le_refl L)) +
          ∑' centers, valPMF (sampleScalesAux t Qs a ha L (le_refl L)) centers * _)
      ≤ (30 * A) + ((2800 * A + 1400 * B) + (9100 * A + 100 * B + 1100)) :=
        add_le_add (hc_scale.trans h1) (add_le_add (hc_sc.trans h2)
          (htsum_tree.trans (add_le_add (add_le_add h3 le_rfl) le_rfl)))
    _ = 11930 * A + 1500 * B + 1100 := by ring
    _ ≤ 20000 * A + 1500 * B + 1200 := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le) le_rfl) (by norm_num)

/-! ### 7D. Algorithm 5 (`estimateSample`) and Lemma 6.7 (`estimateSample_spec`) -/

/-- Output of Algorithm 5 (`estimateSample`) on `h` distinct-endpoint demands:
a shared table of positive upper bounds and, for each demand, `none` iff disconnected or
`some idx` indexing its upper bound in `table`. -/
structure EstimateOutput (h : ℕ) where
  table : List ℝ
  ans : Fin h → Option (Fin table.length)

/-- Extract the numerical upper bound of demand `i` (`0` if disconnected). -/
noncomputable def EstimateOutput.boundOf {h : ℕ} (out : EstimateOutput h) (i : Fin h) : ℝ :=
  match out.ans i with
  | none => 0
  | some idx => out.table[idx.val]'idx.isLt

/-- Build `BandIndex`es for bands `0 .. k - 1` independently in `LVComp`. -/
private noncomputable def buildAllBandIndices {t : ℕ} (S : SampleGraph t)
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (qds : ∀ b : Fin anchors.length, QuotientData S anchors[b.val]) :
    ∀ (k : ℕ), k ≤ anchors.length →
      LVComp (∀ b : Fin anchors.length, b.val < k → BandIndex (qds b).Q.n (ellParam t + 1))
  | 0, _ => LVComp.ofComp (Comp.pure fun _ h => absurd h (Nat.not_lt_zero _))
  | k + 1, hk =>
    LVComp.seq (buildAllBandIndices S anchors hpos qds k (by omega)) fun prev =>
    LVComp.seq (buildBandIndex S anchors[k] (hpos _ (List.getElem_mem hk)) (qds ⟨k, hk⟩)) fun cur =>
      LVComp.ofComp (Comp.pure fun b hb =>
        if hlt : b.val < k then prev b hlt
        else
          have heq : b = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          cast (by rw [heq]) cur)

private theorem buildAllBandIndices_spec {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (qds : ∀ b : Fin anchors.length, QuotientData S anchors[b.val]) :
    ∀ (k : ℕ) (hk : k ≤ anchors.length),
      let p := buildAllBandIndices S anchors hpos qds k hk
      -- (1) Marginal projection of any single band `b < k` equals `valPMF (buildBandIndex ... b)`!
      (∀ (b : Fin anchors.length) (hb : b.val < k),
        LVComp.pmfMap (fun arr => arr b hb) (valPMF p) =
          valPMF (buildBandIndex S anchors[b.val] (hpos _ (List.getElem_mem b.isLt)) (qds b))) ∧
      -- (2) Expected cost sums over `b < k`!
      LVComp.expectedCost p ≤
        ∑ b : Fin anchors.length,
          if b.val < k then
            20000 * (((qds b).Q.n + (qds b).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
              1500 * (uParam t : ENNReal) ^ 2 + 1200
          else 0 := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun _ hb => absurd hb (Nat.not_lt_zero _), by
      simp [buildAllBandIndices, LVComp.expectedCost, LVComp.ofComp]⟩
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hcur := buildBandIndex_expectedCost_le ht S anchors[k] (hpos _ (List.getElem_mem hk)) (qds ⟨k, hk⟩)
    let PrevT := ∀ b' : Fin anchors.length, b'.val < k → BandIndex (qds b').Q.n (ellParam t + 1)
    let CurT := BandIndex (qds ⟨k, hk⟩).Q.n (ellParam t + 1)
    refine ⟨?_, ?_⟩
    · intro b hb
      unfold buildAllBandIndices
      rw [valPMF_seq]
      simp_rw [valPMF_seq, valPMF_ofComp, Comp.pure_val]
      dsimp only [LVComp.pmfMap]
      rw [PMF.bind_bind]
      by_cases hlt : b.val < k
      · have hconst : ∀ prev : PrevT,
            ((valPMF (buildBandIndex S anchors[k] (hpos _ (List.getElem_mem hk)) (qds ⟨k, hk⟩))).bind
              fun cur => PMF.pure (fun (b' : Fin anchors.length) (hb' : b'.val < k + 1) =>
                if hlt' : b'.val < k then prev b' hlt'
                else cast (by rw [show b' = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]) cur)).bind
              (fun arr => PMF.pure (arr b hb)) =
            PMF.pure (prev b hlt) := by
          intro prev
          rw [PMF.bind_bind]
          simp_rw [PMF.pure_bind]
          have hsimp : (fun cur : CurT => PMF.pure (if hlt' : b.val < k then prev b hlt'
              else cast (by rw [show b = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]) cur)) =
              fun _ => PMF.pure (prev b hlt) := by
            funext _; simp [hlt]
          rw [hsimp]
          ext y
          rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        simp_rw [hconst]
        exact hih.1 b hlt
      · have hbeq : b = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hbeq
        have hconst : ∀ prev : PrevT,
            ((valPMF (buildBandIndex S anchors[k] (hpos _ (List.getElem_mem hk)) (qds ⟨k, hk⟩))).bind
              fun cur => PMF.pure (fun (b' : Fin anchors.length) (hb' : b'.val < k + 1) =>
                if hlt' : b'.val < k then prev b' hlt'
                else cast (by rw [show b' = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]) cur)).bind
              (fun arr => PMF.pure (arr ⟨k, hk⟩ hb)) =
            valPMF (buildBandIndex S anchors[k] (hpos _ (List.getElem_mem hk)) (qds ⟨k, hk⟩)) := by
          intro prev
          rw [PMF.bind_bind]
          simp_rw [PMF.pure_bind]
          have hsimp : (fun cur : CurT =>
              PMF.pure (if hlt' : k < k then prev ⟨k, hk⟩ hlt'
                else cast (by rfl) cur)) = fun cur => PMF.pure cur := by
            funext cur; simp
          rw [hsimp, PMF.bind_pure]
        simp_rw [hconst]
        ext y
        rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · unfold buildAllBandIndices
      rw [seq_expectedCost_exact]
      have hinner : ∀ prev : PrevT,
          LVComp.expectedCost (LVComp.seq
            (buildBandIndex S anchors[k] (hpos _ (List.getElem_mem hk)) (qds ⟨k, hk⟩)) fun cur =>
              LVComp.ofComp (Comp.pure fun (b : Fin anchors.length) (hb : b.val < k + 1) =>
                if hlt : b.val < k then prev b hlt
                else cast (by rw [show b = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]) cur)) ≤
          20000 * (((qds ⟨k, hk⟩).Q.n + (qds ⟨k, hk⟩).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
            1500 * (uParam t : ENNReal) ^ 2 + 1200 := by
        intro prev
        rw [seq_expectedCost_exact]
        have hz : ∀ cur : CurT, LVComp.expectedCost (LVComp.ofComp (Comp.pure fun (b : Fin anchors.length) (hb : b.val < k + 1) =>
            if hlt : b.val < k then prev b hlt
            else cast (by rw [show b = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]) cur)) = 0 := by
          intro _; simp [LVComp.expectedCost, LVComp.ofComp]
        simp_rw [hz, mul_zero, tsum_zero, add_zero]
        exact hcur
      have hsum_step :
          (∑ b : Fin anchors.length,
            if b.val < k + 1 then
              20000 * (((qds b).Q.n + (qds b).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
                1500 * (uParam t : ENNReal) ^ 2 + 1200
            else 0) =
          (∑ b : Fin anchors.length,
            if b.val < k then
              20000 * (((qds b).Q.n + (qds b).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
                1500 * (uParam t : ENNReal) ^ 2 + 1200
            else 0) +
          (20000 * (((qds ⟨k, hk⟩).Q.n + (qds ⟨k, hk⟩).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
            1500 * (uParam t : ENNReal) ^ 2 + 1200) := by
        have hsp : ∀ b : Fin anchors.length,
            (if b.val < k + 1 then
              20000 * (((qds b).Q.n + (qds b).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
                1500 * (uParam t : ENNReal) ^ 2 + 1200
             else 0) =
            (if b.val < k then
              20000 * (((qds b).Q.n + (qds b).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
                1500 * (uParam t : ENNReal) ^ 2 + 1200
             else 0) +
            (if b = ⟨k, hk⟩ then
              20000 * (((qds ⟨k, hk⟩).Q.n + (qds ⟨k, hk⟩).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
                1500 * (uParam t : ENNReal) ^ 2 + 1200
             else 0) := by
          intro b
          by_cases hlt : b.val < k
          · have hne : b ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hlt1 : b.val < k + 1 := by omega
            simp [hlt, hne, hlt1]
          · by_cases heq : b = ⟨k, hk⟩
            · subst heq; simp
            · have hnot1 : ¬ b.val < k + 1 := by
                have : b.val ≠ k := fun h => heq (Fin.ext h)
                omega
              simp [hlt, heq, hnot1]
        simp_rw [hsp]; rw [Finset.sum_add_distrib]; simp
      rw [hsum_step]
      calc _ ≤ LVComp.expectedCost (buildAllBandIndices S anchors hpos qds k (by omega)) +
              ∑' prev, valPMF (buildAllBandIndices S anchors hpos qds k (by omega)) prev *
                (20000 * (((qds ⟨k, hk⟩).Q.n + (qds ⟨k, hk⟩).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
                  1500 * (uParam t : ENNReal) ^ 2 + 1200) :=
            add_le_add le_rfl (ENNReal.tsum_le_tsum fun prev => mul_le_mul_of_nonneg_left (hinner prev) zero_le)
        _ = LVComp.expectedCost (buildAllBandIndices S anchors hpos qds k (by omega)) + _ := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ _ := add_le_add hih.2 le_rfl

/-- Concatenate band tables into a single flat table `fullTable : List ℝ` together with
per-band offsets `offsets : Fin B → ℕ`, in `O(B + fullTable.length)` operations. -/
private def concatTables {B : ℕ} (tbls : Fin B → List ℝ) :
    Comp (List ℝ × (Fin B → ℕ)) :=
  let full : List ℝ := (List.finRange B).flatMap tbls
  let offs : Fin B → ℕ := fun b =>
    ((List.finRange B).take b.val |>.map (fun i => (tbls i).length)).sum
  Comp.emitN .arrayWrite (2 * B + full.length) (full, offs)

private theorem concatTables_spec {B : ℕ} (tbls : Fin B → List ℝ) :
    let res := (concatTables tbls).val
    res.1.length = ∑ b : Fin B, (tbls b).length ∧
    (∀ (b : Fin B) (i : ℕ) (hi : i < (tbls b).length),
      ∃ hlt : res.2 b + i < res.1.length,
        res.1[res.2 b + i]'hlt = (tbls b)[i]'hi) ∧
    (concatTables tbls).cost ≤ 2 * B + ∑ b : Fin B, (tbls b).length := by
  -- Helper: indexing into `l.flatMap f` at split point `b`.
  have hlen : ((List.finRange B).flatMap tbls).length = ∑ b : Fin B, (tbls b).length := by
    rw [List.length_flatMap]
    clear * -
    induction B with
    | zero => simp
    | succ n ihn =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ,
        ← ihn (fun b => tbls b.succ)]
      rfl
  have hget : ∀ (b : Fin B) (i : ℕ) (hi : i < (tbls b).length),
      ∃ hlt : (((List.finRange B).take b.val).map (fun j => (tbls j).length)).sum + i <
          ((List.finRange B).flatMap tbls).length,
        ((List.finRange B).flatMap tbls)[
          (((List.finRange B).take b.val).map (fun j => (tbls j).length)).sum + i]'hlt =
          (tbls b)[i]'hi := by
    intro b i hi
    have hsplit : List.finRange B =
        (List.finRange B).take b.val ++ b :: (List.finRange B).drop (b.val + 1) := by
      have h1 := (List.take_append_drop b.val (List.finRange B)).symm
      have hdrop : (List.finRange B).drop b.val = b :: (List.finRange B).drop (b.val + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact b.isLt)]
        simp
      rw [← hdrop]; exact h1
    have hfm : (List.finRange B).flatMap tbls =
        ((List.finRange B).take b.val).flatMap tbls ++
        tbls b ++ ((List.finRange B).drop (b.val + 1)).flatMap tbls := by
      conv_lhs => rw [hsplit]
      simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hpre_len : (((List.finRange B).take b.val).flatMap tbls).length =
        (((List.finRange B).take b.val).map (fun j => (tbls j).length)).sum :=
      List.length_flatMap
    have hlt : (((List.finRange B).take b.val).map (fun j => (tbls j).length)).sum + i <
        ((List.finRange B).flatMap tbls).length := by
      rw [hfm, List.length_append, List.length_append, hpre_len]; omega
    refine ⟨hlt, ?_⟩
    have hget_app : ∀ (L1 L2 L3 : List ℝ) (k : ℕ) (hk : k < L2.length),
        (L1 ++ L2 ++ L3)[L1.length + k]'(by simp; omega) = L2[k]'hk := by
      intro L1 L2 L3 k hk
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    have hres := hget_app (((List.finRange B).take b.val).flatMap tbls) (tbls b)
      (((List.finRange B).drop (b.val + 1)).flatMap tbls) i hi
    simpa only [hfm, hpre_len] using hres
  unfold concatTables
  simp only [Comp.emitN_val, Comp.emitN_cost]
  exact ⟨hlen, hget, by rw [hlen]⟩

/-- Answer all `h` distinct-endpoint demands `Q` in `O(h)` operations using the merge-forest LCA
index and per-band partition-tree LCA indices. -/
private noncomputable def answerDemandsAux {t B : ℕ} (L : ℕ)
    (mergeF : RootedForest (2 * t)) (mergeIdx : TreeQueryIndex mergeF)
    (mergeBand : Fin (2 * t) → ℕ)
    (qds_n : Fin B → ℕ)
    (compMaps : ∀ b : Fin B, Fin t → Option (Fin (qds_n b)))
    (bandIdxs : ∀ b : Fin B, BandIndex (qds_n b) L)
    (fullTable : List ℝ)
    (offsets : Fin B → ℕ)
    (Q : List (Fin t × Fin t)) :
    ∀ (k : ℕ), k ≤ Q.length →
      Comp (Fin k → Option (Fin fullTable.length))
  | 0, _ => Comp.pure (fun i => Fin.elim0 i)
  | k + 1, hk =>
    Comp.bind (answerDemandsAux L mergeF mergeIdx mergeBand qds_n compMaps bandIdxs fullTable offsets Q k (by omega)) fun prev =>
    let p := Q[k]'(by omega)
    Comp.bind (mergeIdx.queryLCA ⟨p.1.val, by have := p.1.isLt; omega⟩ ⟨p.2.val, by have := p.2.isLt; omega⟩) fun mOpt =>
    match mOpt with
    | none =>
      Comp.pure (fun i => if hi : i.val < k then prev ⟨i.val, hi⟩ else none)
    | some m =>
      let bNat := mergeBand m
      if hb : bNat < B then
        let b : Fin B := ⟨bNat, hb⟩
        match compMaps b p.1, compMaps b p.2 with
        | some x', some y' =>
          Comp.bind ((bandIdxs b).tq.queryLCA
            ⟨L * qds_n b + x'.val, mul_add_lt_succ_mul x'.isLt⟩
            ⟨L * qds_n b + y'.val, mul_add_lt_succ_mul y'.isLt⟩) fun nOpt =>
          Comp.emit .wordAdd (fun i =>
            if hi : i.val < k then prev ⟨i.val, hi⟩
            else
              match nOpt with
              | none => none
              | some node =>
                if hlt : offsets b + node.val < fullTable.length then
                  some ⟨offsets b + node.val, hlt⟩
                else none)
        | _, _ =>
          Comp.pure (fun i => if hi : i.val < k then prev ⟨i.val, hi⟩ else none)
      else
        Comp.pure (fun i => if hi : i.val < k then prev ⟨i.val, hi⟩ else none)

private theorem answerDemandsAux_spec {t B : ℕ} (L : ℕ)
    (mergeF : RootedForest (2 * t)) (mergeIdx : TreeQueryIndex mergeF)
    (mergeBand : Fin (2 * t) → ℕ)
    (qds_n : Fin B → ℕ)
    (compMaps : ∀ b : Fin B, Fin t → Option (Fin (qds_n b)))
    (bandIdxs : ∀ b : Fin B, BandIndex (qds_n b) L)
    (fullTable : List ℝ)
    (offsets : Fin B → ℕ)
    (Q : List (Fin t × Fin t)) :
    ∀ (k : ℕ) (hk : k ≤ Q.length),
      let res := (answerDemandsAux L mergeF mergeIdx mergeBand qds_n compMaps bandIdxs fullTable offsets Q k hk).val
      (∀ i : Fin k,
        let p := Q[i.val]'(by omega)
        res i =
          match mergeF.lca ⟨p.1.val, by have := p.1.isLt; omega⟩ ⟨p.2.val, by have := p.2.isLt; omega⟩ with
          | none => none
          | some m =>
            if hb : mergeBand m < B then
              let b : Fin B := ⟨mergeBand m, hb⟩
              match compMaps b p.1, compMaps b p.2 with
              | some x', some y' =>
                match (bandIdxs b).forest.lca
                    ⟨L * qds_n b + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                    ⟨L * qds_n b + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
                | none => none
                | some node =>
                  if hlt : offsets b + node.val < fullTable.length then
                    some ⟨offsets b + node.val, hlt⟩
                  else none
              | _, _ => none
            else none) ∧
      (answerDemandsAux L mergeF mergeIdx mergeBand qds_n compMaps bandIdxs fullTable offsets Q k hk).cost ≤
        45 * k := by
  intro k
  induction k with
  | zero => intro _; simp [answerDemandsAux]
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hq1_val := mergeIdx.queryLCA_val
      ⟨(Q[k]'(by omega)).1.val, by have := (Q[k]'(by omega)).1.isLt; omega⟩
      ⟨(Q[k]'(by omega)).2.val, by have := (Q[k]'(by omega)).2.isLt; omega⟩
    have hq1_c := mergeIdx.queryLCA_cost_le
      ⟨(Q[k]'(by omega)).1.val, by have := (Q[k]'(by omega)).1.isLt; omega⟩
      ⟨(Q[k]'(by omega)).2.val, by have := (Q[k]'(by omega)).2.isLt; omega⟩
    dsimp only
    unfold answerDemandsAux
    simp only [Comp.bind_val', Comp.bind_cost', hq1_val]
    cases hm : mergeF.lca
        ⟨(Q[k]'(by omega)).1.val, by have := (Q[k]'(by omega)).1.isLt; omega⟩
        ⟨(Q[k]'(by omega)).2.val, by have := (Q[k]'(by omega)).2.isLt; omega⟩ with
    | none =>
      simp only [Comp.pure_val, Comp.pure_cost, add_zero]
      refine ⟨fun i => ?_, by have := hih.2; omega⟩
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]; exact hih.1 ⟨i.val, hi⟩
      · have hieq : i.val = k := by omega
        simp only [hi, ↓reduceDIte, hieq]; rw [hm, dif_neg (Nat.lt_irrefl k)]
    | some m =>
      by_cases hb : mergeBand m < B
      · simp only [hb, ↓reduceDIte]
        let b : Fin B := ⟨mergeBand m, hb⟩
        cases hx : compMaps b (Q[k]'(by omega)).1 with
        | none =>
          simp only [Comp.pure_val, Comp.pure_cost, add_zero]
          refine ⟨fun i => ?_, by have := hih.2; omega⟩
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte]; exact hih.1 ⟨i.val, hi⟩
          · have hieq : i.val = k := by omega
            simp only [hi, ↓reduceDIte, hieq]; rw [hm]; simp [hb, b, hx]
        | some x' =>
          cases hy : compMaps b (Q[k]'(by omega)).2 with
          | none =>
            simp only [Comp.pure_val, Comp.pure_cost, add_zero]
            refine ⟨fun i => ?_, by have := hih.2; omega⟩
            by_cases hi : i.val < k
            · simp only [hi, ↓reduceDIte]; exact hih.1 ⟨i.val, hi⟩
            · have hieq : i.val = k := by omega
              simp only [hi, ↓reduceDIte, hieq]; rw [hm]; simp [hb, b, hx, hy]
          | some y' =>
            have hq2_val := (bandIdxs b).tq.queryLCA_val
              ⟨L * qds_n b + x'.val, mul_add_lt_succ_mul x'.isLt⟩
              ⟨L * qds_n b + y'.val, mul_add_lt_succ_mul y'.isLt⟩
            have hq2_c := (bandIdxs b).tq.queryLCA_cost_le
              ⟨L * qds_n b + x'.val, mul_add_lt_succ_mul x'.isLt⟩
              ⟨L * qds_n b + y'.val, mul_add_lt_succ_mul y'.isLt⟩
            dsimp only [b] at hq2_val hq2_c
            simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, hq2_val]
            refine ⟨fun i => ?_, by have := hih.2; omega⟩
            by_cases hi : i.val < k
            · simp only [hi, ↓reduceDIte]; exact hih.1 ⟨i.val, hi⟩
            · have hieq : i.val = k := by omega
              simp only [hi, ↓reduceDIte, hieq]; rw [hm]; simp only [hb, ↓reduceDIte]
              dsimp only [b] at hx hy ⊢
              rw [hx, hy, dif_neg (Nat.lt_irrefl k)]
      · simp only [hb, ↓reduceDIte, Comp.pure_val, Comp.pure_cost, add_zero]
        refine ⟨fun i => ?_, by have := hih.2; omega⟩
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte]; exact hih.1 ⟨i.val, hi⟩
        · have hieq : i.val = k := by omega
          simp only [hi, ↓reduceDIte, hieq]; rw [hm]; simp [hb]

/-- Deterministic preprocessing bundle for Algorithm 5 (`estimateSample`):
band anchors, Kruskal merge forest + LCA index, band quotients, and all structural invariants. -/
private structure EstPre {t : ℕ} (S : SampleGraph t) where
  anchors : List ℝ
  anchors_len_le : anchors.length ≤ S.E.card
  anchors_pos : ∀ a ∈ anchors, 0 < a
  anchors_step : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1]
  mf : MergeForestData t
  tqMf : TreeQueryIndex mf.forest
  qds : ∀ b : Fin anchors.length, QuotientData S anchors[b.val]
  sameComp_iff : ∀ x y : Fin t,
    mf.forest.sameComponent ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ ↔
    SubReachable S.E x y
  conn_info : ∀ (x y : Fin t), x ≠ y → SubReachable S.E x y →
    ∃ (m : Fin (2 * t)) (hb : mf.mergeBand m < anchors.length)
      (x' y' : Fin (qds ⟨mf.mergeBand m, hb⟩).Q.n) (d dS : ℝ),
      mf.forest.lca ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ = some m ∧
      (qds ⟨mf.mergeBand m, hb⟩).compMap x = some x' ∧
      (qds ⟨mf.mergeBand m, hb⟩).compMap y = some y' ∧
      x' ≠ y' ∧
      (qds ⟨mf.mergeBand m, hb⟩).Q.Reachable x' y' ∧
      (qds ⟨mf.mergeBand m, hb⟩).Q.dist x' y' = (d : WithTop ℝ) ∧
      dSub S.E S.w x y = (dS : WithTop ℝ) ∧
      anchors[mf.mergeBand m]'hb ≤ d ∧ d ≤ dS ∧
      dS ≤ d + anchors[mf.mergeBand m]'hb
  sum_q : (∑ b : Fin anchors.length, ((qds b).Q.n + (qds b).Q.m)) ≤ 15 * S.E.card
  sum_v : (∑ b : Fin anchors.length, (qds b).Q.n) ≤ 10 * S.E.card

private theorem estimateSample_sum_v {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1])
    (qds : ∀ b : Fin anchors.length, QuotientData S anchors[b.val]) :
    (∑ b : Fin anchors.length, (qds b).Q.n) ≤ 10 * S.E.card := by
  have hsum_m : (∑ b : Fin anchors.length, (qds b).Q.m) ≤ 5 * S.E.card := by
    have hT2 : (2 : ℝ) ≤ (TParam t : ℝ) := by
      have := TParam_ge (t := t); exact_mod_cast (show 2 ≤ TParam t by omega)
    calc ∑ b : Fin anchors.length, (qds b).Q.m
        ≤ ∑ b : Fin anchors.length,
            (S.E.filter fun e => anchors[b.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[b.val]).card :=
          Finset.sum_le_sum fun b _ => (qds b).m_le_window
      _ = ∑ b : Fin anchors.length, ∑ e ∈ S.E,
            if anchors[b.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
               S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[b.val] then 1 else 0 :=
          Finset.sum_congr rfl fun b _ => by rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ e ∈ S.E, ∑ b : Fin anchors.length,
            if anchors[b.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
               S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[b.val] then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ S.E, 5 := Finset.sum_le_sum fun e he => by
          rw [Finset.sum_boole, Nat.cast_id]
          exact card_bands_containing_weight_le_five hT2 (S.w_pos e he) hpos hstep
      _ = 5 * S.E.card := by simp [mul_comm]
  calc ∑ b : Fin anchors.length, (qds b).Q.n
      ≤ ∑ b : Fin anchors.length, 2 * (qds b).Q.m :=
        Finset.sum_le_sum fun b _ => (qds b).v_le_two_m
    _ = 2 * ∑ b : Fin anchors.length, (qds b).Q.m := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (5 * S.E.card) := Nat.mul_le_mul_left 2 hsum_m
    _ = 10 * S.E.card := by ring

/-- Deterministic preprocessing for Algorithm 5 in `O((t + |E(S)|) * log^3(t + 2))` ops. -/
private noncomputable def estimatePre {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t) : Comp (EstPre S) :=
  let sortComp := mergeSortComp (fun p : Fin t × Fin t => S.w s(p.1, p.2)) S.edgeList
  let sortedEdges := sortComp.val
  have hperm_s : sortedEdges.Perm S.edgeList := mergeSortComp_perm _ _
  have hsort_s : sortedEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)) :=
    mergeSortComp_sorted _ _
  let bandComp := partitionBands S sortedEdges
  let bandRes := bandComp.val
  have hband := partitionBands_spec ht S sortedEdges hperm_s hsort_s
  have hperm_a : (bandRes.assigned.map Prod.snd).Perm S.edgeList := by
    rw [hband.2.1]; exact hperm_s
  have hsort_a : bandRes.assigned.Pairwise (fun a b => S.w s(a.2.1, a.2.2) ≤ S.w s(b.2.1, b.2.2)) := by
    have := hsort_s; rw [← hband.2.1, List.pairwise_map] at this; exact this
  let mfComp := buildMergeForest S bandRes.assigned hperm_a hsort_a
  let mf := mfComp.val
  have hmf := buildMergeForest_spec S bandRes.assigned hperm_a hsort_a
  let tqMfComp := buildTreeQueries mf.forest
  let tqMf := tqMfComp.val
  let qdsComp := buildAllQuotients ht S sortedEdges hperm_s hsort_s
    bandRes.anchors hband.2.2.1 hband.2.2.2.1 mf.forestEdges hmf.2.2.2.1 hmf.2.2.2.2.2.1
  let qds := qdsComp.val
  have hconn : ∀ (x y : Fin t), x ≠ y → SubReachable S.E x y →
      ∃ (m : Fin (2 * t)) (hb : mf.mergeBand m < bandRes.anchors.length)
        (x' y' : Fin (qds ⟨mf.mergeBand m, hb⟩).Q.n) (d dS : ℝ),
        mf.forest.lca ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ = some m ∧
        (qds ⟨mf.mergeBand m, hb⟩).compMap x = some x' ∧
        (qds ⟨mf.mergeBand m, hb⟩).compMap y = some y' ∧
        x' ≠ y' ∧
        (qds ⟨mf.mergeBand m, hb⟩).Q.Reachable x' y' ∧
        (qds ⟨mf.mergeBand m, hb⟩).Q.dist x' y' = (d : WithTop ℝ) ∧
        dSub S.E S.w x y = (dS : WithTop ℝ) ∧
        bandRes.anchors[mf.mergeBand m]'hb ≤ d ∧ d ≤ dS ∧
        dS ≤ d + bandRes.anchors[mf.mergeBand m]'hb := by
    intro x y hxy hreach
    have hsame : mf.forest.sameComponent ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ :=
      (hmf.1 x y).mpr hreach
    have hne_none : mf.forest.lca ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ ≠ none := by
      rw [ne_eq, mf.forest.lca_eq_none_iff]; exact not_not.mpr hsame
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne_none
    obtain ⟨_, _, hle_β, hnot_lt_β, q, hq_mem, hq_band, hq_w⟩ := hmf.2.1 x y m hxy hm
    obtain ⟨hb0, ha_lo, ha_hi⟩ := hband.2.2.2.2.1 q hq_mem
    have hb : mf.mergeBand m < bandRes.anchors.length := hq_band ▸ hb0
    have hanc_eq : bandRes.anchors[q.1]'hb0 = bandRes.anchors[mf.mergeBand m]'hb := by congr 1
    rw [hanc_eq, hq_w] at ha_lo ha_hi
    have ha_pos : 0 < bandRes.anchors[mf.mergeBand m]'hb := hband.2.2.1 _ (List.getElem_mem hb)
    obtain ⟨x', y', d, dS, hcx, hcy, hxy', hqr, hqd, hdS, haβ, hβd, hddS, hdS_le⟩ :=
      lem_quotlift ht S hxy ha_pos ha_lo ha_hi hle_β hnot_lt_β (qds ⟨mf.mergeBand m, hb⟩)
    exact ⟨m, hb, x', y', d, dS, hm, hcx, hcy, hxy', hqr, hqd, hdS, haβ.trans hβd, hddS, hdS_le⟩
  Comp.bind sortComp fun _ =>
  Comp.bind bandComp fun _ =>
  Comp.bind mfComp fun _ =>
  Comp.bind tqMfComp fun _ =>
  Comp.bind qdsComp fun _ =>
    Comp.pure
      { anchors := bandRes.anchors
        anchors_len_le := hband.1
        anchors_pos := hband.2.2.1
        anchors_step := hband.2.2.2.1
        mf := mf
        tqMf := tqMf
        qds := qds
        sameComp_iff := hmf.1
        conn_info := hconn
        sum_q := sum_quotient_sizes_le ht S bandRes.anchors hband.2.2.1 hband.2.2.2.1 qds
        sum_v := estimateSample_sum_v ht S bandRes.anchors hband.2.2.1 hband.2.2.2.1 qds }

private theorem estimatePre_cost_le {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t) :
    (estimatePre ht S).cost ≤ 3000 * ((t + S.E.card) * (uParam t) ^ 3) := by
  set sortComp := mergeSortComp (fun p : Fin t × Fin t => S.w s(p.1, p.2)) S.edgeList
  set sortedEdges := sortComp.val
  have hperm_s : sortedEdges.Perm S.edgeList := mergeSortComp_perm _ _
  have hsort_s : sortedEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)) :=
    mergeSortComp_sorted _ _
  set bandComp := partitionBands S sortedEdges
  set bandRes := bandComp.val
  have hband := partitionBands_spec ht S sortedEdges hperm_s hsort_s
  have hperm_a : (bandRes.assigned.map Prod.snd).Perm S.edgeList := by rw [hband.2.1]; exact hperm_s
  have hsort_a : bandRes.assigned.Pairwise (fun a b => S.w s(a.2.1, a.2.2) ≤ S.w s(b.2.1, b.2.2)) := by
    have := hsort_s; rw [← hband.2.1, List.pairwise_map] at this; exact this
  set mfComp := buildMergeForest S bandRes.assigned hperm_a hsort_a
  set mf := mfComp.val
  have hmf := buildMergeForest_spec S bandRes.assigned hperm_a hsort_a
  set tqMfComp := buildTreeQueries mf.forest
  set qdsComp := buildAllQuotients ht S sortedEdges hperm_s hsort_s
    bandRes.anchors hband.2.2.1 hband.2.2.2.1 mf.forestEdges hmf.2.2.2.1 hmf.2.2.2.2.2.1
  have hu2 : 2 ≤ uParam t := uParam_ge_two ht
  have hSE_le_t2 : S.E.card ≤ t * t := by
    have hsub : S.E ⊆ Finset.univ.image (fun p : Fin t × Fin t => s(p.1, p.2)) := by
      intro e he
      obtain ⟨p, _, rfl⟩ := (S.mem_E_iff e).mp he
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
    calc S.E.card ≤ (Finset.univ.image (fun p : Fin t × Fin t => s(p.1, p.2))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin t × Fin t)).card := Finset.card_image_le
      _ = t * t := by simp
  have hclog_E : Nat.clog 2 (S.E.card + 2) ≤ 2 * uParam t := by
    have hpow : t + 2 ≤ 2 ^ uParam t := Nat.le_pow_clog (by norm_num) (t + 2)
    have hsq : S.E.card + 2 ≤ 2 ^ (2 * uParam t) := by
      have h1 : (t + 2) ^ 2 ≤ (2 ^ uParam t) ^ 2 := Nat.pow_le_pow_left hpow 2
      rw [← pow_mul, mul_comm (uParam t) 2] at h1
      nlinarith
    exact Nat.clog_le_of_le_pow hsq
  have hc1 : sortComp.cost ≤ 3 * Nat.clog 2 (S.E.card + 2) * S.E.card := by
    simpa [S.edgeList_length] using mergeSortComp_cost_le (fun p : Fin t × Fin t => S.w s(p.1, p.2)) S.edgeList
  have hc1' : sortComp.cost ≤ 6 * (S.E.card * uParam t) := by
    have h1 : 3 * Nat.clog 2 (S.E.card + 2) ≤ 6 * uParam t := by omega
    calc sortComp.cost ≤ (6 * uParam t) * S.E.card := hc1.trans (Nat.mul_le_mul_right _ h1)
      _ = 6 * (S.E.card * uParam t) := by ring
  have hc2 : bandComp.cost ≤ (uParam t + 6) * S.E.card := hband.2.2.2.2.2
  have hc3 : mfComp.cost ≤ 14 * S.E.card + 13 * t + 2 * t * Nat.clog 2 (t + 1) := hmf.2.2.2.2.2.2
  have hclog_t1 : Nat.clog 2 (t + 1) ≤ uParam t := Nat.clog_mono_right 2 (by omega)
  have hc3' : mfComp.cost ≤ 14 * S.E.card + 13 * t + 2 * (t * uParam t) := by
    have h1 : 2 * t * Nat.clog 2 (t + 1) ≤ 2 * (t * uParam t) := by
      calc 2 * t * Nat.clog 2 (t + 1) ≤ 2 * t * uParam t := Nat.mul_le_mul_left _ hclog_t1
        _ = 2 * (t * uParam t) := by ring
    omega
  have hc4 : tqMfComp.cost ≤ 1100 * (2 * t + 1) := buildTreeQueries_cost_le mf.forest
  have hc5 : qdsComp.cost ≤ 150 * (t + S.E.card) * uParam t :=
    buildAllQuotients_cost_le ht S sortedEdges hperm_s hsort_s bandRes.anchors hband.1
      hband.2.2.1 hband.2.2.2.1 mf.forestEdges hmf.2.2.2.2.1 hmf.2.2.2.1 hmf.2.2.2.2.2.1
  have hu3 : uParam t ≤ (uParam t) ^ 3 := by
    calc uParam t = uParam t * 1 := (mul_one _).symm
      _ ≤ uParam t * (uParam t) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (uParam t) ^ 3 := by ring
  have h1_u3 : 1 ≤ (uParam t) ^ 3 := by nlinarith
  have hX1 : (t + S.E.card) * uParam t ≤ (t + S.E.card) * (uParam t) ^ 3 := Nat.mul_le_mul_left _ hu3
  have hX2 : t + S.E.card ≤ (t + S.E.card) * (uParam t) ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
  have hX3 : 1 ≤ (t + S.E.card) * (uParam t) ^ 3 := by
    have : 2 ≤ t + S.E.card := by omega
    exact le_trans (by omega : 1 ≤ t + S.E.card) hX2
  have hdist1 : (t + S.E.card) * uParam t = t * uParam t + S.E.card * uParam t := Nat.add_mul _ _ _
  have hdist2 : (uParam t + 6) * S.E.card = S.E.card * uParam t + 6 * S.E.card := by ring
  have hdist3 : 150 * (t + S.E.card) * uParam t = 150 * ((t + S.E.card) * uParam t) := by ring
  unfold estimatePre
  simp only [Comp.bind_cost', Comp.pure_cost, add_zero]
  change sortComp.cost + (bandComp.cost + (mfComp.cost + (tqMfComp.cost + qdsComp.cost))) ≤ _
  omega

/-- **Algorithm 5 (`estimateSample`)**:
Given a sample graph `S` on `t ≥ 2` vertices and `h` distinct-endpoint demands `Q`,
returns in `LVComp` a compact upper-bound table `table` of length `O(|E(S)| * log(t + 2))`
and an answer `ans : Fin h → Option (Fin table.length)` identifying disconnected pairs exactly
and bounding connected pairs unconditionally from above and within `256 * log^2(t + 2)` in
expectation. -/
noncomputable def estimateSample {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (Q : List (Fin t × Fin t)) (_hQ : ∀ p ∈ Q, p.1 ≠ p.2) :
    LVComp (EstimateOutput Q.length) :=
  LVComp.seq (LVComp.ofComp (estimatePre ht S)) fun p =>
  LVComp.seq (buildAllBandIndices S p.anchors p.anchors_pos p.qds p.anchors.length (le_refl _)) fun bandIdxsRaw =>
    let bandIdxs : ∀ b : Fin p.anchors.length, BandIndex (p.qds b).Q.n (ellParam t + 1) :=
      fun b => bandIdxsRaw b b.isLt
    let catComp := concatTables (fun b => (bandIdxs b).table)
    let fullTable := catComp.val.1
    let offsets := catComp.val.2
    let ansComp := answerDemandsAux (ellParam t + 1) p.mf.forest p.tqMf p.mf.mergeBand
      (fun b => (p.qds b).Q.n) (fun b => (p.qds b).compMap) bandIdxs fullTable offsets Q Q.length (le_refl _)
    LVComp.ofComp (
      Comp.bind catComp fun _ =>
      Comp.bind ansComp fun ans =>
        Comp.pure (⟨fullTable, ans⟩ : EstimateOutput Q.length))

private theorem estimateSample_alwaysCorrect {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (Q : List (Fin t × Fin t)) (hQ : ∀ p ∈ Q, p.1 ≠ p.2) :
    LVComp.AlwaysCorrect (estimateSample ht S Q hQ) (fun out =>
      out.table.length ≤ 70 * S.E.card * uParam t ∧
      ∀ i : Fin Q.length,
        let x := (Q[i.val]'i.isLt).1
        let y := (Q[i.val]'i.isLt).2
        (out.ans i = none ↔ ¬ SubReachable S.E x y) ∧
        (∀ idx : Fin out.table.length, out.ans i = some idx →
          0 < out.table[idx.val]'idx.isLt ∧
          dSub S.E S.w x y ≤ ((out.table[idx.val]'idx.isLt : ℝ) : WithTop ℝ))) := by
  set p := (estimatePre ht S).val
  set L := ellParam t + 1
  have hL_le : L ≤ 7 * uParam t := ellParam_add_one_le ht
  set allB := buildAllBandIndices S p.anchors p.anchors_pos p.qds p.anchors.length (le_refl _)
  have hallB := buildAllBandIndices_spec ht S p.anchors p.anchors_pos p.qds p.anchors.length (le_refl _)
  intro c hc
  unfold estimateSample at hc
  rw [mem_support_seq_iff] at hc
  obtain ⟨c0, hc0, c1, hc1, rfl⟩ := hc
  rw [mem_support_ofComp_iff] at hc0; subst hc0
  rw [mem_support_seq_iff] at hc1
  obtain ⟨c2, hc2, c3, hc3, rfl⟩ := hc1
  rw [mem_support_ofComp_iff] at hc3; subst hc3
  simp only [Comp.bind_val', Comp.pure_val]
  let bandIdxs : ∀ b : Fin p.anchors.length, BandIndex (p.qds b).Q.n L :=
    fun b => c2.val b b.isLt
  have hcat := concatTables_spec (fun b => (bandIdxs b).table)
  have hans := answerDemandsAux_spec L p.mf.forest p.tqMf p.mf.mergeBand
    (fun b => (p.qds b).Q.n) (fun b => (p.qds b).compMap) bandIdxs
    (concatTables (fun b => (bandIdxs b).table)).val.1
    (concatTables (fun b => (bandIdxs b).table)).val.2 Q Q.length (le_refl _)
  have hband_sup : ∀ b : Fin p.anchors.length,
      ∃ cb : Comp (BandIndex (p.qds b).Q.n (ellParam t + 1)),
        cb ∈ (buildBandIndex S p.anchors[b.val]
          (p.anchors_pos _ (List.getElem_mem b.isLt)) (p.qds b)).support ∧ cb.val = bandIdxs b := by
    intro b
    have hmem1 : bandIdxs b ∈ (LVComp.pmfMap (fun arr => arr b b.isLt) (valPMF allB)).support := by
      rw [LVComp.mem_support_pmfMap_iff]
      refine ⟨c2.val, ?_, rfl⟩
      unfold valPMF
      rw [LVComp.mem_support_pmfMap_iff]
      exact ⟨c2, hc2, rfl⟩
    rw [hallB.1 b b.isLt] at hmem1
    unfold valPMF at hmem1
    rw [LVComp.mem_support_pmfMap_iff] at hmem1
    exact hmem1
  constructor
  · change (concatTables (fun b => (bandIdxs b).table)).val.1.length ≤ 70 * S.E.card * uParam t
    rw [hcat.1]
    calc ∑ b : Fin p.anchors.length, (bandIdxs b).table.length
        = ∑ b : Fin p.anchors.length, L * (p.qds b).Q.n :=
          Finset.sum_congr rfl fun b _ => (bandIdxs b).table_len
      _ = L * ∑ b : Fin p.anchors.length, (p.qds b).Q.n := (Finset.mul_sum _ _ _).symm
      _ ≤ (7 * uParam t) * (10 * S.E.card) := Nat.mul_le_mul hL_le p.sum_v
      _ = 70 * S.E.card * uParam t := by ring
  · intro i
    set x := (Q[i.val]'i.isLt).1
    set y := (Q[i.val]'i.isLt).2
    have hansi := hans.1 i
    by_cases hreach : SubReachable S.E x y
    · obtain ⟨m, hb, x', y', d, dS, hm, hcx, hcy, hxy', hqr, hqd, hdS, _, _, hdS_le⟩ :=
        p.conn_info x y (hQ _ (List.getElem_mem i.isLt)) hreach
      let b : Fin p.anchors.length := ⟨p.mf.mergeBand m, hb⟩
      obtain ⟨cb, hcb_sup, hcb_val⟩ := hband_sup b
      have hbi := buildBandIndex_support ht S p.anchors[b.val]
        (p.anchors_pos _ (List.getElem_mem b.isLt)) (p.qds b) cb hcb_sup
      rw [hcb_val] at hbi
      obtain ⟨node, hnode, hnode_lt, hbound⟩ := hbi.2.2 x y x' y' d hxy' hqr hqd
      have hnode_tbl : node.val < (bandIdxs b).table.length := by rw [(bandIdxs b).table_len]; exact hnode_lt
      obtain ⟨hoff_lt, hoff_eq⟩ := hcat.2.1 b node.val hnode_tbl
      have hans_eq :
          (answerDemandsAux L p.mf.forest p.tqMf p.mf.mergeBand (fun b => (p.qds b).Q.n)
            (fun b => (p.qds b).compMap) bandIdxs
            (concatTables (fun b => (bandIdxs b).table)).val.1
            (concatTables (fun b => (bandIdxs b).table)).val.2 Q Q.length (le_refl _)).val i =
          some ⟨(concatTables (fun b => (bandIdxs b).table)).val.2 b + node.val, hoff_lt⟩ := by
        rw [hansi, hm]; simp only [hb, ↓reduceDIte]
        dsimp only [b, x, y, L] at hcx hcy hnode ⊢
        rw [hcx, hcy]; dsimp only; rw [hnode]; dsimp only; rw [dif_pos hoff_lt]
      refine ⟨by rw [hans_eq]; simp [hreach], fun idx hidx => ?_⟩
      rw [hans_eq] at hidx
      have hidx_eq := Option.some.inj hidx
      subst hidx_eq
      change (0 : ℝ) < (concatTables (fun b => (bandIdxs b).table)).val.1[_]'_ ∧
        dSub S.E S.w x y ≤ (((concatTables (fun b => (bandIdxs b).table)).val.1[_]'_ : ℝ) : WithTop ℝ)
      rw [hoff_eq, hdS]
      refine ⟨hbi.2.1 ⟨node.val, hnode_lt⟩, WithTop.coe_le_coe.mpr (hdS_le.trans hbound)⟩
    · have hlca_none : p.mf.forest.lca ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ = none := by
        rw [p.mf.forest.lca_eq_none_iff, p.sameComp_iff x y]; exact hreach
      have hans_none :
          (answerDemandsAux L p.mf.forest p.tqMf p.mf.mergeBand (fun b => (p.qds b).Q.n)
            (fun b => (p.qds b).compMap) bandIdxs
            (concatTables (fun b => (bandIdxs b).table)).val.1
            (concatTables (fun b => (bandIdxs b).table)).val.2 Q Q.length (le_refl _)).val i = none := by
        rw [hansi, hlca_none]
      exact ⟨by rw [hans_none]; simp [hreach], fun _ h => by rw [hans_none] at h; cases h⟩

private theorem estimateSample_boundOf_eq {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (Q : List (Fin t × Fin t)) (p : EstPre S)
    (i : Fin Q.length) (m : Fin (2 * t)) (hb : p.mf.mergeBand m < p.anchors.length)
    (x' y' : Fin (p.qds ⟨p.mf.mergeBand m, hb⟩).Q.n) (d : ℝ)
    (hm : p.mf.forest.lca ⟨(Q[i.val]'i.isLt).1.val, by have := (Q[i.val]'i.isLt).1.isLt; omega⟩
      ⟨(Q[i.val]'i.isLt).2.val, by have := (Q[i.val]'i.isLt).2.isLt; omega⟩ = some m)
    (hcx : (p.qds ⟨p.mf.mergeBand m, hb⟩).compMap (Q[i.val]'i.isLt).1 = some x')
    (hcy : (p.qds ⟨p.mf.mergeBand m, hb⟩).compMap (Q[i.val]'i.isLt).2 = some y')
    (hxy' : x' ≠ y') (hqr : (p.qds ⟨p.mf.mergeBand m, hb⟩).Q.Reachable x' y')
    (hqd : (p.qds ⟨p.mf.mergeBand m, hb⟩).Q.dist x' y' = (d : WithTop ℝ))
    (arr : ∀ b' : Fin p.anchors.length, b'.val < p.anchors.length →
      BandIndex (p.qds b').Q.n (ellParam t + 1))
    (harr : arr ∈ (valPMF (buildAllBandIndices S p.anchors p.anchors_pos p.qds p.anchors.length (le_refl _))).support) :
    let L := ellParam t + 1
    let b : Fin p.anchors.length := ⟨p.mf.mergeBand m, hb⟩
    let bandIdxs := fun b' : Fin p.anchors.length => arr b' b'.isLt
    let cat := (concatTables (fun b' => (bandIdxs b').table)).val
    let ans := (answerDemandsAux L p.mf.forest p.tqMf p.mf.mergeBand (fun b' => (p.qds b').Q.n)
      (fun b' => (p.qds b').compMap) bandIdxs cat.1 cat.2 Q Q.length (le_refl _)).val
    ENNReal.ofReal (EstimateOutput.boundOf ⟨cat.1, ans⟩ i) = ENNReal.ofReal (
      match (arr b b.isLt).forest.lca ⟨L * (p.qds b).Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                                      ⟨L * (p.qds b).Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
      | none => 0
      | some node => if hlt : node.val < (arr b b.isLt).table.length then (arr b b.isLt).table[node.val]'hlt else 0) := by
  dsimp only [EstimateOutput.boundOf]
  let L := ellParam t + 1
  let b : Fin p.anchors.length := ⟨p.mf.mergeBand m, hb⟩
  let bandIdxs := fun b' : Fin p.anchors.length => arr b' b'.isLt
  have hallB := buildAllBandIndices_spec ht S p.anchors p.anchors_pos p.qds p.anchors.length (le_refl _)
  have hcat := concatTables_spec (fun b' => (bandIdxs b').table)
  have hans := answerDemandsAux_spec L p.mf.forest p.tqMf p.mf.mergeBand (fun b' => (p.qds b').Q.n)
    (fun b' => (p.qds b').compMap) bandIdxs
    (concatTables (fun b' => (bandIdxs b').table)).val.1
    (concatTables (fun b' => (bandIdxs b').table)).val.2 Q Q.length (le_refl _)
  have hmem_b : arr b b.isLt ∈
      (valPMF (buildBandIndex S p.anchors[b.val]
        (p.anchors_pos _ (List.getElem_mem b.isLt)) (p.qds b))).support := by
    rw [← hallB.1 b b.isLt, LVComp.mem_support_pmfMap_iff]
    exact ⟨arr, harr, rfl⟩
  unfold valPMF at hmem_b
  rw [LVComp.mem_support_pmfMap_iff] at hmem_b
  obtain ⟨cb, hcb_sup, hcb_val⟩ := hmem_b
  have hbi := buildBandIndex_support ht S p.anchors[b.val]
    (p.anchors_pos _ (List.getElem_mem b.isLt)) (p.qds b) cb hcb_sup
  rw [hcb_val] at hbi
  obtain ⟨node, hnode, hnode_lt, _⟩ := hbi.2.2 (Q[i.val]'i.isLt).1 (Q[i.val]'i.isLt).2 x' y' d hxy' hqr hqd
  have hlt_b : node.val < (bandIdxs b).table.length := by rw [(bandIdxs b).table_len]; exact hnode_lt
  obtain ⟨hoff_lt, hoff_eq⟩ := hcat.2.1 b node.val hlt_b
  rw [hans.1 i, hm]
  simp only [hb, ↓reduceDIte]
  dsimp only [b, L] at hcx hcy hnode ⊢
  rw [hcx, hcy]; dsimp only; rw [hnode]; dsimp only; rw [dif_pos hoff_lt, dif_pos hlt_b]
  exact congrArg ENNReal.ofReal hoff_eq

private theorem estimateSample_expected_bound {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (Q : List (Fin t × Fin t)) (hQ : ∀ p ∈ Q, p.1 ≠ p.2)
    (i : Fin Q.length) (dS : ℝ)
    (hdS_eq : dSub S.E S.w (Q[i.val]'i.isLt).1 (Q[i.val]'i.isLt).2 = (dS : WithTop ℝ)) :
    (∑' c, estimateSample ht S Q hQ c * ENNReal.ofReal (c.val.boundOf i)) ≤
      ENNReal.ofReal (256 * (uParam t : ℝ) ^ 2 * dS) := by
  set p := (estimatePre ht S).val
  set L := ellParam t + 1
  set allB := buildAllBandIndices S p.anchors p.anchors_pos p.qds p.anchors.length (le_refl _)
  have hallB := buildAllBandIndices_spec ht S p.anchors p.anchors_pos p.qds p.anchors.length (le_refl _)
  set x := (Q[i.val]'i.isLt).1
  set y := (Q[i.val]'i.isLt).2
  have hreach : SubReachable S.E x y := by
    by_contra hnr
    rw [(dSub_eq_top_iff S.E S.w x y).mpr hnr] at hdS_eq
    exact WithTop.coe_ne_top hdS_eq.symm
  obtain ⟨m, hb, x', y', d, dS', hm, hcx, hcy, hxy', hqr, hqd, hdS', ha_le_d, hd_le_dS', _⟩ :=
    p.conn_info x y (hQ _ (List.getElem_mem i.isLt)) hreach
  have hdS_same : dS' = dS := WithTop.coe_inj.mp (hdS'.symm.trans hdS_eq)
  rw [hdS_same] at hd_le_dS'
  let b : Fin p.anchors.length := ⟨p.mf.mergeBand m, hb⟩
  let gBand : BandIndex (p.qds b).Q.n (ellParam t + 1) → ENNReal := fun bi => ENNReal.ofReal (
    match bi.forest.lca ⟨L * (p.qds b).Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                        ⟨L * (p.qds b).Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
    | none => 0
    | some node => if hlt : node.val < bi.table.length then bi.table[node.val]'hlt else 0)
  rw [tsum_valPMF_mul (estimateSample ht S Q hQ) (fun out => ENNReal.ofReal (out.boundOf i))]
  have hval_est :
      (∑' out : EstimateOutput Q.length,
        valPMF (estimateSample ht S Q hQ) out * ENNReal.ofReal (out.boundOf i)) =
      ∑' arr, valPMF allB arr * gBand (arr b b.isLt) := by
    unfold estimateSample
    rw [valPMF_seq, valPMF_ofComp, PMF.pure_bind, valPMF_seq]
    simp_rw [valPMF_ofComp, Comp.bind_val', Comp.pure_val]
    have hmap : ∀ {α β : Type} (p0 : PMF α) (φ : α → β) (ψ : β → ENNReal),
        (∑' y, (p0.bind fun a => PMF.pure (φ a)) y * ψ y) = ∑' a, p0 a * ψ (φ a) := by
      intro α β p0 φ ψ
      simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      congr 1; funext a
      rw [tsum_eq_single (φ a) (by intro y hy; rw [PMF.pure_apply, if_neg hy, mul_zero, zero_mul])]
      rw [PMF.pure_apply_self, mul_one]
    rw [hmap]
    refine tsum_congr fun arr => ?_
    by_cases h0 : valPMF allB arr = 0
    · change valPMF allB arr * _ = valPMF allB arr * _; simp [h0]
    · exact congrArg (valPMF allB arr * ·)
        (estimateSample_boundOf_eq ht S Q p i m hb x' y' d hm hcx hcy hxy' hqr hqd arr
          ((PMF.mem_support_iff _ _).mpr h0))
  rw [hval_est]
  have hmarg : (∑' arr, valPMF allB arr * gBand (arr b b.isLt)) =
      ∑' bi, valPMF (buildBandIndex S p.anchors[b.val]
        (p.anchors_pos _ (List.getElem_mem b.isLt)) (p.qds b)) bi * gBand bi := by
    rw [← hallB.1 b b.isLt]
    dsimp only [LVComp.pmfMap]
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    congr 1; funext arr
    rw [tsum_eq_single (arr b b.isLt) (by intro y hy; rw [PMF.pure_apply, if_neg hy, mul_zero, zero_mul])]
    rw [PMF.pure_apply_self, mul_one]
  rw [hmarg, ← tsum_valPMF_mul (buildBandIndex S p.anchors[b.val]
    (p.anchors_pos _ (List.getElem_mem b.isLt)) (p.qds b)) gBand]
  have hbb := buildBandIndex_expected_bound ht S p.anchors[b.val]
    (p.anchors_pos _ (List.getElem_mem b.isLt)) (p.qds b) x' y' d dS hxy' hqr hqd ha_le_d hd_le_dS'
  dsimp only at hbb
  refine (le_of_eq ?_).trans hbb
  refine tsum_congr fun c => ?_
  dsimp only [gBand, L]
  congr 1; congr 1
  cases c.val.forest.lca ⟨(ellParam t + 1) * (p.qds b).Q.n + x'.val, mul_add_lt_succ_mul x'.isLt⟩
                         ⟨(ellParam t + 1) * (p.qds b).Q.n + y'.val, mul_add_lt_succ_mul y'.isLt⟩ with
  | none => rfl
  | some node => by_cases hlt : node.val < c.val.table.length <;> simp [hlt]

private theorem estimateSample_expectedCost_le {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (Q : List (Fin t × Fin t)) (hQ : ∀ p ∈ Q, p.1 ≠ p.2) :
    LVComp.expectedCost (estimateSample ht S Q hQ) ≤
      400000 * ((Q.length : ENNReal) + ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3)) := by
  set p := (estimatePre ht S).val
  set L := ellParam t + 1
  have hL_le : L ≤ 7 * uParam t := ellParam_add_one_le ht
  have hu2 : 2 ≤ uParam t := uParam_ge_two ht
  set allB := buildAllBandIndices S p.anchors p.anchors_pos p.qds p.anchors.length (le_refl _)
  have hallB := buildAllBandIndices_spec ht S p.anchors p.anchors_pos p.qds p.anchors.length (le_refl _)
  unfold estimateSample
  rw [seq_expectedCost_exact, valPMF_ofComp, tsum_eq_single p (by
    intro u hu; rw [PMF.pure_apply, if_neg hu, zero_mul])]
  rw [PMF.pure_apply_self, one_mul, seq_expectedCost_exact]
  have hof : ∀ {α : Type} (c : Comp α), LVComp.expectedCost (LVComp.ofComp c) = (c.cost : ENNReal) :=
    fun _ => by simp [LVComp.expectedCost, LVComp.ofComp]
  have hc_pre : LVComp.expectedCost (LVComp.ofComp (estimatePre ht S)) ≤
      3000 * ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3) := by
    rw [hof]
    exact_mod_cast estimatePre_cost_le ht S
  have hc_allB : LVComp.expectedCost allB ≤
      310000 * ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3) := by
    have h1 := hallB.2
    have hsum_simp :
        (∑ b : Fin p.anchors.length,
          if b.val < p.anchors.length then
            20000 * (((p.qds b).Q.n + (p.qds b).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
              1500 * (uParam t : ENNReal) ^ 2 + 1200
          else 0) =
        20000 * ((∑ b : Fin p.anchors.length, (((p.qds b).Q.n + (p.qds b).Q.m : ℕ) : ENNReal)) *
            (uParam t : ENNReal) ^ 3) +
        (p.anchors.length : ENNReal) * (1500 * (uParam t : ENNReal) ^ 2 + 1200) := by
      have hdrop : ∀ b : Fin p.anchors.length,
          (if b.val < p.anchors.length then
            20000 * (((p.qds b).Q.n + (p.qds b).Q.m : ENNReal) * (uParam t : ENNReal) ^ 3) +
              1500 * (uParam t : ENNReal) ^ 2 + 1200
           else 0) =
          20000 * ((((p.qds b).Q.n + (p.qds b).Q.m : ℕ) : ENNReal) * (uParam t : ENNReal) ^ 3) +
            (1500 * (uParam t : ENNReal) ^ 2 + 1200) := by
        intro b; rw [if_pos b.isLt]; push_cast; ring
      simp_rw [hdrop]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum_simp, ← Nat.cast_sum] at h1
    have hsum_q_enn : ((∑ b : Fin p.anchors.length, ((p.qds b).Q.n + (p.qds b).Q.m) : ℕ) : ENNReal) ≤
        15 * (S.E.card : ENNReal) := by exact_mod_cast p.sum_q
    have hlen_a_enn : (p.anchors.length : ENNReal) ≤ (S.E.card : ENNReal) := by
      exact_mod_cast p.anchors_len_le
    have hu2_3 : 1500 * (uParam t : ENNReal) ^ 2 + 1200 ≤ 2700 * (uParam t : ENNReal) ^ 3 := by
      have hnat : 1500 * (uParam t) ^ 2 + 1200 ≤ 2700 * (uParam t) ^ 3 := by nlinarith
      exact_mod_cast hnat
    have hS_le : (S.E.card : ENNReal) ≤ (t + S.E.card : ENNReal) := le_add_self
    calc LVComp.expectedCost allB
        ≤ 20000 * ((15 * (S.E.card : ENNReal)) * (uParam t : ENNReal) ^ 3) +
            (S.E.card : ENNReal) * (2700 * (uParam t : ENNReal) ^ 3) :=
          h1.trans (add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_q_enn zero_le) zero_le)
            (mul_le_mul hlen_a_enn hu2_3 zero_le zero_le))
      _ = 302700 * ((S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3) := by ring
      _ ≤ 310000 * ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right hS_le zero_le) zero_le zero_le
  let postComp : (∀ b : Fin p.anchors.length, b.val < p.anchors.length →
        BandIndex (p.qds b).Q.n (ellParam t + 1)) → Comp (EstimateOutput Q.length) := fun arr =>
    let bandIdxs := fun b : Fin p.anchors.length => arr b b.isLt
    let catComp := concatTables (fun b => (bandIdxs b).table)
    let ansComp := answerDemandsAux (ellParam t + 1) p.mf.forest p.tqMf p.mf.mergeBand
      (fun b => (p.qds b).Q.n) (fun b => (p.qds b).compMap) bandIdxs
      catComp.val.1 catComp.val.2 Q Q.length (le_refl _)
    Comp.bind catComp fun _ => Comp.bind ansComp fun ans =>
      Comp.pure (⟨catComp.val.1, ans⟩ : EstimateOutput Q.length)
  have hc_post : ∀ arr,
      LVComp.expectedCost (LVComp.ofComp (postComp arr)) ≤
      45 * (Q.length : ENNReal) + 100 * ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3) := by
    intro arr
    dsimp only [postComp]
    rw [hof]
    simp only [Comp.bind_cost', Comp.pure_cost, add_zero]
    let bandIdxs := fun b : Fin p.anchors.length => arr b b.isLt
    have h1 := (concatTables_spec (fun b => (bandIdxs b).table)).2.2
    have h2 := (answerDemandsAux_spec L p.mf.forest p.tqMf p.mf.mergeBand
      (fun b => (p.qds b).Q.n) (fun b => (p.qds b).compMap) bandIdxs
      (concatTables (fun b => (bandIdxs b).table)).val.1
      (concatTables (fun b => (bandIdxs b).table)).val.2 Q Q.length (le_refl _)).2
    have hsum_tbl : (∑ b : Fin p.anchors.length, (bandIdxs b).table.length) ≤
        70 * S.E.card * uParam t := by
      calc ∑ b : Fin p.anchors.length, (bandIdxs b).table.length
          = ∑ b : Fin p.anchors.length, L * (p.qds b).Q.n :=
            Finset.sum_congr rfl fun b _ => (bandIdxs b).table_len
        _ = L * ∑ b : Fin p.anchors.length, (p.qds b).Q.n := (Finset.mul_sum _ _ _).symm
        _ ≤ (7 * uParam t) * (10 * S.E.card) := Nat.mul_le_mul hL_le p.sum_v
        _ = 70 * S.E.card * uParam t := by ring
    have hnat : (concatTables (fun b => (bandIdxs b).table)).cost +
        (answerDemandsAux L p.mf.forest p.tqMf p.mf.mergeBand (fun b => (p.qds b).Q.n)
          (fun b => (p.qds b).compMap) bandIdxs
          (concatTables (fun b => (bandIdxs b).table)).val.1
          (concatTables (fun b => (bandIdxs b).table)).val.2 Q Q.length (le_refl _)).cost ≤
        45 * Q.length + 100 * ((t + S.E.card) * (uParam t) ^ 3) := by
      have hba : p.anchors.length ≤ S.E.card := p.anchors_len_le
      have hu3 : uParam t ≤ (uParam t) ^ 3 := by
        calc uParam t = uParam t * 1 := (mul_one _).symm
          _ ≤ uParam t * (uParam t) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
          _ = (uParam t) ^ 3 := by ring
      have h1_u3 : 1 ≤ (uParam t) ^ 3 := by nlinarith
      have hX1 : S.E.card * uParam t ≤ (t + S.E.card) * (uParam t) ^ 3 :=
        Nat.mul_le_mul (Nat.le_add_left _ _) hu3
      have hX2 : S.E.card ≤ (t + S.E.card) * (uParam t) ^ 3 :=
        le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
      have h70 : 70 * S.E.card * uParam t = 70 * (S.E.card * uParam t) := by ring
      omega
    exact_mod_cast hnat
  have htsum_post :
      (∑' arr, valPMF allB arr * LVComp.expectedCost (LVComp.ofComp (postComp arr))) ≤
      45 * (Q.length : ENNReal) + 100 * ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3) := by
    calc _ ≤ ∑' arr, valPMF allB arr *
            (45 * (Q.length : ENNReal) + 100 * ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3)) :=
          ENNReal.tsum_le_tsum fun arr => mul_le_mul_of_nonneg_left (hc_post arr) zero_le
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  set X := ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3)
  calc _ ≤ 3000 * X + (310000 * X + (45 * (Q.length : ENNReal) + 100 * X)) :=
        add_le_add hc_pre (add_le_add hc_allB htsum_post)
    _ = 45 * (Q.length : ENNReal) + 313100 * X := by ring
    _ ≤ 400000 * (Q.length : ENNReal) + 400000 * X :=
        add_le_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
          (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
    _ = 400000 * ((Q.length : ENNReal) + X) := by ring

/-- **Lemma 6.7 (`lem:estimate`)**:
Complete specification of Algorithm 5 (`estimateSample`):
1. **AlwaysCorrect** (every outcome `c` in support):
   - Table size `c.val.table.length ≤ 70 * S.E.card * uParam t`.
   - Exact disconnection identification: `c.val.ans i = none ↔ ¬ SubReachable S.E x y`.
   - Unconditional upper bound: `c.val.ans i = some idx → 0 < c.val.table[idx] ∧ d_S(x, y) ≤ c.val.table[idx]`.
2. **Conditional expectation**: for every connected demand `i` with `d_S(x, y) = dS`,
   `E[Z_i | S] ≤ 256 * (uParam t)^2 * dS`.
3. **Expected `LVComp` cost**:
   `expectedCost (estimateSample ht S Q hQ) ≤ 400000 * (Q.length + (t + S.E.card) * (uParam t)^3)`. -/
theorem estimateSample_spec {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (Q : List (Fin t × Fin t)) (hQ : ∀ p ∈ Q, p.1 ≠ p.2) :
    let p := estimateSample ht S Q hQ
    LVComp.AlwaysCorrect p (fun out =>
      out.table.length ≤ 70 * S.E.card * uParam t ∧
      ∀ i : Fin Q.length,
        let x := (Q[i.val]'i.isLt).1
        let y := (Q[i.val]'i.isLt).2
        (out.ans i = none ↔ ¬ SubReachable S.E x y) ∧
        (∀ idx : Fin out.table.length, out.ans i = some idx →
          0 < out.table[idx.val]'idx.isLt ∧
          dSub S.E S.w x y ≤ ((out.table[idx.val]'idx.isLt : ℝ) : WithTop ℝ))) ∧
    (∀ (i : Fin Q.length) (dS : ℝ),
      dSub S.E S.w (Q[i.val]'i.isLt).1 (Q[i.val]'i.isLt).2 = (dS : WithTop ℝ) →
      (∑' c, p c * ENNReal.ofReal (c.val.boundOf i)) ≤
        ENNReal.ofReal (256 * (uParam t : ℝ) ^ 2 * dS)) ∧
    LVComp.expectedCost p ≤
      400000 * ((Q.length : ENNReal) + ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3)) :=
  ⟨estimateSample_alwaysCorrect ht S Q hQ,
   estimateSample_expected_bound ht S Q hQ,
   estimateSample_expectedCost_le ht S Q hQ⟩

/-- **Corollary of Lemma 6.7 (`lem:estimate`) for `|E(S)| ≤ 16 * t`**:
Table size is `≤ 1120 * t * uParam t` and expected cost is
`≤ 6800000 * (Q.length + t * (uParam t)^3)`. -/
theorem estimateSample_spec_linear {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (hS : S.E.card ≤ 16 * t) (Q : List (Fin t × Fin t)) (hQ : ∀ p ∈ Q, p.1 ≠ p.2) :
    let p := estimateSample ht S Q hQ
    LVComp.AlwaysCorrect p (fun out =>
      out.table.length ≤ 1120 * t * uParam t ∧
      ∀ i : Fin Q.length,
        let x := (Q[i.val]'i.isLt).1
        let y := (Q[i.val]'i.isLt).2
        (out.ans i = none ↔ ¬ SubReachable S.E x y) ∧
        (∀ idx : Fin out.table.length, out.ans i = some idx →
          0 < out.table[idx.val]'idx.isLt ∧
          dSub S.E S.w x y ≤ ((out.table[idx.val]'idx.isLt : ℝ) : WithTop ℝ))) ∧
    (∀ (i : Fin Q.length) (dS : ℝ),
      dSub S.E S.w (Q[i.val]'i.isLt).1 (Q[i.val]'i.isLt).2 = (dS : WithTop ℝ) →
      (∑' c, p c * ENNReal.ofReal (c.val.boundOf i)) ≤
        ENNReal.ofReal (256 * (uParam t : ℝ) ^ 2 * dS)) ∧
    LVComp.expectedCost p ≤
      6800000 * ((Q.length : ENNReal) + (t : ENNReal) * (uParam t : ENNReal) ^ 3) := by
  have hspec := estimateSample_spec ht S Q hQ
  refine ⟨fun c hc => ?_, hspec.2.1, ?_⟩
  · obtain ⟨hlen, hans⟩ := hspec.1 c hc
    refine ⟨?_, hans⟩
    calc c.val.table.length ≤ 70 * S.E.card * uParam t := hlen
      _ ≤ 70 * (16 * t) * uParam t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 70 hS)
      _ = 1120 * t * uParam t := by ring
  · have hSE : (t + S.E.card : ENNReal) ≤ 17 * (t : ENNReal) := by
      have hnat : t + S.E.card ≤ 17 * t := by omega
      exact_mod_cast hnat
    calc LVComp.expectedCost (estimateSample ht S Q hQ)
        ≤ 400000 * ((Q.length : ENNReal) + ((t + S.E.card : ENNReal) * (uParam t : ENNReal) ^ 3)) :=
          hspec.2.2
      _ ≤ 400000 * ((Q.length : ENNReal) + (17 * (t : ENNReal)) * (uParam t : ENNReal) ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hSE zero_le)) zero_le
      _ = 400000 * (Q.length : ENNReal) + 6800000 * ((t : ENNReal) * (uParam t : ENNReal) ^ 3) := by ring
      _ ≤ 6800000 * (Q.length : ENNReal) + 6800000 * ((t : ENNReal) * (uParam t : ENNReal) ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le) le_rfl
      _ = 6800000 * ((Q.length : ENNReal) + (t : ENNReal) * (uParam t : ENNReal) ^ 3) := by ring

end SSSP.Routing
