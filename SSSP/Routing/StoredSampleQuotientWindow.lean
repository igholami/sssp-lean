import SSSP.Routing.StoredSampleQuotientReference

/-! The paper's threshold/window argument, exposed independently of quotient
construction so actual retained-record cursors can reuse it in erased proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing.StoredSampleReference
open SSSP.Model SSSP.Primitives
open scoped Classical
theorem quotientWindow_spec {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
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
    let exponent := 2*Nat.clog 2 (4*t)
    let lower := anchors[k]'(by omega)
    let contracted := (contractBelow S.w exponent lower prev.state.uf prev.state.remForest).val
    let dropped := (dropBelow S.w exponent lower prev.state.remSorted).val
    let upper := (Comp.doubleReal exponent lower).val
    let window := (takeUpTo S.w upper dropped).val
    (∀x y,contracted.1.comp x=contracted.1.comp y ↔
      SubReachable (S.E.filter fun e =>S.w e<lower/(TParam t : ℝ)^2) x y) ∧
    (window.map fun p =>s(p.1,p.2)).Nodup ∧
    (∀e : Sym2 (Fin t),(∃p∈window,s(p.1,p.2)=e) ↔
      e∈S.E ∧ lower/(TParam t : ℝ)^2≤S.w e ∧ S.w e≤(TParam t : ℝ)^2*lower) := by
  dsimp only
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
  exact ⟨huf_equiv,hwin_nodup,hwin_iff⟩
end SSSP.Routing.StoredSampleReference
