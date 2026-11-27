import SSSP.Routing.BandQuotients
import SSSP.Model.Asymptotics

/-! Erased pair-list reference for the stored-weight contraction sweep.
The actual runtime sweep carries sampled records; this module supplies its
already formalized threshold and amortized potential argument. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SweepState"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SweepInv"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "two_pow_two_clog_eq_TParam_sq"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "two_clog_four_t_le"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SweepRes"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildQuotientsStep"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildQuotientsStep_cost_le"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildQuotientsSweep"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildQuotientsSweep_cost_le"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildAllQuotients"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "buildAllQuotients_cost_le"
namespace SSSP.Routing.StoredSampleReference
open SSSP.Model SSSP.Primitives
open scoped Classical
/-- State carried across the monotone band contraction sweep. -/
structure SweepState (t : ℕ) where
  uf : SmallLargeUF t
  remForest : List (Fin t × Fin t)
  remSorted : List (Fin t × Fin t)

/-- Invariant of the monotone contraction sweep after processing `k` bands. -/
structure SweepInv {t : ℕ} (S : SampleGraph t)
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

theorem two_pow_two_clog_eq_TParam_sq (t : ℕ) :
    (2 : ℝ) ^ (2 * Nat.clog 2 (4 * t)) = (TParam t : ℝ) ^ 2 := by
  unfold TParam
  push_cast
  rw [← pow_mul, mul_comm]

theorem two_clog_four_t_le {t : ℕ} (ht : 2 ≤ t) :
    2 * Nat.clog 2 (4 * t) ≤ 4 * uParam t := by
  have hu2 : 2 ≤ uParam t := uParam_ge_two ht
  have hpow : t + 2 ≤ 2 ^ uParam t := Nat.le_pow_clog (by norm_num) (t + 2)
  have h4t : 4 * t ≤ 2 ^ (uParam t + 2) := by
    rw [pow_add]; norm_num; omega
  have hclog : Nat.clog 2 (4 * t) ≤ uParam t + 2 := Nat.clog_le_of_le_pow h4t
  omega

structure SweepRes {t : ℕ} (S : SampleGraph t) (anchors : List ℝ) (k : ℕ) where
  qds : ∀ b : Fin anchors.length, b.val < k → QuotientData S anchors[b.val]
  state : SweepState t

/-- Single band step of the monotone contraction sweep (non-recursive so Lean elaborates fast!). -/
noncomputable def buildQuotientsStep {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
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

theorem buildQuotientsStep_cost_le {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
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
      (5 * t2Exp + 10) * res.val.1.state.remForest.length +
      (5 * t2Exp + 3) * res.val.1.state.remSorted.length ≤
    2 * slPotential prev.state.uf +
      (5 * t2Exp + 10) * prev.state.remForest.length +
      (5 * t2Exp + 3) * prev.state.remSorted.length +
      (15 * t2Exp + 9) +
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
    (5 * t2Exp + 2 + ((takeUpTo S.w up c2).cost +
    (buildQuotientAt S a (hpos a (List.getElem_mem (by omega))) c1.1 huf_equiv win hwin_nodup hwin_iff).cost)))) +
    2 * slPotential c1.1 + (5 * t2Exp + 10) * c1.2.length + (5 * t2Exp + 3) * c2.length ≤ _
  omega

/-- Sweep bands `0 .. k - 1` monotonically in `Comp`, building `QuotientData S anchors[b]` for
every `b < k` in amortized `O((t + |E(S)|) * log(t + 2))` total operations. -/
noncomputable def buildQuotientsSweep {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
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

theorem buildQuotientsSweep_cost_le {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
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
        (5 * t2Exp + 10) * res.val.1.state.remForest.length +
        (5 * t2Exp + 3) * res.val.1.state.remSorted.length ≤
      2 * slPotential (slInit t) +
        (5 * t2Exp + 10) * forestEdges.length +
        (5 * t2Exp + 3) * sortedEdges.length +
        k * (15 * t2Exp + 9) +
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
    have hmul : (k + 1) * (15 * (2 * Nat.clog 2 (4 * t)) + 9) =
        k * (15 * (2 * Nat.clog 2 (4 * t)) + 9) + (15 * (2 * Nat.clog 2 (4 * t)) + 9) := by ring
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
  have h1 : (5 * t2Exp + 10) * forestEdges.length ≤ (25 * uParam t) * t :=
    Nat.mul_le_mul (by omega) hf_len
  have h2 : (5 * t2Exp + 3) * sortedEdges.length ≤ (22 * uParam t) * S.E.card := by
    rw [hlen_s]; exact Nat.mul_le_mul (by omega) (le_refl _)
  have h3 : anchors.length * (15 * t2Exp + 9) ≤ S.E.card * (65 * uParam t) :=
    Nat.mul_le_mul hlen_a (by omega)
  have h4 : 21 * (5 * S.E.card) ≤ 53 * S.E.card * uParam t := by
    have : 105 * S.E.card ≤ 53 * S.E.card * 2 := by omega
    calc 21 * (5 * S.E.card) = 105 * S.E.card := by ring
      _ ≤ 53 * S.E.card * 2 := this
      _ ≤ 53 * S.E.card * uParam t := Nat.mul_le_mul_left _ hu2
  have h5 : 150 * (t + S.E.card) * uParam t = 150 * t * uParam t + 150 * S.E.card * uParam t := by ring
  have h6 : 2 * (t * uParam t) + 25 * uParam t * t ≤ 150 * t * uParam t := by nlinarith
  have h7 : 22 * uParam t * S.E.card + S.E.card * (65 * uParam t) + 53 * S.E.card * uParam t ≤
      150 * S.E.card * uParam t := by nlinarith
  omega


end SSSP.Routing.StoredSampleReference
