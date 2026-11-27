import SSSP.Evaluation.VisitNode

/-!
# Evaluation Time Bounds: Lemma 4.7 (`lem:evaltime`) & Lemma 7.7 Cost (`lem:clip`)

Proves the end-to-end amortized operation bounds for:
- `processRoots` and `evaluateOrderedNormalized` (`evalOrderedNormalized_cost`)
- `evaluateHierarchy` (`evalHierarchy_cost`, `evalHierarchy_cost_const`) — **Lemma 4.7**
- `clippedCellLoop` and `evalClippedRoot` (`evalClippedRoot_cost`) — **Lemma 7.7 cost**
-/

set_option autoImplicit false

namespace SSSP.Evaluation

open SSSP.Model SSSP.Primitives

private theorem treeOverhead_scale {a b : ℝ} (h : a ≤ b) :
    (treeQueryOverhead : ℝ) * a ≤ (treeQueryOverhead : ℝ) * b :=
  mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

private theorem treeOverhead_ge (a : ℝ) (ha : 0 ≤ a) : a ≤ (treeQueryOverhead : ℝ) * a := by
  have hk : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hk ha

/-- Helper: a root in `ONH.rootOrder` has no strict ancestors in `ONH.forest`. -/
theorem root_no_strict_anc {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {r : Fin ONH.K} (hr : r ∈ ONH.rootOrder) :
    ∀ A : Fin ONH.K, ONH.forest.IsAncestor A r → A ≠ r → False := by
  intro A hAr hne
  have hpr : ONH.forest.parent r = none := (ONH.rootOrder_mem r).mp hr
  have hdr : ONH.forest.depth r = 0 := ONH.forest.depth_root r hpr
  have hdA : ONH.forest.depth A = 0 := by have := hAr.1; omega
  exact hne (ONH.forest.isAncestor_of_eq_depth hAr (ONH.forest.isAncestor_refl r) (by omega))

/-- Helper: distinct roots in `ONH.rootOrder` are not ancestors of one another. -/
theorem root_not_anc_of_ne {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {r1 r2 : Fin ONH.K}
    (hr2 : r2 ∈ ONH.rootOrder) (hne : r1 ≠ r2) :
    ¬ ONH.forest.IsAncestor r1 r2 :=
  fun h => root_no_strict_anc ONH hr2 r1 h hne

/-- Structural and amortized cost specification of `processRoots` across any nodup list of
unopened roots from `ONH.rootOrder`. -/
theorem processRoots_struct_cost {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) :
    ∀ (rs : List (Fin ONH.K)) (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH),
      rs.Nodup →
      (∀ r ∈ rs, r ∈ ONH.rootOrder) →
      (∀ r ∈ rs, st.status r = .unopened) →
      StructInv ONH cuts st (fun _ => False) →
      GhostInv ONH st ghost (fun _ => False) →
      let stF := (processRoots aux rs st).val
      ∃ (cuts' : Finset ℕ) (ghost' : GhostState ONH),
        StructInv ONH cuts' stF (fun _ => False) ∧
        GhostInv ONH stF ghost' (fun _ => False) ∧
        (∀ y, stF.tent y ≤ st.tent y) ∧
        (∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → stF.emitted y = (d : WithTop ℝ)) ∧
        ((processRoots aux rs st).cost : ℝ) + evalPot ONH stF ghost' (fun _ => False) ≤
          evalPot ONH st ghost (fun _ => False) + 10020 * (rs.length : ℝ) := by
  intro rs
  induction rs with
  | nil =>
    intro cuts st ghost _ _ _ hinv hg
    simp only [processRoots, Comp.pure_val, Comp.pure_cost, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    exact ⟨cuts, ghost, hinv, hg, fun _ => le_refl _, fun _ _ h => h, by linarith⟩
  | cons r rest ih =>
    intro cuts st ghost hnd hmem hunop hinv hg
    obtain ⟨hr_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hr_in : r ∈ ONH.rootOrder := hmem r (List.mem_cons_self ..)
    have hr_unop : st.status r = .unopened := hunop r (List.mem_cons_self ..)
    have hrest_in : ∀ r' ∈ rest, r' ∈ ONH.rootOrder := fun r' hm => hmem r' (List.mem_cons_of_mem _ hm)
    have hbr := ONH.leafInterval_bounds r
    have hp0 : ONH.leafLo r < D.N := by omega
    have hexr : ExactInterval D.N cuts (ONH.leafLo r) (ONH.leafHi r) :=
      hinv.root_unopened_exact r hr_in hr_unop
    have hfm := splitFindminSFM.findMin_spec st.sfm (fun p => st.tent (ONH.posLeaf p)) cuts
      ⟨ONH.leafLo r, hp0⟩ hinv.vc hinv.sfm_valid
    have hfm_eq : (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo r, hp0⟩).val =
        rangeMin (fun p => st.tent (ONH.posLeaf p)) (ONH.leafLo r) (ONH.leafHi r) hexr.1 hexr.2.1 := by
      rw [hfm.1]; exact specFindMin_of_exactInterval hexr ⟨ONH.leafLo r, hp0⟩ rfl
    set ke := rangeMin (fun p => st.tent (ONH.posLeaf p)) (ONH.leafLo r) (ONH.leafHi r) hexr.1 hexr.2.1
    have hke_spec := rangeMin_key_spec (fun p => st.tent (ONH.posLeaf p)) hexr.1 hexr.2.1
    have hfc := sfm_findCost_le
    have hfm_c : ((splitFindminSFM.findMin st.sfm ⟨ONH.leafLo r, hp0⟩).cost : ℝ) ≤ 5000 := by
      have := hfm.2
      exact_mod_cast (show (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo r, hp0⟩).cost ≤ 5000 by omega)
    simp only [processRoots, hp0, ↓reduceDIte, Comp.bind_val', Comp.bind_cost', hfm_eq, List.length_cons]
    cases hkey : ke.key with
    | top =>
      obtain ⟨cuts', ghost', hinv', hg', htent', hem', hcost'⟩ :=
        ih cuts st ghost hrest_nd hrest_in (fun r' hm => hunop r' (List.mem_cons_of_mem _ hm)) hinv hg
      refine ⟨cuts', ghost', hinv', hg', htent', hem', ?_⟩
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    | coe D0 =>
      set exp := D0 + ONH.S r
      set hi := exp + 1
      have hSr_nn : 0 ≤ ONH.S r := ONH.S_nonneg r
      have hlt : D0 < hi := by dsimp only [hi, exp]; linarith
      let env : ClipEnv ONH := { cell := none, nu_le_cell := fun _ _ h => by cases h }
      have hclean_r : CleanBefore st r D0 := by
        intro x ⟨hax, _⟩
        have hxm := (ONH.leafInterval_mem r x).mp hax
        have hle := hke_spec.1 (ONH.leafPos x) hxm.1 hxm.2
        rw [ONH.posLeaf_leafPos, hkey] at hle
        exact hle
      have hw_r : ValidWindow env hi (exp : WithTop ℝ) none :=
        ⟨Or.inl (WithTop.coe_lt_coe.mpr (by dsimp only [hi]; linarith)),
         (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
      have hpost := (visitNode_struct_cost aux env (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none
        cuts st ghost (fun _ => False) (le_refl _) hlt hinv hg (fun h => h)
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr_in A hAr hne))
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr_in A hAr hne))
        (fun _ _ _ h => h)
        (fun _ _ _ _ _ _ h => by cases h)
        hclean_r hw_r
        (fun _ _ _ hs => by rw [hr_unop] at hs; cases hs)
        (fun _ => hexr)).ex
      obtain ⟨cuts1, ghost1, hinv1, hg1, _, _, hloc1, _, _, htent1, hem1, _, _, _, _, _, _, _, hcost1⟩ := hpost
      set st1 := (visitNode aux (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none st).val
      have hrest_unop1 : ∀ r' ∈ rest, st1.status r' = .unopened := by
        intro r' hm
        have hne : r ≠ r' := fun h => hr_not_rest (h ▸ hm)
        have hnot_anc := root_not_anc_of_ne ONH (hrest_in r' hm) hne
        rw [(hloc1 r' hnot_anc).1]
        exact hunop r' (List.mem_cons_of_mem _ hm)
      obtain ⟨cuts', ghost', hinv', hg', htent', hem', hcost'⟩ :=
        ih cuts1 st1 ghost1 hrest_nd hrest_in hrest_unop1 hinv1 hg1
      simp only [Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost]
      refine ⟨cuts', ghost', hinv', hg', fun y => (htent' y).trans (htent1 y),
        fun y d hy => hem' y d (hem1 y d hy), ?_⟩
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [hfm_c, hcost1, hcost']

/-- Structural and amortized cost specification of `clippedCellLoop` across consecutive width-`q`
external cells `[j * q, (j + 1) * q)` (`j < J`). -/
theorem clippedCellLoop_struct_cost {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (r : Fin ONH.K) (hr : r ∈ ONH.rootOrder)
    (q : ℝ) (hq : 0 < q) (hnu_le : ∀ C, ONH.isInternal C = true → ONH.nu C ≤ q)
    (J : ℕ) (extOffers : Fin J → List (Fin D.N × ℝ))
    (hext_ge : ∀ (k : Fin J), ∀ p ∈ extOffers k, (k.val : ℝ) * q ≤ p.2) :
    ∀ (rem : ℕ) (j : ℕ) (curLo : ℝ) (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH),
      J - j = rem →
      curLo = (j : ℝ) * q →
      StructInv ONH cuts st (fun _ => False) →
      GhostInv ONH st ghost (fun _ => False) →
      CleanBefore st r curLo →
      (∀ w cPt, ONH.forest.IsAncestor r w → ghost.clipPt w = some cPt → cPt ≤ curLo) →
      (∀ sl ex ps, st.status r = .live sl ex ps → (ghost.clipPt r).getD sl = curLo) →
      let stF := (clippedCellLoop aux r q J extOffers j curLo st).val
      ∃ (cuts' : Finset ℕ) (ghost' : GhostState ONH),
        StructInv ONH cuts' stF (fun _ => False) ∧
        GhostInv ONH stF ghost' (fun _ => False) ∧
        (∀ y, stF.tent y ≤ st.tent y) ∧
        (∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → stF.emitted y = (d : WithTop ℝ)) ∧
        ((clippedCellLoop aux r q J extOffers j curLo st).cost : ℝ) + evalPot ONH stF ghost' (fun _ => False) ≤
          evalPot ONH st ghost (fun _ => False) +
          5020 * (rem : ℝ) +
          5010 * ∑ k ∈ Finset.univ.filter (fun k : Fin J => j ≤ k.val), ((extOffers k).length : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro j curLo cuts st ghost hrem _ hinv hg _ _ _
    have hj : ¬ j < J := by omega
    rw [clippedCellLoop]
    simp only [hj, ↓reduceDIte, Comp.pure_val, Comp.pure_cost, Nat.cast_zero, mul_zero, add_zero]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin J => j ≤ k.val), ((extOffers k).length : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact ⟨cuts, ghost, hinv, hg, fun _ => le_refl _, fun _ _ h => h, by linarith⟩
  | succ rem ih =>
    intro j curLo cuts st ghost hrem hcurLo hinv hg hclean hclip hlive
    have hj : j < J := by omega
    rw [clippedCellLoop]
    simp only [hj, ↓reduceDIte, Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost]
    have hpe := postExtOffers_spec (extOffers ⟨j, hj⟩) cuts st (fun _ => False) hinv
    have hpeg := postExtOffers_ghost_pot (extOffers ⟨j, hj⟩) cuts st ghost (fun _ => False) hinv hg
    set st1 := (postExtOffers (extOffers ⟨j, hj⟩) st).val
    have hclean1 : CleanBefore st1 r curLo := by
      intro x hact
      have hact0 : ActiveUnder st r x := ⟨hact.1, fun w hw1 hw2 => by rw [← hpe.2.2.1]; exact hact.2 w hw1 hw2⟩
      exact hpe.2.2.2.2.2.1 x curLo (hclean x hact0) (fun v hv => by
        rw [hcurLo]; exact hext_ge ⟨j, hj⟩ (x, v) hv)
    set nextLo := curLo + q
    have hlt : curLo < nextLo := by dsimp only [nextLo]; linarith
    let env : ClipEnv ONH :=
      { cell := some (curLo, nextLo)
        nu_le_cell := fun lo hi hcell C hCI => by
          cases Option.some.inj hcell
          have := hnu_le C hCI
          dsimp only [nextLo]; linarith }
    have hw_j : ValidWindow env nextLo ⊤ none :=
      ⟨Or.inr (Or.inr ⟨curLo, rfl⟩),
       fun lo hi hcell => by cases Option.some.inj hcell; exact le_refl _,
       fun _ h => by cases h⟩
    have hpost := (visitNode_struct_cost aux env (ONH.K - ONH.forest.depth r) r curLo nextLo ⊤ none
      cuts st1 ghost (fun _ => False) (le_refl _) hlt hpe.1 hpeg.1 (fun h => h)
      (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
      (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
      (fun _ _ _ h => h)
      (fun w cPt hrw hwc lo hi hcell => by cases Option.some.inj hcell; exact hclip w cPt hrw hwc)
      hclean1 hw_j
      (fun sl ex ps hs => ⟨trivial, hlive sl ex ps (hpe.2.2.1 ▸ hs), le_top⟩)
      (fun hu => hpe.1.root_unopened_exact r hr hu)).ex
    obtain ⟨cuts2, ghost2, hinv2, hg2, _, _, _, hclip2, _, htent2, hem2, _, _, _, _, hclean2, hlive2, _, hcost2⟩ := hpost
    set st2 := (visitNode aux (ONH.K - ONH.forest.depth r) r curLo nextLo ⊤ none st1).val
    have hclean2' : CleanBefore st2 r nextLo := by
      intro x hact
      rcases hclean2 x hact with h1 | h2
      · exact h1
      · exact absurd h2 (not_lt_of_ge le_top)
    have hclip2' : ∀ w cPt, ONH.forest.IsAncestor r w → ghost2.clipPt w = some cPt → cPt ≤ nextLo := by
      intro w cPt hrw hwc
      rcases hclip2 w cPt hrw hwc curLo nextLo rfl with h1 | ⟨_, h2⟩
      · linarith
      · exact le_of_eq h2
    have hlive2' : ∀ sl ex ps, st2.status r = .live sl ex ps → (ghost2.clipPt r).getD sl = nextLo :=
      fun sl ex ps hs => (hlive2 sl ex ps hs).2.2.2.2.1
    have hnextLo_eq : nextLo = ((j + 1 : ℕ) : ℝ) * q := by
      dsimp only [nextLo]; rw [hcurLo]; push_cast; ring
    obtain ⟨cuts', ghost', hinv', hg', htent', hem', hcost'⟩ :=
      ih (j + 1) nextLo cuts2 st2 ghost2 (by omega) hnextLo_eq hinv2 hg2 hclean2' hclip2' hlive2'
    refine ⟨cuts', ghost', hinv', hg',
      fun y => (htent' y).trans ((htent2 y).trans (hpe.2.2.2.1 y)),
      fun y d hy => hem' y d (hem2 y d (hpe.2.1.symm ▸ hy)), ?_⟩
    have hsum_split :
        ∑ k ∈ Finset.univ.filter (fun k : Fin J => j ≤ k.val), ((extOffers k).length : ℝ) =
        ((extOffers ⟨j, hj⟩).length : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin J => j + 1 ≤ k.val), ((extOffers k).length : ℝ) := by
      have hset : Finset.univ.filter (fun k : Fin J => j ≤ k.val) =
          insert ⟨j, hj⟩ (Finset.univ.filter (fun k : Fin J => j + 1 ≤ k.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot_mem : (⟨j, hj⟩ : Fin J) ∉ Finset.univ.filter (fun k : Fin J => j + 1 ≤ k.val) := by
        simp
      rw [hset, Finset.sum_insert hnot_mem]
    have hpe_c : ((postExtOffers (extOffers ⟨j, hj⟩) st).cost : ℝ) ≤ 5010 * ((extOffers ⟨j, hj⟩).length : ℝ) := by
      exact_mod_cast hpe.2.2.2.2.2.2.1
    rw [hsum_split]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [hpeg.2, hcost2, hcost', hpe_c]

/-- **Lemma 4.7 (on an `OrderedNormalizedHierarchy D`)**:
`evaluateOrderedNormalized ONH initOffer` runs in `O(M + c0 * N * τ(N))` operations. -/
theorem evalOrderedNormalized_cost {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (initOffer : Fin D.N → WithTop ℝ) :
    ((evaluateOrderedNormalized ONH initOffer).cost : ℝ) ≤
      8500000 * (treeQueryOverhead : ℝ) * ((D.M : ℝ) + ONH.c0 * (D.N : ℝ) * tau D.N) := by
  by_cases hN0 : D.N = 0
  · simp only [evaluateOrderedNormalized, hN0, ↓reduceDIte, Comp.pure_cost, Nat.cast_zero]
    have hc0 : 0 ≤ ONH.c0 := le_trans zero_le_one ONH.c0_ge_one
    have htau : 0 ≤ tau 0 := le_of_lt (tau_pos 0)
    positivity
  · have hN : 1 ≤ D.N := Nat.pos_of_ne_zero hN0
    unfold evaluateOrderedNormalized
    simp only [hN0, ↓reduceDIte, Comp.bind_cost', Comp.pure_cost, add_zero]
    set aux := (buildEvalAux ONH).val
    set st0 := (initEvalState ONH hN initOffer).val
    have haux_c : ((buildEvalAux ONH).cost : ℝ) ≤ 1105 * (treeQueryOverhead : ℝ) * ((ONH.K : ℝ) + 1) := by
      exact_mod_cast buildEvalAux_cost_le ONH
    obtain ⟨cuts0, hinv0, _, hem0, hst0, hinit_c⟩ := initEvalState_spec ONH hN initOffer
    let ghost0 : GhostState ONH := { clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0 }
    have hg0 : GhostInv ONH st0 ghost0 (fun _ => False) :=
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ hs => by rw [hst0] at hs; cases hs⟩
    have hpot0 := initPot_le ONH st0 hst0
    obtain ⟨cuts', ghost', hinv', _, _, _, hpr_c⟩ :=
      processRoots_struct_cost aux ONH.rootOrder cuts0 st0 ghost0
        ONH.rootOrder_nodup (fun _ h => h) (fun r _ => by rw [hst0]) hinv0 hg0
    have hpot'_nn : 0 ≤ evalPot ONH (processRoots aux ONH.rootOrder st0).val ghost' (fun _ => False) :=
      evalPot_nonneg ONH hinv'
    have hK_le : (ONH.K : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast ONH.K_le
    have hro_le : (ONH.rootOrder.length : ℝ) ≤ (ONH.K : ℝ) := by
      have hcard : ONH.rootOrder.length = ONH.rootOrder.toFinset.card :=
        (List.toFinset_card_of_nodup ONH.rootOrder_nodup).symm
      have hle : ONH.rootOrder.toFinset.card ≤ Fintype.card (Fin ONH.K) := Finset.card_le_univ _
      rw [Fintype.card_fin] at hle
      exact_mod_cast (hcard ▸ hle)
    have hc0 : 1 ≤ ONH.c0 := ONH.c0_ge_one
    have htau : 2 ≤ tau D.N := tau_ge_two D.N
    have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
    have hM_nn : (0 : ℝ) ≤ (D.M : ℝ) := Nat.cast_nonneg D.M
    have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
    have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
    have hc0N_nn : 0 ≤ ONH.c0 * (D.N : ℝ) := mul_nonneg (by linarith) (by linarith)
    have hc0N_le : ONH.c0 * (D.N : ℝ) ≤ ONH.c0 * (D.N : ℝ) * tau D.N := by nlinarith
    have hN_le : (D.N : ℝ) ≤ ONH.c0 * (D.N : ℝ) * tau D.N := by nlinarith
    have hNtau_le : (D.N : ℝ) * tau D.N ≤ ONH.c0 * (D.N : ℝ) * tau D.N := by
      have hNt_nn : 0 ≤ (D.N : ℝ) * tau D.N := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hkK := treeOverhead_scale hK_le
    have hkN := treeOverhead_scale hN_le
    have hkC := treeOverhead_scale hc0N_le
    have hkOne := treeOverhead_scale hN1
    have hload := treeOverhead_ge (ONH.c0 * (D.N : ℝ) * tau D.N)
      (mul_nonneg hc0N_nn (by linarith : 0 ≤ tau D.N))
    rw [hC0_val] at hpot0
    simp only [Nat.cast_add]
    nlinarith [haux_c, hinit_c, hpot0, hpr_c, hpot'_nn, hK_le, hro_le, hN1, hM_nn, hC0_val,
      hc0N_le, hN_le, hNtau_le]

/-- **Lemma 4.7 (`lem:evaltime`) — Full End-to-End Cost Bound**:
`evaluateHierarchy H hex initList` runs in `O(M + c0 * N * τ(N) + |links| + |initList| + 1)` operations. -/
theorem evalHierarchy_cost {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (hex : H.toOrderedHierarchy.IsExactAnc)
    (initList : List (Fin D.N × ℝ)) :
    ((evaluateHierarchy H hex initList).cost : ℝ) ≤
      8520000 * (treeQueryOverhead : ℝ) * ((D.M : ℝ) + H.c0 * (D.N : ℝ) * tau D.N + (H.links.length : ℝ) + (initList.length : ℝ) + 1) := by
  unfold evaluateHierarchy
  simp only [Comp.bind_cost']
  set initOffer := (reduceInitOffers D initList).val
  set NH := (normalizeHierarchy H.toOrderedHierarchy hex).val
  set ONH := (orderChildren NH).val
  have hred_c : ((reduceInitOffers D initList).cost : ℝ) ≤ (D.N : ℝ) + 10 * (initList.length : ℝ) + 1 := by
    exact_mod_cast (reduceInitOffers_spec D initList).2.2
  have hnorm_c : ((normalizeHierarchy H.toOrderedHierarchy hex).cost : ℝ) ≤
      4000 * (treeQueryOverhead : ℝ) * (H.c0 * (D.N : ℝ) + (D.M : ℝ) + (H.links.length : ℝ)) :=
    normalizeHierarchy_cost_le H.toOrderedHierarchy hex
  have hord_c : ((orderChildren NH).cost : ℝ) ≤ 6000 * (treeQueryOverhead : ℝ) * ((D.M : ℝ) + (D.N : ℝ)) := by
    have h := orderChildren_cost_le NH
    exact_mod_cast h
  have heval_c : ((evaluateOrderedNormalized ONH initOffer).cost : ℝ) ≤
      8500000 * (treeQueryOverhead : ℝ) * ((D.M : ℝ) + ONH.c0 * (D.N : ℝ) * tau D.N) :=
    evalOrderedNormalized_cost ONH initOffer
  have hNH_c0 : NH.c0 = H.c0 := by
    dsimp only [NH]; unfold normalizeHierarchy
    split_ifs <;> rfl
  have hONH_c0 : ONH.c0 = NH.c0 := by
    dsimp only [ONH]; unfold orderChildren
    split_ifs <;> rfl
  rw [hONH_c0, hNH_c0] at heval_c
  have hc0 : 1 ≤ H.c0 := H.c0_ge_one
  have htau : 2 ≤ tau D.N := tau_ge_two D.N
  have hN_nn : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg D.N
  have hM_nn : (0 : ℝ) ≤ (D.M : ℝ) := Nat.cast_nonneg D.M
  have hL_nn : (0 : ℝ) ≤ (H.links.length : ℝ) := Nat.cast_nonneg _
  have hQ_nn : (0 : ℝ) ≤ (initList.length : ℝ) := Nat.cast_nonneg _
  have hc0N_nn : 0 ≤ H.c0 * (D.N : ℝ) := mul_nonneg (by linarith) hN_nn
  have hc0N_le : H.c0 * (D.N : ℝ) ≤ H.c0 * (D.N : ℝ) * tau D.N := by nlinarith
  have hN_le : (D.N : ℝ) ≤ H.c0 * (D.N : ℝ) * tau D.N := by nlinarith
  have hkN := treeOverhead_scale hN_le
  have hkC := treeOverhead_scale hc0N_le
  have hload := treeOverhead_ge (H.c0 * (D.N : ℝ) * tau D.N)
    (mul_nonneg hc0N_nn (by linarith : 0 ≤ tau D.N))
  have hkQ := treeOverhead_ge _ hQ_nn
  have hkOne := treeOverhead_ge (1 : ℝ) (by positivity)
  simp only [Nat.cast_add]
  nlinarith

/-- Explicit constant-factor specialization of **Lemma 4.7 (`lem:evaltime`)** when `H.c0 ≤ 2`
and `H.links.length ≤ 2 * (D.M + D.N)`: total cost is `≤ 34080000 * (treeQueryOverhead : ℝ) * (M + N * τ(N) + Q + 1)`. -/
theorem evalHierarchy_cost_const {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (hex : H.toOrderedHierarchy.IsExactAnc)
    (initList : List (Fin D.N × ℝ))
    (hc0_le : H.c0 ≤ 2) (hlinks_le : (H.links.length : ℝ) ≤ 2 * ((D.M : ℝ) + (D.N : ℝ))) :
    ((evaluateHierarchy H hex initList).cost : ℝ) ≤
      34080000 * (treeQueryOverhead : ℝ) * ((D.M : ℝ) + (D.N : ℝ) * tau D.N + (initList.length : ℝ) + 1) := by
  have h := evalHierarchy_cost H hex initList
  have htau : 2 ≤ tau D.N := tau_ge_two D.N
  have hN_nn : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg D.N
  have hM_nn : (0 : ℝ) ≤ (D.M : ℝ) := Nat.cast_nonneg D.M
  have hQ_nn : (0 : ℝ) ≤ (initList.length : ℝ) := Nat.cast_nonneg _
  have hNt_nn : 0 ≤ (D.N : ℝ) * tau D.N := mul_nonneg hN_nn (by linarith)
  have h1 : H.c0 * (D.N : ℝ) * tau D.N ≤ 2 * ((D.N : ℝ) * tau D.N) := by
    have : H.c0 * ((D.N : ℝ) * tau D.N) ≤ 2 * ((D.N : ℝ) * tau D.N) := by nlinarith
    linarith
  have h2 : (D.N : ℝ) ≤ (D.N : ℝ) * tau D.N := by nlinarith
  have hk1 := treeOverhead_scale h1
  have hk2 := treeOverhead_scale h2
  have hkL := treeOverhead_scale hlinks_le
  have hkM := mul_nonneg (Nat.cast_nonneg treeQueryOverhead : (0 : ℝ) ≤ _) hM_nn
  have hkQ := mul_nonneg (Nat.cast_nonneg treeQueryOverhead : (0 : ℝ) ≤ _) hQ_nn
  have hkNt := mul_nonneg (Nat.cast_nonneg treeQueryOverhead : (0 : ℝ) ≤ _) hNt_nn
  nlinarith

/-- **Lemma 7.7 (`lem:clip`) — Single-Root Clipped-Cell Cost Bound**:
Visiting a single-root hierarchy with units `≤ q` across `J` consecutive external cells `[j*q, (j+1)*q)`
with external offers arriving at `≥ j*q` runs in `O(M + c0 * N * τ(N) + J + ∑_j |extOffers j|)` operations. -/
theorem evalClippedRoot_cost {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (r : Fin ONH.K) (hr : r ∈ ONH.rootOrder)
    (q : ℝ) (hq : 0 < q) (hnu_le : ∀ C, ONH.isInternal C = true → ONH.nu C ≤ q)
    (J : ℕ) (initOffer : Fin D.N → WithTop ℝ)
    (extOffers : Fin J → List (Fin D.N × ℝ))
    (hinit_nn : ∀ x : Fin D.N, ONH.forest.IsAncestor r (ONH.leaf x) → (0 : WithTop ℝ) ≤ initOffer x)
    (hext_ge : ∀ (k : Fin J), ∀ p ∈ extOffers k, (k.val : ℝ) * q ≤ p.2) :
    ((evalClippedRoot ONH r q J initOffer extOffers).cost : ℝ) ≤
      8500000 * (treeQueryOverhead : ℝ) * ((D.M : ℝ) + ONH.c0 * (D.N : ℝ) * tau D.N + (J : ℝ) +
        ∑ k : Fin J, ((extOffers k).length : ℝ)) := by
  by_cases hN0 : D.N = 0
  · simp only [evalClippedRoot, hN0, ↓reduceDIte, Comp.pure_cost, Nat.cast_zero]
    have hc0 : 0 ≤ ONH.c0 := le_trans zero_le_one ONH.c0_ge_one
    have htau : 0 ≤ tau 0 := le_of_lt (tau_pos 0)
    have hsum_nn : 0 ≤ ∑ k : Fin J, ((extOffers k).length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  · have hN : 1 ≤ D.N := Nat.pos_of_ne_zero hN0
    unfold evalClippedRoot
    simp only [hN0, ↓reduceDIte, Comp.bind_cost', Comp.pure_cost, add_zero]
    set aux := (buildEvalAux ONH).val
    set st0 := (initEvalState ONH hN initOffer).val
    have haux_c : ((buildEvalAux ONH).cost : ℝ) ≤ 1105 * (treeQueryOverhead : ℝ) * ((ONH.K : ℝ) + 1) := by
      exact_mod_cast buildEvalAux_cost_le ONH
    obtain ⟨cuts0, hinv0, htent0, _, hst0, hinit_c⟩ := initEvalState_spec ONH hN initOffer
    let ghost0 : GhostState ONH := { clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0 }
    have hg0 : GhostInv ONH st0 ghost0 (fun _ => False) :=
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ hs => by rw [hst0] at hs; cases hs⟩
    have hpot0 := initPot_le ONH st0 hst0
    have hclean0 : CleanBefore st0 r 0 := fun x ⟨hax, _⟩ => by
      rw [htent0]; exact hinit_nn x hax
    obtain ⟨cuts', ghost', hinv', _, _, _, hloop_c⟩ :=
      clippedCellLoop_struct_cost aux r hr q hq hnu_le J extOffers hext_ge J 0 0 cuts0 st0 ghost0
        (Nat.sub_zero J) (by simp) hinv0 hg0 hclean0 (fun _ _ _ h => by cases h)
        (fun _ _ _ hs => by rw [hst0] at hs; cases hs)
    have hpot'_nn : 0 ≤ evalPot ONH (clippedCellLoop aux r q J extOffers 0 0 st0).val ghost' (fun _ => False) :=
      evalPot_nonneg ONH hinv'
    have hfilt_eq : Finset.univ.filter (fun k : Fin J => 0 ≤ k.val) = Finset.univ := by
      ext k; simp
    rw [hfilt_eq] at hloop_c
    have hK_le : (ONH.K : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast ONH.K_le
    have hc0 : 1 ≤ ONH.c0 := ONH.c0_ge_one
    have htau : 2 ≤ tau D.N := tau_ge_two D.N
    have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
    have hM_nn : (0 : ℝ) ≤ (D.M : ℝ) := Nat.cast_nonneg D.M
    have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have hsum_nn : 0 ≤ ∑ k : Fin J, ((extOffers k).length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
    have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
    have hc0N_nn : 0 ≤ ONH.c0 * (D.N : ℝ) := mul_nonneg (by linarith) (by linarith)
    have hc0N_le : ONH.c0 * (D.N : ℝ) ≤ ONH.c0 * (D.N : ℝ) * tau D.N := by nlinarith
    have hN_le : (D.N : ℝ) ≤ ONH.c0 * (D.N : ℝ) * tau D.N := by nlinarith
    have hNtau_le : (D.N : ℝ) * tau D.N ≤ ONH.c0 * (D.N : ℝ) * tau D.N := by
      have hNt_nn : 0 ≤ (D.N : ℝ) * tau D.N := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hkK := treeOverhead_scale hK_le
    have hkN := treeOverhead_scale hN_le
    have hkC := treeOverhead_scale hc0N_le
    have hkOne := treeOverhead_scale hN1
    have hkJ := treeOverhead_ge _ hJ_nn
    have hkS := treeOverhead_ge _ hsum_nn
    have hload := treeOverhead_ge (ONH.c0 * (D.N : ℝ) * tau D.N)
      (mul_nonneg hc0N_nn (by linarith : 0 ≤ tau D.N))
    rw [hC0_val] at hpot0
    simp only [Nat.cast_add]
    nlinarith [haux_c, hinit_c, hpot0, hloop_c, hpot'_nn, hK_le, hN1, hM_nn, hJ_nn, hsum_nn, hC0_val,
      hc0N_le, hN_le, hNtau_le]

end SSSP.Evaluation
