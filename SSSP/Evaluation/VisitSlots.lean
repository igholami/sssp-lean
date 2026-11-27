import SSSP.Evaluation.ScanZipper

/-!
# Structural, Alignment, Clean-Before, and Amortized Cost Theorem for `visitSlots`
-/

set_option autoImplicit false

namespace SSSP.Evaluation

open SSSP.Model SSSP.Primitives

/-- Helper: checking a node `X` back in after updating `st.status X := newSt` (never `.unopened`!)
preserves `StructInv`, `GhostInv`, and updates `evalPot` by `+ liveNodePot ... X`! -/
theorem checkin_live_or_ret {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {X : Fin ONH.K} (hXI : ONH.isInternal X = true)
    {cuts : Finset ℕ} {st : EvalState ONH hN} {ghost : GhostState ONH}
    {onStack : Fin ONH.K → Prop} [DecidablePred onStack]
    (hinv : StructInv ONH cuts st (fun u => onStack u ∨ u = X))
    (hg : GhostInv ONH st ghost (fun u => onStack u ∨ u = X))
    (hnot : ¬ onStack X)
    (hX_not_unop : st.status X ≠ .unopened)
    (newSt : EvalNodeStatus ONH.K) (hnew_not_unop : newSt ≠ .unopened)
    (hnew_live : ∀ sl ex ps, newSt = .live sl ex ps →
      PiecesValid ONH X cuts { st with status := Function.update st.status X newSt } ps ∧
      sl ≤ ex ∧
      (ghost.clipPt X).getD sl ≤ ex ∧
      PiecesGhostValid ONH X sl { st with status := Function.update st.status X newSt } ghost ps ∧
      (∀ cPt, ghost.clipPt X = some cPt → sl < cPt ∧ cPt < sl + ONH.nu X) ∧
      (∀ c, .reg c ∈ ps → ∀ slc exc psc, st.status c = .live slc exc psc →
        (ghost.clipPt c).getD slc = (ghost.clipPt X).getD sl ∧
        ParentAlign ONH c slc exc (some (sl + ONH.nu X))))
    (hpar_on_stack : ∀ P, ONH.forest.parent X = some P → onStack P) :
    let st' := { st with status := Function.update st.status X newSt }
    StructInv ONH cuts st' onStack ∧
    GhostInv ONH st' ghost onStack ∧
    evalPot ONH st' ghost onStack =
      evalPot ONH st ghost (fun u => onStack u ∨ u = X) + liveNodePot ONH st' ghost X := by
  intro st'
  have hX_ne_leaf : ∀ x : Fin D.N, ONH.leaf x ≠ X := fun x h => by
    have := isInternal_leaf_false ONH x; rw [h, hXI] at this; cases this
  have hst'_eq_other : ∀ w, w ≠ X → st'.status w = st.status w := fun w hw => Function.update_of_ne hw _ _
  have hst'_X : st'.status X = newSt := Function.update_self X newSt st.status
  have hinv' : StructInv ONH cuts st' onStack :=
    { vc := hinv.vc
      sfm_valid := hinv.sfm_valid
      emit_iff_leaf_ret := fun x => by rw [hst'_eq_other _ (hX_ne_leaf x)]; exact hinv.emit_iff_leaf_ret x
      emit_relaxed := hinv.emit_relaxed
      leaf_never_live := fun x => by rw [hst'_eq_other _ (hX_ne_leaf x)]; exact hinv.leaf_never_live x
      unopened_desc := fun u w hu haw => by
        by_cases huX : u = X
        · subst u; rw [hst'_X] at hu; exact absurd hu hnew_not_unop
        · rw [hst'_eq_other u huX] at hu
          by_cases hwX : w = X
          · subst w; exact absurd (hinv.unopened_desc u X hu haw) hX_not_unop
          · rw [hst'_eq_other w hwX]; exact hinv.unopened_desc u w hu haw
      root_unopened_exact := fun r hr hru => by
        by_cases hrX : r = X
        · subst r; rw [hst'_X] at hru; exact absurd hru hnew_not_unop
        · rw [hst'_eq_other r hrX] at hru; exact hinv.root_unopened_exact r hr hru
      live_valid := fun Y slY exY psY hnotY hsY => by
        by_cases hYX : Y = X
        · subst Y; rw [hst'_X] at hsY; exact ⟨hXI, (hnew_live slY exY psY hsY).1⟩
        · rw [hst'_eq_other Y hYX] at hsY
          have ⟨hYI, hpvY⟩ := hinv.live_valid Y slY exY psY (fun h => hnotY (h.elim id (fun heq => absurd heq hYX))) hsY
          have hnot_par : ONH.forest.parent X ≠ some Y := fun hp => hnotY (hpar_on_stack Y hp)
          have hchild_ne : ∀ c, ONH.forest.parent c = some Y → c ≠ X := fun c hc h => by subst c; exact hnot_par hc
          refine ⟨hYI, ⟨hpvY.wf, hpvY.ordered, ?_, ?_, ?_⟩⟩
          · intro l r hm
            have h0 := hpvY.unreg_exact l r hm
            refine ⟨h0.1, fun k hk hk1 hk2 => ?_⟩
            have hpk := (ONH.childOrder_mem Y _).mp (List.getElem_mem hk)
            rw [hst'_eq_other _ (hchild_ne _ hpk)]; exact h0.2 k hk hk1 hk2
          · intro c hm hcu
            have hpc := hpvY.wf (.reg c) hm
            rw [hst'_eq_other c (hchild_ne c hpc)] at hcu
            exact hpvY.reg_exact c hm hcu
          · intro c hpc
            rw [hst'_eq_other c (hchild_ne c hpc)]; exact hpvY.cover c hpc }
  have hg' : GhostInv ONH st' ghost onStack :=
    { unop_not_regd := fun u w hu hpw => by
        by_cases huX : u = X
        · subst u; rw [hst'_X] at hu; exact absurd hu hnew_not_unop
        · rw [hst'_eq_other u huX] at hu; exact hg.unop_not_regd u w hu hpw
      live_ghost := fun Y slY exY psY hnotY hsY => by
        by_cases hYX : Y = X
        · subst Y; rw [hst'_X] at hsY
          obtain ⟨hpvX, h2, h2b, h3, h4, hch⟩ := hnew_live slY exY psY hsY
          refine ⟨h2, h2b, h3, h4, fun c hc slc exc psc hsc => ?_,
            fun P _ _ _ hnotP hp _ => absurd (hpar_on_stack P hp) hnotP⟩
          have hc_ne : c ≠ X := fun h => by
            subst c; have := ONH.forest.depth_parent X X (hpvX.wf (.reg X) hc); omega
          rw [hst'_eq_other c hc_ne] at hsc
          exact (hch c hc slc exc psc hsc).1
        · rw [hst'_eq_other Y hYX] at hsY
          obtain ⟨h1, h1b, h2, h3, h3b, h4⟩ := hg.live_ghost Y slY exY psY (fun h => hnotY (h.elim id (fun heq => absurd heq hYX))) hsY
          have hnot_par : ONH.forest.parent X ≠ some Y := fun hp => hnotY (hpar_on_stack Y hp)
          have hchild_ne : ∀ c, ONH.forest.parent c = some Y → c ≠ X := fun c hc h => by subst c; exact hnot_par hc
          refine ⟨h1, h1b, ⟨fun c hc => ?_, h2.2⟩, h3, fun c hc slc exc psc hsc => ?_, fun P slP expP psP hnotP hp hP => ?_⟩
          · have hpc := (hinv.live_valid Y slY exY psY (fun h => hnotY (h.elim id (fun heq => absurd heq hYX))) hsY).2.wf (.reg c) hc
            rw [hst'_eq_other c (hchild_ne c hpc)]; exact h2.1 c hc
          · have hpc := (hinv.live_valid Y slY exY psY (fun h => hnotY (h.elim id (fun heq => absurd heq hYX))) hsY).2.wf (.reg c) hc
            rw [hst'_eq_other c (hchild_ne c hpc)] at hsc
            exact h3b c hc slc exc psc hsc
          · by_cases hPX : P = X
            · subst P
              rw [hst'_X] at hP
              obtain ⟨hpvX, _, _, _, _, hchild_pa⟩ := hnew_live slP expP psP hP
              rcases hpvX.cover Y hp with hret | hreg | ⟨l, r, hunr, hl1, hl2⟩
              · rw [hst'_eq_other Y hYX, hsY] at hret; cases hret
              · exact (hchild_pa Y hreg slY exY psY hsY).2
              · have hlt_Y := List.idxOf_lt_length_iff.mpr ((ONH.childOrder_mem X Y).mpr hp)
                have hget_Y := List.getElem_idxOf hlt_Y
                have hun := (hpvX.unreg_exact l r hunr).2 ((ONH.childOrder X).idxOf Y) hlt_Y hl1 hl2
                rw [hget_Y, hst'_eq_other Y hYX, hsY] at hun; cases hun
            · rw [hst'_eq_other P hPX] at hP
              exact h4 P slP expP psP (fun h => hnotP (h.elim id (fun heq => absurd heq hPX))) hp hP }
  have hpot : evalPot ONH st' ghost onStack =
      evalPot ONH st ghost (fun u => onStack u ∨ u = X) + liveNodePot ONH st' ghost X := by
    rw [evalPot_checkout ONH st' ghost onStack X hnot]
    congr 1
    unfold evalPot
    have hopen_eq : ∑ u : Fin ONH.K, (match st'.status u with | .unopened => openBudget ONH u | _ => 0) =
        ∑ u : Fin ONH.K, (match st.status u with | .unopened => openBudget ONH u | _ => 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huX : u = X
      · subst u; rw [hst'_X]
        cases h1 : newSt <;> cases h2 : st.status X
        all_goals first | rfl | exact absurd h1 hnew_not_unop | exact absurd h2 hX_not_unop
      · rw [hst'_eq_other u huX]
    have hlive_eq : ∑ u : Fin ONH.K, (if onStack u ∨ u = X then 0 else liveNodePot ONH st' ghost u) =
        ∑ u : Fin ONH.K, (if onStack u ∨ u = X then 0 else liveNodePot ONH st ghost u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rfl
      · have hu_ne : u ≠ X := fun h => hu (Or.inr h)
        have hnot_u : ¬ onStack u := fun h => hu (Or.inl h)
        unfold liveNodePot
        rw [hst'_eq_other u hu_ne]
        cases hsU : st.status u with
        | unopened => rfl
        | retired => rfl
        | live slU exU psU =>
          dsimp only
          have hnot_par : ONH.forest.parent X ≠ some u := fun hp => hnot_u (hpar_on_stack u hp)
          have hpvU := (hinv.live_valid u slU exU psU hu hsU).2
          congr 2; apply List.map_congr_left; intro q hq
          cases q with
          | reg c =>
            have hc_ne : c ≠ X := fun h => by subst c; exact hnot_par (hpvU.wf (.reg X) hq)
            unfold piecePotBefore; simp only [hst'_eq_other c hc_ne]
          | unreg l r => rfl
    dsimp only [st'] at hopen_eq hlive_eq ⊢
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl hopen_eq) (by convert hlive_eq)
  exact ⟨hinv', hg', hpot⟩

set_option maxHeartbeats 800000 in
/-- Structural, alignment, clean-before, and amortized cost spec of `visitSlots` (handles both
ordinary evaluation Lemma 4.7 and clipped-cell evaluation Lemma 7.7 simultaneously!). -/
theorem visitSlots_struct_cost {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (env : ClipEnv ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN))
    (X : Fin ONH.K) (hXI : ONH.isInternal X = true)
    (hvc : VisitChildSpec ONH env X visitChild)
    (u v : ℝ) (cap cap' : WithTop ℝ) (parentB : Option ℝ)
    (huv : u < v) (hcap_le : cap' ≤ cap) (hw : ValidWindow env v cap parentB) :
    ∀ (fuel : ℕ) (slotLo expiry : ℝ) (pieces : List (EvalPiece ONH.K))
      (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
      (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
      cap' = min cap (expiry : WithTop ℝ) →
      (min v expiry < slotLo ∨ slotsLeft slotLo (min v expiry) (ONH.nu X) + 1 ≤ fuel) →
      StructInv ONH cuts st (fun w => onStack w ∨ w = X) →
      GhostInv ONH st ghost (fun w => onStack w ∨ w = X) →
      ¬ onStack X →
      (∀ A, ONH.forest.IsAncestor A X → A ≠ X → onStack A) →
      (∀ w, ONH.forest.IsAncestor X w → w ≠ X → ¬ onStack w) →
      (slotLo < v → ∀ w cPt, ONH.forest.IsAncestor X w → ghost.clipPt w = some cPt →
        ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo) →
      (∀ w cPt, ONH.forest.IsAncestor X w → ghost.clipPt w = some cPt →
        ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v = hi ∧ cPt = hi)) →
      (st.status X ≠ .unopened ∧ st.status X ≠ .retired) →
      CleanBefore st X (max u slotLo) →
      slotLo ≤ expiry →
      (slotLo : WithTop ℝ) ≤ cap' →
      slotLo ≤ v →
      (slotLo = v → ghost.clipPt X = none) →
      u < slotLo + ONH.nu X →
      ParentAlign ONH X slotLo expiry parentB →
      (∀ cPt, ghost.clipPt X = some cPt → slotLo < cPt ∧ cPt < slotLo + ONH.nu X) →
      PiecesValid ONH X cuts st pieces →
      PiecesGhostValid ONH X slotLo st ghost pieces →
      (∀ c, .reg c ∈ pieces → ∀ slc exc psc, st.status c = .live slc exc psc →
        ParentAlign ONH c slc exc (some (slotLo + ONH.nu X)) ∧
        (ghost.clipPt c).getD slc = max u slotLo ∧ (max u slotLo : WithTop ℝ) ≤ cap') →
      let stF := (visitSlots aux visitChild X u v cap' fuel slotLo expiry pieces st).val
      ∃ (cuts' : Finset ℕ) (ghost' : GhostState ONH),
        StructInv ONH cuts' stF onStack ∧
        GhostInv ONH stF ghost' onStack ∧
        cuts ⊆ cuts' ∧
        (∀ k ∈ cuts', k ∈ cuts ∨ (ONH.leafLo X < k ∧ k < ONH.leafHi X)) ∧
        (∀ w, ¬ ONH.forest.IsAncestor X w →
          stF.status w = st.status w ∧ ghost'.clipPt w = ghost.clipPt w ∧
          ghost'.regd w = ghost.regd w ∧ ghost'.unregBound w = ghost.unregBound w) ∧
        (∀ w cPt, ONH.forest.IsAncestor X w → ghost'.clipPt w = some cPt →
          ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v = hi ∧ cPt = hi)) ∧
        (∀ y, ¬ ONH.forest.IsAncestor X (ONH.leaf y) → stF.emitted y = st.emitted y) ∧
        (∀ y, stF.tent y ≤ st.tent y) ∧
        (∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → stF.emitted y = (d : WithTop ℝ)) ∧
        (∀ w, st.status w = .retired → stF.status w = .retired) ∧
        (∀ w, st.status w ≠ .unopened → stF.status w ≠ .unopened) ∧
        (∀ y (t : ℝ), (t : WithTop ℝ) ≤ st.tent y → t ≤ u → (t : WithTop ℝ) ≤ stF.tent y) ∧
        ExtDecrease ONH X u st stF ∧
        (∀ x, ActiveUnder stF X x → (v : WithTop ℝ) ≤ stF.tent x ∨ cap' < stF.tent x) ∧
        (∀ sl' ex' ps', stF.status X = .live sl' ex' ps' →
          ex' = expiry ∧ v ≤ expiry ∧ (v : WithTop ℝ) ≤ cap' ∧
          sl' ≤ expiry ∧ (sl' : WithTop ℝ) ≤ cap' ∧ (ghost'.clipPt X).getD sl' = v ∧
          sl' ≤ v ∧ v < sl' + ONH.nu X ∧
          ParentAlign ONH X sl' ex' parentB) ∧
        stF.status X ≠ .unopened ∧
        ((visitSlots aux visitChild X u v cap' fuel slotLo expiry pieces st).cost : ℝ) +
          evalPot ONH stF ghost' onStack ≤
        evalPot ONH st ghost (fun w => onStack w ∨ w = X) +
          evalC0 * (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) +
          (pieces.map (piecePotBefore ONH st ghost X slotLo (ghost.clipPt X).isSome)).sum + 10 := by
  intro fuel
  induction fuel with
  | zero =>
    intro slotLo expiry pieces cuts st ghost onStack _ hcap_eq hfuel hinv hg hnot hstack_anc hstack_strict
      _ _ hX_not hclean hsl_ex hsl_cap hsl_le_v _ hu_b hpa hcl hpv hpg hpa_ch
    exfalso
    have hle_min : slotLo ≤ min v expiry := le_min hsl_le_v hsl_ex
    rcases hfuel with h | h
    · exact not_lt_of_ge hle_min h
    · omega
  | succ fuel ih =>
    intro slotLo expiry pieces cuts st ghost onStack _ hcap_eq hfuel hinv hg hnot hstack_anc hstack_strict
      hclip_sub hclip_out hX_not hclean hsl_ex hsl_cap hsl_le_v hsl_eq_v hu_b hpa hcl hpv hpg hpa_ch
    have hnuX : 0 < ONH.nu X := ONH.nu_pos X hXI
    have hC0_pos : (0 : ℝ) < evalC0 := by have := evalC0_ge; linarith
    have hpar_on_stack : ∀ P, ONH.forest.parent X = some P → onStack P := fun P hp =>
      hstack_anc P (ONH.forest.isAncestor_parent hp) (fun h => by have := ONH.forest.depth_parent X P hp; rw [h] at this; omega)
    have hX_ne_child : ∀ c, ONH.forest.parent c = some X → c ≠ X := fun c hp h => by
      have := ONH.forest.depth_parent c X hp; rw [h] at this; omega
    have hpieces_pot_nn : 0 ≤ (pieces.map (piecePotBefore ONH st ghost X slotLo (ghost.clipPt X).isSome)).sum :=
      List.sum_nonneg fun r hr => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
        exact piecePotBefore_nonneg ONH st ghost hXI slotLo (ghost.clipPt X).isSome q
    cases pieces with
    | nil =>
      have ⟨hinv', hg', hpot'⟩ := checkin_live_or_ret hXI hinv hg hnot hX_not.1 .retired
        (by intro h; cases h) (fun _ _ _ h => by cases h) hpar_on_stack
      simp only [visitSlots, Comp.emit_val, Comp.emit_cost]
      refine ⟨cuts, ghost, hinv', hg', Finset.Subset.refl _, fun _ h => Or.inl h,
        fun w hw => ⟨Function.update_of_ne (fun h : w = X => hw (h ▸ ONH.forest.isAncestor_refl X)) _ _, rfl, rfl, rfl⟩,
        hclip_out,
        fun _ _ => trivial, fun _ => le_refl _, fun _ _ h => h,
        fun w hw => by
          by_cases hwX : w = X
          · subst w; rw [Function.update_self]
          · rw [Function.update_of_ne hwX]; exact hw,
        fun w hw => by
          by_cases hwX : w = X
          · subst w; rw [Function.update_self]; intro h; cases h
          · rw [Function.update_of_ne hwX]; exact hw,
        fun _ _ h _ => h, extDecrease_refl ONH X u st,
        fun x ⟨hax, hact⟩ => absurd (Function.update_self X .retired st.status) (hact X (ONH.forest.isAncestor_refl X) hax),
        (fun _ _ _ hs => by rw [Function.update_self] at hs; cases hs),
        (by rw [Function.update_self]; intro h; cases h), ?_⟩
      have hlive0 : liveNodePot ONH { st with status := Function.update st.status X .retired } ghost X = 0 := by
        unfold liveNodePot; dsimp only; rw [Function.update_self]
      have hown_nn : 0 ≤ evalC0 * (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) :=
        mul_nonneg (le_of_lt hC0_pos) (Nat.cast_nonneg _)
      rw [hpot', hlive0, add_zero]
      simp only [List.map_nil, List.sum_nil, add_zero]
      push_cast; linarith
    | cons p0 ps0 =>
      have hlt_iff : (Comp.realLt slotLo v).val = true ↔ slotLo < v := by simp [Comp.realLt]
      have hleCap_true : (KeyEntry.compWithTopLe (slotLo : WithTop ℝ) cap').val = true :=
        (KeyEntry.compWithTopLe_val (slotLo : WithTop ℝ) cap').mpr hsl_cap
      have hrc_lt : (Comp.realLt slotLo v).cost = 1 := rfl
      simp only [visitSlots, Comp.bind_val', Comp.bind_cost', KeyEntry.compWithTopLe_cost, hleCap_true,
        Bool.and_true]
      set pieces := p0 :: ps0
      by_cases hltV : slotLo < v
      · have hltV_true : (Comp.realLt slotLo v).val = true := hlt_iff.mpr hltV
        set b := slotLo + ONH.nu X
        set u' := max u slotLo
        set v' := min v b
        have hsu : slotLo ≤ u' := le_max_right u slotLo
        have huv' : u' < v' := lt_min (max_lt huv hltV) (max_lt hu_b (by linarith))
        have hvb : v' ≤ b := min_le_right v b
        have hw_child : ValidWindow env v' cap' (some b) := by
          refine ⟨?_, fun lo hi hcell => le_trans (min_le_left v b) (hw.2.1 lo hi hcell),
            fun b' hb' => by cases Option.some.inj hb'; exact min_le_right v b⟩
          by_cases hbv : b ≤ v
          · have hv_eq : v' = b := min_eq_right hbv
            exact Or.inr (Or.inl (by rw [hv_eq]))
          · have hvb_lt : v < b := not_le.mp hbv
            have hv_eq : v' = v := min_eq_left (le_of_lt hvb_lt)
            rw [hv_eq]
            rcases hw.1 with hlt | hpar | hex
            · exact Or.inl (lt_of_le_of_lt hcap_le hlt)
            · have hex_lt : expiry < v := parentAlign_no_clip hXI (hpar ▸ hpa) hltV hvb_lt
              exact Or.inl (lt_of_le_of_lt (hcap_eq ▸ min_le_right _ _) (WithTop.coe_lt_coe.mpr hex_lt))
            · exact Or.inr (Or.inr hex)
        have hstack_all : ∀ A, ONH.forest.IsAncestor A X → onStack A ∨ A = X := fun A hA =>
          if h : A = X then Or.inr h else Or.inl (hstack_anc A hA h)
        have hstack_strict' : ∀ w, ONH.forest.IsAncestor X w → w ≠ X → ¬ (onStack w ∨ w = X) :=
          fun w hw hne h => h.elim (hstack_strict w hw hne) hne
        have hclip_todo0 : ∀ q ∈ pieces, ∀ w cPt, pieceAnc ONH X q w →
            ghost.clipPt w = some cPt → ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo := by
          intro q hq w cPt hpw hw_cl lo hi hcell
          have hXw : ONH.forest.IsAncestor X w := by
            cases q with
            | reg c => exact ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent (hpv.wf (.reg c) hq)) hpw
            | unreg l r =>
              obtain ⟨k, hk, _, _, hkw⟩ := hpw
              exact ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent ((ONH.childOrder_mem X _).mp (List.getElem_mem hk))) hkw
          exact hclip_sub hltV w cPt hXw hw_cl lo hi hcell
        have hclip_all0 : ∀ w cPt, ONH.forest.IsAncestor X w → w ≠ X → ghost.clipPt w = some cPt →
            ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v' = hi ∧ cPt = hi) :=
          fun w cPt hXw _ hw_cl lo hi hcell => Or.inl (hclip_sub hltV w cPt hXw hw_cl lo hi hcell)
        have hzg0 : ZipperGhost ONH X slotLo b u' v' cap' st ghost [] pieces :=
          { done_ghost := ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
            done_align := fun _ h => by cases h
            done_clean := fun _ h => by cases h
            todo_reg := fun c hc => by
              obtain ⟨slc, exc, psc, hsc, hge⟩ := hpg.1 c hc
              obtain ⟨hpa_c, hres_c, hu'_cap⟩ := hpa_ch c hc slc exc psc hsc
              exact Or.inl ⟨slc, exc, psc, hsc, hge, hpa_c, hres_c, hu'_cap⟩
            todo_unreg := hpg.2 }
        have hzFuel : zipperMeasure pieces < 4 * aux.childLen X + 2 := by
          have h1 := zipperMeasure_le_four_mul ONH X pieces 0 hpv.wf hpv.ordered (fun _ _ => Nat.zero_le _)
          rw [Nat.sub_zero] at h1; rw [aux.childLen_spec X]; omega
        have hpv0 : PiecesValid ONH X cuts st (([] : List (EvalPiece ONH.K)).reverse ++ pieces) := by
          simpa using hpv
        obtain ⟨cuts1, ghost1, hinv1, hg1, hcuts1_sub, hcuts1_new, hloc1, hclip1_sub, hem_out1, htent1_le,
          hem_mon1, hret_mon1, hunop_mon1, htent1_ge_u', hext1, hpv1, hpg1, hpa_ch1, hclean1, hpot1⟩ :=
          scanZipper_struct_cost aux env visitChild X hXI hvc slotLo b u' v' cap' (ghost.clipPt X).isSome
            rfl hsu huv' hvb hw_child (4 * aux.childLen X + 2) [] pieces cuts st ghost
            (fun w => onStack w ∨ w = X) hzFuel hinv hg hstack_all hstack_strict' hclip_todo0 hclip_all0
            hX_not hclean hpv0 hzg0
        set resZ := (scanZipper aux visitChild X b u' v' cap' (4 * aux.childLen X + 2) [] pieces st).val
        set pieces' := resZ.1
        set st1 := resZ.2
        have hX_loc1 := hloc1 X (Or.inr rfl)
        have hown_pos : 1 ≤ remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome :=
          remVisits_pos hsl_ex (ghost.clipPt X).isSome
        have hpieces'_after_nn : 0 ≤ (pieces'.map (piecePotAfter ONH st1 ghost1 X slotLo (ghost.clipPt X).isSome)).sum :=
          List.sum_nonneg fun r hr => by
            obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
            exact piecePotAfter_nonneg ONH st1 ghost1 X slotLo (ghost.clipPt X).isSome q
        have htent1_ge_u : ∀ y (t : ℝ), (t : WithTop ℝ) ≤ st.tent y → t ≤ u → (t : WithTop ℝ) ≤ st1.tent y :=
          fun y t hy ht => htent1_ge_u' y t hy (ht.trans (le_max_left u slotLo))
        have hext1_u : ExtDecrease ONH X u st st1 := by
          intro z hz
          rcases hext1 z hz with heq | ⟨y, e, hy, he, hdst, hle⟩
          · exact Or.inl heq
          · exact Or.inr ⟨y, e, hy, he, hdst, (WithTop.coe_le_coe.mpr (by linarith [le_max_left u slotLo])).trans hle⟩
        have hclip1_out : ∀ w cPt, ONH.forest.IsAncestor X w → ghost1.clipPt w = some cPt →
            ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v = hi ∧ cPt = hi) := by
          intro w cPt hXw hwc lo hi hcell
          by_cases hwX : w = X
          · subst w; rw [hX_loc1.2.1] at hwc; exact Or.inl (hclip_sub hltV X cPt hXw hwc lo hi hcell)
          · rcases hclip1_sub w cPt hXw hwX hwc lo hi hcell with hle | ⟨hv'_hi, hc_hi⟩
            · exact Or.inl hle
            · have hv_le : v ≤ hi := hw.2.1 lo hi hcell
              have hv'_le : v' ≤ v := min_le_left v b
              exact Or.inr ⟨by linarith, hc_hi⟩
        have hret_helper :
            let stR := { st1 with status := Function.update st1.status X .retired }
            StructInv ONH cuts1 stR onStack ∧
            GhostInv ONH stR ghost1 onStack ∧
            (∀ w, ¬ ONH.forest.IsAncestor X w →
              stR.status w = st.status w ∧ ghost1.clipPt w = ghost.clipPt w ∧
              ghost1.regd w = ghost.regd w ∧ ghost1.unregBound w = ghost.unregBound w) ∧
            (∀ w, st.status w = .retired → stR.status w = .retired) ∧
            (∀ w, st.status w ≠ .unopened → stR.status w ≠ .unopened) ∧
            evalPot ONH stR ghost1 onStack = evalPot ONH st1 ghost1 (fun w => onStack w ∨ w = X) := by
          have ⟨hinvF, hgF, hpotF⟩ := checkin_live_or_ret hXI hinv1 hg1 hnot (by rw [hX_loc1.1]; exact hX_not.1)
            .retired (by intro h; cases h) (fun _ _ _ h => by cases h) hpar_on_stack
          have hlive0 : liveNodePot ONH { st1 with status := Function.update st1.status X .retired } ghost1 X = 0 := by
            unfold liveNodePot; dsimp only; rw [Function.update_self]
          refine ⟨hinvF, hgF, ?_, ?_, ?_, by rw [hpotF, hlive0, add_zero]⟩
          · intro w hw
            have hne : w ≠ X := fun h => hw (h.symm ▸ ONH.forest.isAncestor_refl X)
            have ⟨ha, hb, hc, hd⟩ := hloc1 w (Or.inl hw)
            exact ⟨(Function.update_of_ne hne _ _).trans ha, hb, hc, hd hne⟩
          · intro w hw
            by_cases hwX : w = X
            · subst hwX; dsimp only; rw [Function.update_self]
            · dsimp only; rw [Function.update_of_ne hwX]; exact hret_mon1 w hw
          · intro w hw
            by_cases hwX : w = X
            · subst hwX; dsimp only; rw [Function.update_self]; intro h; cases h
            · dsimp only; rw [Function.update_of_ne hwX]; exact hunop_mon1 w hw
        simp only [hltV_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost,
          Comp.realMax_val, Comp.realMax_cost, Comp.realMin_val, Comp.realMin_cost, KeyEntry.compWithTopLe_cost]
        have hresZ_eta : (scanZipper aux visitChild X b u' v' cap' (4 * aux.childLen X + 2) [] pieces st).val = (pieces', st1) := rfl
        rw [show (scanZipper aux visitChild X (slotLo + ONH.nu X) (max u slotLo) (min v (slotLo + ONH.nu X)) cap'
            (4 * aux.childLen X + 2) [] pieces st).val = (pieces', st1) from hresZ_eta]
        dsimp only
        cases hps' : pieces' with
        | nil =>
          obtain ⟨hinvF, hgF, hlocF, hretF, hunopF, hpotF⟩ := hret_helper
          simp only [Comp.emit_val, Comp.emit_cost]
          refine ⟨cuts1, ghost1, hinvF, hgF, hcuts1_sub, hcuts1_new, hlocF, hclip1_out, hem_out1, htent1_le, hem_mon1,
            hretF, hunopF, htent1_ge_u, hext1_u,
            fun x ⟨hax, hact⟩ => absurd (Function.update_self X .retired st1.status) (hact X (ONH.forest.isAncestor_refl X) hax),
            (fun _ _ _ hs => by rw [Function.update_self] at hs; cases hs),
            (by rw [Function.update_self]; intro h; cases h), ?_⟩
          have hown_ge : evalC0 ≤ evalC0 * (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) := by
            have h1 : (1 : ℝ) ≤ (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) := by exact_mod_cast hown_pos
            nlinarith [hC0_pos]
          have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
          have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
          rw [hpotF]
          simp only [List.map_nil, List.sum_nil, add_zero] at hpot1
          rw [hrc_lt]; push_cast
          linarith only [hpot1, hpieces'_after_nn, hown_ge, hC0_val, hκ]
        | cons p1 ps1 =>
          by_cases hvLeCap : (v' : WithTop ℝ) ≤ cap'
          · have hvLeCap_true : (KeyEntry.compWithTopLe (v' : WithTop ℝ) cap').val = true :=
              (KeyEntry.compWithTopLe_val (v' : WithTop ℝ) cap').mpr hvLeCap
            dsimp only [v', b] at hvLeCap_true
            simp only [hvLeCap_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost']
            have hble_iff : (Comp.realLe b v).val = true ↔ b ≤ v := by simp [Comp.realLe]
            have hrc_ble : (Comp.realLe b v).cost = 1 := rfl
            by_cases hbv : b ≤ v
            · -- Advance `slotLo → b` and recurse!
              have hbv_true : (Comp.realLe b v).val = true := hble_iff.mpr hbv
              have hv'_eq : v' = b := min_eq_right hbv
              dsimp only [b] at hbv_true
              simp only [hbv_true, ↓reduceIte]
              let ghost2 : GhostState ONH := { ghost1 with clipPt := Function.update ghost1.clipPt X none }
              have hg2 : GhostInv ONH st1 ghost2 (fun w => onStack w ∨ w = X) :=
                { unop_not_regd := hg1.unop_not_regd
                  live_ghost := fun Y slY exY psY hnotY hsY => by
                    have hYne : Y ≠ X := fun h => hnotY (Or.inr h)
                    obtain ⟨h1, h1b, h2, h3, h3b, h4⟩ := hg1.live_ghost Y slY exY psY hnotY hsY
                    have hclY : ghost2.clipPt Y = ghost1.clipPt Y := Function.update_of_ne hYne _ _
                    refine ⟨h1, hclY ▸ h1b, h2, fun cPt hc => h3 cPt (hclY ▸ hc), fun c hc slc exc psc hsc => ?_, h4⟩
                    have hc_ne : c ≠ X := fun h => by
                      subst c; have hpc := (hinv1.live_valid Y slY exY psY hnotY hsY).2.wf (.reg X) hc
                      exact hnotY (Or.inl (hpar_on_stack Y hpc))
                    have hclc : ghost2.clipPt c = ghost1.clipPt c := Function.update_of_ne hc_ne _ _
                    rw [hclc, hclY]; exact h3b c hc slc exc psc hsc }
              have hpot_g2 : evalPot ONH st1 ghost2 (fun w => onStack w ∨ w = X) =
                  evalPot ONH st1 ghost1 (fun w => onStack w ∨ w = X) := by
                unfold evalPot; congr 1
                refine Finset.sum_congr rfl fun u _ => ?_
                split_ifs with hu
                · rfl
                · have hne : u ≠ X := fun h => hu (Or.inr h)
                  unfold liveNodePot
                  cases st1.status u with
                  | unopened => rfl
                  | retired => rfl
                  | live slU exU psU =>
                    dsimp only
                    have hclU : ghost2.clipPt u = ghost1.clipPt u := Function.update_of_ne hne _ _
                    rw [hclU]; congr 2
              have hb_le_cap' : (b : WithTop ℝ) ≤ cap' := hv'_eq ▸ hvLeCap
              have hb_le_ex : b ≤ expiry := WithTop.coe_le_coe.mp (hb_le_cap'.trans (hcap_eq ▸ min_le_right _ _))
              have hclean_b : CleanBefore st1 X (max u b) := by
                have hmax_eq : max u b = b := max_eq_right (le_of_lt hu_b)
                rw [hmax_eq]
                intro x hx
                rcases hclean1 x hx with h1 | h2
                · rwa [hv'_eq] at h1
                · exact hb_le_cap'.trans (le_of_lt h2)
              have hpg2 : PiecesGhostValid ONH X b st1 ghost2 pieces' := by
                refine ⟨fun c hc => ?_, fun l r hm => ?_⟩
                · obtain ⟨slc, exc, psc, hsc, _⟩ := hpg1.1 c hc
                  have hv_ex := (hpa_ch1 c hc slc exc psc hsc).2.2.2.2.2
                  exact ⟨slc, exc, psc, hsc, hv'_eq ▸ hv_ex⟩
                · obtain ⟨hr1, _, x, hx1, hx2, hx3⟩ := hpg1.2 l r hm
                  have hwf_u := hpv1.wf (.unreg l r) hm
                  have hex_u := hpv1.unreg_exact l r hm
                  have hact_x : ActiveUnder st1 X x := by
                    obtain ⟨t, ht, ht1, ht2, hanc_t⟩ := ((runLeaf_spec ONH hXI hwf_u.1 hwf_u.2).2.2 x).mp ⟨hx1, hx2⟩
                    have hpt := (ONH.childOrder_mem X _).mp (List.getElem_mem ht)
                    refine ⟨ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hpt) hanc_t, fun w hw1 hw2 => ?_⟩
                    by_cases hwX : w = X
                    · subst hwX; rw [hX_loc1.1]; exact hX_not.2
                    · have hlt_d : ONH.forest.depth X < ONH.forest.depth w := by
                        rcases lt_or_eq_of_le hw1.1 with h | h
                        · exact h
                        · exfalso; apply hwX; have := hw1.2; rw [h, ONH.forest.ancestorAt_depth] at this; exact this
                      have hdt := ONH.forest.depth_parent _ X hpt
                      have hdep : ONH.forest.depth ((ONH.childOrder X)[t]'ht) ≤ ONH.forest.depth w := by omega
                      have ha1 := ONH.forest.isAncestor_ancestorAt hdep
                      have hd1 := ONH.forest.depth_ancestorAt hdep
                      have heq := ONH.forest.isAncestor_of_eq_depth (ONH.forest.isAncestor_trans ha1 hw2) hanc_t hd1
                      have hun := hinv1.unopened_desc _ w (hex_u.2 t ht ht1 ht2) (heq ▸ ha1)
                      rw [hun]; intro h; cases h
                  have hb_le_x : (b : WithTop ℝ) ≤ st1.tent x := by
                    have h := hclean_b x hact_x
                    rwa [max_eq_right (le_of_lt hu_b)] at h
                  have hb_le_ub : b ≤ ghost1.unregBound X l r := WithTop.coe_le_coe.mp (hb_le_x.trans hx3)
                  exact ⟨hr1, hb_le_ub, x, hx1, hx2, hx3⟩
              have hpa_ch2 : ∀ c, .reg c ∈ pieces' → ∀ slc exc psc, st1.status c = .live slc exc psc →
                  ParentAlign ONH c slc exc (some (b + ONH.nu X)) ∧
                  (ghost2.clipPt c).getD slc = max u b ∧ (max u b : WithTop ℝ) ≤ cap' := by
                intro c hc slc exc psc hsc
                obtain ⟨hpa_c, hres_c, hv'_cap, _, _, _⟩ := hpa_ch1 c hc slc exc psc hsc
                have hpc : ONH.forest.parent c = some X := hpv1.wf (.reg c) hc
                have hc_not_stack : ¬ (onStack c ∨ c = X) :=
                  hstack_strict' c (ONH.forest.isAncestor_parent hpc) (hX_ne_child c hpc)
                have hcI : ONH.isInternal c = true := (hinv1.live_valid c slc exc psc hc_not_stack hsc).1
                have hmax_eq : max u b = b := max_eq_right (le_of_lt hu_b)
                rw [hmax_eq]
                have hclc : ghost2.clipPt c = ghost1.clipPt c := Function.update_of_ne (hX_ne_child c hpc) _ _
                exact ⟨parentAlign_step_parent hcI hpc hpa_c, hclc ▸ (hv'_eq ▸ hres_c),
                  by rw [← WithTop.coe_max, hmax_eq, ← hv'_eq]; exact hv'_cap⟩
              have hfuel2 : min v expiry < b ∨ slotsLeft b (min v expiry) (ONH.nu X) + 1 ≤ fuel := by
                right
                have hle_min : slotLo ≤ min v expiry := le_min hsl_le_v hsl_ex
                have hstep := slotsLeft_step (lo := slotLo) (hi := min v expiry) hnuX hle_min
                rcases hfuel with h | h
                · exact absurd hle_min (not_le_of_gt h)
                · change slotsLeft (slotLo + ONH.nu X) (min v expiry) (ONH.nu X) + 1 ≤ fuel
                  omega
              have hclip2_sub : b < v → ∀ w cPt, ONH.forest.IsAncestor X w → ghost2.clipPt w = some cPt →
                  ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo := by
                intro hbv_lt w cPt hXw hwc lo hi hcell
                by_cases hwX : w = X
                · subst w; simp [ghost2] at hwc
                · simp only [ghost2, Function.update_of_ne hwX] at hwc
                  rcases hclip1_sub w cPt hXw hwX hwc lo hi hcell with hle | ⟨hv'_hi, _⟩
                  · exact hle
                  · exfalso; have := hw.2.1 lo hi hcell; linarith
              have hclip2_out : ∀ w cPt, ONH.forest.IsAncestor X w → ghost2.clipPt w = some cPt →
                  ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v = hi ∧ cPt = hi) := by
                intro w cPt hXw hwc lo hi hcell
                by_cases hwX : w = X
                · subst w; simp [ghost2] at hwc
                · simp only [ghost2, Function.update_of_ne hwX] at hwc
                  exact hclip1_out w cPt hXw hwc lo hi hcell
              obtain ⟨cuts', ghost', hinvF, hgF, hcuts'_sub, hcuts'_new, hlocF, hclipF, hem_outF, htentF_le, hem_monF,
                hret_monF, hunop_monF, htentF_ge_u, hextF, hcleanF, hliveF, hX_not_unopF, hpotF⟩ :=
                ih b expiry pieces' cuts1 st1 ghost2 onStack hcap_eq hfuel2 hinv1 hg2 hnot hstack_anc hstack_strict
                  hclip2_sub hclip2_out ⟨by rw [hX_loc1.1]; exact hX_not.1, by rw [hX_loc1.1]; exact hX_not.2⟩
                  hclean_b hb_le_ex hb_le_cap' hbv (fun _ => by simp [ghost2]) (by linarith) (parentAlign_step_self hpa)
                  (fun _ h => by simp [ghost2] at h) hpv1 hpg2 hpa_ch2
              have hown_step : evalC0 * (remVisits b expiry (ONH.nu X) (ghost2.clipPt X).isSome : ℝ) + evalC0 ≤
                  evalC0 * (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) := by
                have h1 := remVisits_advance (lo := slotLo) (hi := expiry) hnuX hsl_ex (ghost.clipPt X).isSome (ghost2.clipPt X).isSome
                have h1r : (remVisits b expiry (ONH.nu X) (ghost2.clipPt X).isSome : ℝ) + 1 ≤
                    (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) := by exact_mod_cast h1
                nlinarith [hC0_pos]
              have hps_step : (pieces'.map (piecePotBefore ONH st1 ghost2 X b (ghost2.clipPt X).isSome)).sum ≤
                  (pieces'.map (piecePotAfter ONH st1 ghost1 X slotLo (ghost.clipPt X).isSome)).sum := by
                have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℝ), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
                  intro α l f g hfg
                  induction l with
                  | nil => simp
                  | cons a tl ihtl =>
                    simp only [List.map_cons, List.sum_cons]
                    linarith [hfg a (List.mem_cons_self ..), ihtl (fun x hx => hfg x (List.mem_cons_of_mem _ hx))]
                apply hsum_le
                intro q hq
                cases q with
                | reg c =>
                  obtain ⟨slc, exc, psc, hsc, hge_sl⟩ := hpg1.1 c hq
                  unfold piecePotBefore piecePotAfter; simp only [hsc]
                  have hadv := remVisits_advance (lo := slotLo) (hi := exc) hnuX hge_sl (ghost.clipPt X).isSome (ghost2.clipPt X).isSome
                  have hpos := remVisits_pos (lo := slotLo) (hi := exc) (nu := ONH.nu X) hge_sl (ghost.clipPt X).isSome
                  have hle : (remVisits b exc (ONH.nu X) (ghost2.clipPt X).isSome : ℝ) ≤
                      ((remVisits slotLo exc (ONH.nu X) (ghost.clipPt X).isSome - 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show remVisits (slotLo + ONH.nu X) exc (ONH.nu X) (ghost2.clipPt X).isSome ≤
                      remVisits slotLo exc (ONH.nu X) (ghost.clipPt X).isSome - 1 by omega)
                  nlinarith [hC0_pos]
                | unreg l r =>
                  obtain ⟨_, hge_sl, _⟩ := hpg1.2 l r hq
                  unfold piecePotBefore piecePotAfter; dsimp only
                  have hadv := remVisits_advance (lo := slotLo) (hi := ghost1.unregBound X l r) hnuX hge_sl (ghost.clipPt X).isSome (ghost2.clipPt X).isSome
                  have hpos := remVisits_pos (lo := slotLo) (hi := ghost1.unregBound X l r) (nu := ONH.nu X) hge_sl (ghost.clipPt X).isSome
                  have hle : (remVisits b (ghost1.unregBound X l r) (ONH.nu X) (ghost2.clipPt X).isSome : ℝ) ≤
                      ((remVisits slotLo (ghost1.unregBound X l r) (ONH.nu X) (ghost.clipPt X).isSome - 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show remVisits (slotLo + ONH.nu X) (ghost1.unregBound X l r) (ONH.nu X) (ghost2.clipPt X).isSome ≤
                      remVisits slotLo (ghost1.unregBound X l r) (ONH.nu X) (ghost.clipPt X).isSome - 1 by omega)
                  nlinarith [hC0_pos]
              rw [hps'] at hinvF hgF hlocF hem_outF htentF_le hem_monF hret_monF hunop_monF htentF_ge_u hextF hcleanF hliveF hX_not_unopF hpotF hps_step
              refine ⟨cuts', ghost', hinvF, hgF, Finset.Subset.trans hcuts1_sub hcuts'_sub,
                fun k hk => (hcuts'_new k hk).elim (hcuts1_new k) Or.inr, ?_, hclipF,
                fun y hy => (hem_outF y hy).trans (hem_out1 y hy),
                fun y => (htentF_le y).trans (htent1_le y),
                fun y d hy => hem_monF y d (hem_mon1 y d hy),
                fun w hw => hret_monF w (hret_mon1 w hw),
                fun w hw => hunop_monF w (hunop_mon1 w hw),
                fun y t hy ht => htentF_ge_u y t (htent1_ge_u y t hy ht) ht,
                extDecrease_trans hext1_u hextF (le_refl u), hcleanF, hliveF, hX_not_unopF, ?_⟩
              · intro w hw
                have hne : w ≠ X := fun h => hw (h ▸ ONH.forest.isAncestor_refl X)
                have ⟨ha1, hb1, hc1, hd1⟩ := hloc1 w (Or.inl hw)
                have ⟨ha2, hb2, hc2, hd2⟩ := hlocF w hw
                exact ⟨ha2.trans ha1, hb2.trans ((Function.update_of_ne hne _ _).trans hb1),
                  hc2.trans hc1, hd2.trans (hd1 hne)⟩
              · have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
                have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
                rw [hpot_g2] at hpotF
                rw [hps'] at hpot1
                simp only [List.map_nil, List.sum_nil, add_zero] at hpot1
                rw [hrc_lt, hrc_ble]; push_cast
                linarith only [hpot1, hpotF, hown_step, hps_step, hC0_val, hκ]
            · -- Clipped (`v < b`)! Retain `slotLo`, set `ghost.clipPt X := some v`, check `X` back in!
              have hbv_false : (Comp.realLe b v).val = false := by
                cases h : (Comp.realLe b v).val
                · rfl
                · exact absurd (hble_iff.mp h) hbv
              have hvb_lt : v < b := not_le.mp hbv
              have hv'_eq : v' = v := min_eq_left (le_of_lt hvb_lt)
              dsimp only [b] at hbv_false
              simp only [hbv_false, Bool.false_eq_true, ↓reduceIte, Comp.emit_val, Comp.emit_cost]
              have ⟨loC, hcell_v⟩ := validWindow_no_double_clip hXI hw hpa hltV hvb_lt (hcap_eq ▸ hv'_eq ▸ hvLeCap)
              have hcl_none : ghost.clipPt X = none := by
                cases h : ghost.clipPt X with
                | none => rfl
                | some cPt =>
                  exfalso
                  have hc1 := (hcl cPt h).1
                  have hc2 := hclip_sub hltV X cPt (ONH.forest.isAncestor_refl X) h loC v hcell_v
                  have hnu_le := env.nu_le_cell loC v hcell_v X hXI
                  linarith
              let ghost2 : GhostState ONH := { ghost1 with clipPt := Function.update ghost1.clipPt X (some v) }
              have hg2 : GhostInv ONH st1 ghost2 (fun w => onStack w ∨ w = X) :=
                { unop_not_regd := hg1.unop_not_regd
                  live_ghost := fun Y slY exY psY hnotY hsY => by
                    have hYne : Y ≠ X := fun h => hnotY (Or.inr h)
                    obtain ⟨h1, h1b, h2, h3, h3b, h4⟩ := hg1.live_ghost Y slY exY psY hnotY hsY
                    have hclY : ghost2.clipPt Y = ghost1.clipPt Y := Function.update_of_ne hYne _ _
                    refine ⟨h1, hclY ▸ h1b, h2, fun cPt hc => h3 cPt (hclY ▸ hc), fun c hc slc exc psc hsc => ?_, h4⟩
                    have hc_ne : c ≠ X := fun h => by
                      subst c; have hpc := (hinv1.live_valid Y slY exY psY hnotY hsY).2.wf (.reg X) hc
                      exact hnotY (Or.inl (hpar_on_stack Y hpc))
                    have hclc : ghost2.clipPt c = ghost1.clipPt c := Function.update_of_ne hc_ne _ _
                    rw [hclc, hclY]; exact h3b c hc slc exc psc hsc }
              have hpot_g2 : evalPot ONH st1 ghost2 (fun w => onStack w ∨ w = X) =
                  evalPot ONH st1 ghost1 (fun w => onStack w ∨ w = X) := by
                unfold evalPot; congr 1
                refine Finset.sum_congr rfl fun u _ => ?_
                split_ifs with hu
                · rfl
                · have hne : u ≠ X := fun h => hu (Or.inr h)
                  unfold liveNodePot
                  cases st1.status u with
                  | unopened => rfl
                  | retired => rfl
                  | live slU exU psU =>
                    dsimp only
                    have hclU : ghost2.clipPt u = ghost1.clipPt u := Function.update_of_ne hne _ _
                    rw [hclU]; congr 2
              have hpv1_upd : PiecesValid ONH X cuts1 { st1 with status := Function.update st1.status X (.live slotLo expiry pieces') } pieces' :=
                { wf := hpv1.wf, ordered := hpv1.ordered
                  unreg_exact := fun l r hm => ⟨(hpv1.unreg_exact l r hm).1, fun k hk hk1 hk2 => by
                    have hpk := (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
                    dsimp only; rw [Function.update_of_ne (hX_ne_child _ hpk)]; exact (hpv1.unreg_exact l r hm).2 k hk hk1 hk2⟩
                  reg_exact := fun c hm hcu => by
                    dsimp only at hcu; rw [Function.update_of_ne (hX_ne_child c (hpv1.wf (.reg c) hm))] at hcu; exact hpv1.reg_exact c hm hcu
                  cover := fun c hpc => by dsimp only; rw [Function.update_of_ne (hX_ne_child c hpc)]; exact hpv1.cover c hpc }
              have hpg1_upd : PiecesGhostValid ONH X slotLo { st1 with status := Function.update st1.status X (.live slotLo expiry pieces') } ghost2 pieces' :=
                ⟨fun c hc => by dsimp only; rw [Function.update_of_ne (hX_ne_child c (hpv1.wf (.reg c) hc))]; exact hpg1.1 c hc, hpg1.2⟩
              have hv_le_ex : v ≤ expiry := WithTop.coe_le_coe.mp ((hv'_eq ▸ hvLeCap).trans (hcap_eq ▸ min_le_right _ _))
              have ⟨hinvF, hgF, hpotF⟩ := checkin_live_or_ret hXI hinv1 hg2 hnot (by rw [hX_loc1.1]; exact hX_not.1)
                (.live slotLo expiry pieces') (by intro h; cases h)
                (fun sl ex ps heq => by
                  cases heq
                  refine ⟨hpv1_upd, hsl_ex, by simp [ghost2, hv_le_ex], hpg1_upd,
                    fun cPt hc => by simp only [ghost2, Function.update_self, Option.some.injEq] at hc; subst cPt; exact ⟨hltV, hvb_lt⟩,
                    fun c hc slc exc psc hsc => ?_⟩
                  have hpa1 := hpa_ch1 c hc slc exc psc hsc
                  have hc_ne := hX_ne_child c (hpv1.wf (.reg c) hc)
                  exact ⟨by simp only [ghost2, Function.update_self, Function.update_of_ne hc_ne, Option.getD_some]; exact hv'_eq ▸ hpa1.2.1,
                    hpa1.1⟩)
                hpar_on_stack
              have hlive_eq : liveNodePot ONH { st1 with status := Function.update st1.status X (.live slotLo expiry pieces') } ghost2 X =
                  evalC0 * (remVisits slotLo expiry (ONH.nu X) true : ℝ) +
                  (pieces'.map (piecePotBefore ONH st1 ghost2 X slotLo true)).sum := by
                unfold liveNodePot; dsimp only; rw [Function.update_self]; simp only [ghost2, Function.update_self, Option.isSome_some]
                congr 2; apply List.map_congr_left; intro q hq
                cases q with
                | reg c => unfold piecePotBefore; simp only [Function.update_of_ne (hX_ne_child c (hpv1.wf (.reg c) hq))]
                | unreg l r => rfl
              have hown_clip : evalC0 * (remVisits slotLo expiry (ONH.nu X) true : ℝ) + evalC0 =
                  evalC0 * (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) := by
                rw [hcl_none]; simp only [Option.isSome_none]
                have h1 : (remVisits slotLo expiry (ONH.nu X) true : ℝ) + 1 =
                    (remVisits slotLo expiry (ONH.nu X) false : ℝ) := by exact_mod_cast remVisits_clip hsl_ex
                nlinarith
              have hps_clip : (pieces'.map (piecePotBefore ONH st1 ghost2 X slotLo true)).sum =
                  (pieces'.map (piecePotAfter ONH st1 ghost1 X slotLo (ghost.clipPt X).isSome)).sum := by
                rw [hcl_none]; simp only [Option.isSome_none]
                congr 1; apply List.map_congr_left; intro q hq
                cases q with
                | reg c =>
                  obtain ⟨slc, exc, psc, hsc, hge_sl⟩ := hpg1.1 c hq
                  unfold piecePotBefore piecePotAfter; simp only [hsc]
                  have h1 := remVisits_clip (lo := slotLo) (hi := exc) (nu := ONH.nu X) hge_sl
                  have h2 : remVisits slotLo exc (ONH.nu X) true = remVisits slotLo exc (ONH.nu X) false - 1 := by omega
                  rw [h2]
                | unreg l r =>
                  obtain ⟨_, hge_sl, _⟩ := hpg1.2 l r hq
                  unfold piecePotBefore piecePotAfter; dsimp only
                  have h1 := remVisits_clip (lo := slotLo) (hi := ghost1.unregBound X l r) (nu := ONH.nu X) hge_sl
                  have h2 : remVisits slotLo (ghost1.unregBound X l r) (ONH.nu X) true =
                      remVisits slotLo (ghost1.unregBound X l r) (ONH.nu X) false - 1 := by omega
                  rw [h2]
              rw [hps'] at hinvF hgF hpotF hlive_eq hps_clip
              refine ⟨cuts1, ghost2, hinvF, hgF, hcuts1_sub, hcuts1_new, ?_, ?_, hem_out1, htent1_le, hem_mon1,
                ?_, ?_, htent1_ge_u, hext1_u, ?_, ?_, (by rw [Function.update_self]; intro h; cases h), ?_⟩
              · intro w hw
                have hne : w ≠ X := fun h => hw (h ▸ ONH.forest.isAncestor_refl X)
                have ⟨ha, hb, hc, hd⟩ := hloc1 w (Or.inl hw)
                exact ⟨(Function.update_of_ne hne _ _).trans ha, (Function.update_of_ne hne _ _).trans hb, hc, hd hne⟩
              · intro w cPt hXw hwc lo hi hcell
                by_cases hwX : w = X
                · subst w; simp only [ghost2, Function.update_self, Option.some.injEq] at hwc
                  rw [hcell_v] at hcell; cases hcell; exact Or.inr ⟨rfl, hwc.symm⟩
                · simp only [ghost2, Function.update_of_ne hwX] at hwc
                  rw [hv'_eq] at hclip1_sub
                  exact hclip1_sub w cPt hXw hwX hwc lo hi hcell
              · intro w hw
                by_cases hwX : w = X
                · subst w; exact absurd (hX_loc1.1.symm ▸ hw) hX_not.2
                · rw [Function.update_of_ne hwX]; exact hret_mon1 w hw
              · intro w hw
                by_cases hwX : w = X
                · subst w; rw [Function.update_self]; intro h; cases h
                · rw [Function.update_of_ne hwX]; exact hunop_mon1 w hw
              · intro x ⟨hax, hact⟩
                have hact1 : ActiveUnder st1 X x := ⟨hax, fun w hw1 hw2 => by
                  by_cases hwX : w = X
                  · subst w; rw [hX_loc1.1]; exact hX_not.2
                  · have := hact w hw1 hw2; dsimp only at this; rwa [Function.update_of_ne hwX] at this⟩
                simpa only [hv'_eq] using hclean1 x hact1
              · intro sl' ex' ps' hs'
                rw [Function.update_self] at hs'; cases hs'
                exact ⟨rfl, hv_le_ex, hv'_eq ▸ hvLeCap, hsl_ex, hsl_cap, by simp [ghost2], le_of_lt hltV, hvb_lt, hpa⟩
              · have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
                have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
                rw [hpotF, hpot_g2, hlive_eq, hps_clip]
                rw [← hps']
                simp only [List.map_nil, List.sum_nil, add_zero] at hpot1
                rw [hrc_lt, hrc_ble]; push_cast
                linarith only [hpot1, hown_clip, hC0_val, hκ]
          · -- `!vLeCap` (`cap' < v'`) → retire `X`!
            have hvLeCap_false : (KeyEntry.compWithTopLe (v' : WithTop ℝ) cap').val = false := by
              cases h : (KeyEntry.compWithTopLe (v' : WithTop ℝ) cap').val
              · rfl
              · exact absurd ((KeyEntry.compWithTopLe_val _ _).mp h) hvLeCap
            dsimp only [v', b] at hvLeCap_false
            simp only [hvLeCap_false, Bool.not_false, ↓reduceIte, Comp.emit_val, Comp.emit_cost]
            obtain ⟨hinvF, hgF, hlocF, hretF, hunopF, hpotF⟩ := hret_helper
            refine ⟨cuts1, ghost1, hinvF, hgF, hcuts1_sub, hcuts1_new, hlocF, hclip1_out, hem_out1, htent1_le, hem_mon1,
              hretF, hunopF, htent1_ge_u, hext1_u,
              fun x ⟨hax, hact⟩ => absurd (Function.update_self X .retired st1.status) (hact X (ONH.forest.isAncestor_refl X) hax),
              (fun _ _ _ hs => by rw [Function.update_self] at hs; cases hs),
              (by rw [Function.update_self]; intro h; cases h), ?_⟩
            have hown_ge : evalC0 ≤ evalC0 * (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) := by
              have h1 : (1 : ℝ) ≤ (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) := by exact_mod_cast hown_pos
              nlinarith [hC0_pos]
            have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
            have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
            rw [hpotF]
            simp only [List.map_nil, List.sum_nil, add_zero] at hpot1
            rw [hrc_lt]; push_cast
            linarith only [hpot1, hpieces'_after_nn, hown_ge, hC0_val, hκ]
      · -- `¬ (slotLo < v)`: since `slotLo ≤ v`, we have `slotLo = v`! Write back `.live slotLo expiry pieces` and exit!
        have hltV_false : (Comp.realLt slotLo v).val = false := by
          cases h : (Comp.realLt slotLo v).val
          · rfl
          · exact absurd (hlt_iff.mp h) hltV
        have hveq : v = slotLo := le_antisymm (not_lt.mp hltV) hsl_le_v
        have hcl_none : ghost.clipPt X = none := hsl_eq_v hveq.symm
        simp only [hltV_false, Bool.false_eq_true, ↓reduceIte, Comp.emit_val, Comp.emit_cost]
        have hpv_upd : PiecesValid ONH X cuts { st with status := Function.update st.status X (.live slotLo expiry pieces) } pieces :=
          { wf := hpv.wf, ordered := hpv.ordered
            unreg_exact := fun l r hm => ⟨(hpv.unreg_exact l r hm).1, fun k hk hk1 hk2 => by
              have hpk := (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
              dsimp only; rw [Function.update_of_ne (hX_ne_child _ hpk)]; exact (hpv.unreg_exact l r hm).2 k hk hk1 hk2⟩
            reg_exact := fun c hm hcu => by
              dsimp only at hcu; rw [Function.update_of_ne (hX_ne_child c (hpv.wf (.reg c) hm))] at hcu; exact hpv.reg_exact c hm hcu
            cover := fun c hpc => by dsimp only; rw [Function.update_of_ne (hX_ne_child c hpc)]; exact hpv.cover c hpc }
        have hpg_upd : PiecesGhostValid ONH X slotLo { st with status := Function.update st.status X (.live slotLo expiry pieces) } ghost pieces :=
          ⟨fun c hc => by dsimp only; rw [Function.update_of_ne (hX_ne_child c (hpv.wf (.reg c) hc))]; exact hpg.1 c hc, hpg.2⟩
        have hmax_sl : max u slotLo = slotLo := max_eq_right (le_of_lt (hveq ▸ huv))
        have ⟨hinvF, hgF, hpotF⟩ := checkin_live_or_ret hXI hinv hg hnot hX_not.1 (.live slotLo expiry pieces)
          (by intro h; cases h)
          (fun sl ex ps heq => by
            cases heq
            exact ⟨hpv_upd, hsl_ex, by rw [hcl_none]; exact hsl_ex, hpg_upd, hcl,
              fun c hc slc exc psc hsc => by
                have hpa_c := hpa_ch c hc slc exc psc hsc
                exact ⟨by rw [hcl_none, Option.getD_none, ← hmax_sl]; exact hpa_c.2.1, hpa_c.1⟩⟩)
          hpar_on_stack
        have hlive_eq : liveNodePot ONH { st with status := Function.update st.status X (.live slotLo expiry pieces) } ghost X =
            evalC0 * (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) +
            (pieces.map (piecePotBefore ONH st ghost X slotLo (ghost.clipPt X).isSome)).sum := by
          unfold liveNodePot; dsimp only; rw [Function.update_self]; dsimp only
          congr 2; apply List.map_congr_left; intro q hq
          cases q with
          | reg c => unfold piecePotBefore; simp only [Function.update_of_ne (hX_ne_child c (hpv.wf (.reg c) hq))]
          | unreg l r => rfl
        refine ⟨cuts, ghost, hinvF, hgF, Finset.Subset.refl _, fun _ h => Or.inl h,
          fun w hw => ⟨Function.update_of_ne (fun h : w = X => hw (h ▸ ONH.forest.isAncestor_refl X)) _ _, rfl, rfl, rfl⟩,
          hclip_out,
          fun _ _ => trivial, fun _ => le_refl _, fun _ _ h => h,
          fun w hw => by
            by_cases hwX : w = X
            · subst w; exact absurd hw hX_not.2
            · rw [Function.update_of_ne hwX]; exact hw,
          fun w hw => by
            by_cases hwX : w = X
            · subst w; rw [Function.update_self]; intro h; cases h
            · rw [Function.update_of_ne hwX]; exact hw,
          fun _ _ h _ => h, extDecrease_refl ONH X u st, ?_, ?_, (by rw [Function.update_self]; intro h; cases h), ?_⟩
        · intro x ⟨hax, hact⟩
          have hact0 : ActiveUnder st X x := ⟨hax, fun w hw1 hw2 => by
            by_cases hwX : w = X
            · subst w; exact hX_not.2
            · have := hact w hw1 hw2; dsimp only at this; rwa [Function.update_of_ne hwX] at this⟩
          left
          have h := hclean x hact0
          exact (WithTop.coe_le_coe.mpr (hveq ▸ le_max_right u slotLo)).trans h
        · intro sl' ex' ps' hs'
          rw [Function.update_self] at hs'; cases hs'
          exact ⟨rfl, hveq ▸ hsl_ex, hveq ▸ hsl_cap, hsl_ex, hsl_cap, by rw [hcl_none]; exact hveq.symm, le_of_eq hveq.symm, by linarith, hpa⟩
        · rw [hpotF, hlive_eq, hrc_lt]; push_cast; linarith


end SSSP.Evaluation
