import SSSP.Outer.OuterSupportJoins

/-! Lemma 8.3 (`lem:support`) for the augmented outer state graph and the constructive
`buildOuterStateGraphAndThreshold` (Section 8.1). The join graph and its reachability helpers
are in `OuterSupportJoins`. -/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

section OuterSupport

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST)

/-- **Lemma 8.3 (`lem:support`, unified for both `≤ W` and `< W`)**:
For any downward-closed threshold predicate `leW : ℝ → Prop` with `leW 0`, two augmented states
`z₁, z₂` lie in the same undirected connected component of the outer threshold join graph
(retaining ordinary block MST edges, state-to-owner-auxiliary joins at `augTheta`, and pivot
corridor edges satisfying `leW`) IF AND ONLY IF they lie in the same strongly connected component
of the directed augmented outer state graph on arcs of length satisfying `leW`! -/
theorem outer_threshold_join_iff_scc {leW : ℝ → Prop}
    (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (z₁ z₂ : AugState D cert hmst) :
    OuterJoinConnected D cert hmst leW z₁ z₂ ↔ OuterDirThresholdSCC D cert hmst leW z₁ z₂ := by
  let G' := outerPrunedGraph D cert hmst
  let P := outerRadialParams D cert hmst
  constructor
  · -- Direction 1: `OuterJoinConnected → OuterDirThresholdSCC`.
    let rep : OuterJoinVertex D cert hmst → AugState D cert hmst
      | .inl z => z
      | .inr p => .ord (P.outNativeState p.1)
    have hstep_scc : ∀ a c : OuterJoinVertex D cert hmst, OuterJoinEdge D cert hmst leW a c →
        OuterDirThresholdSCC D cert hmst leW (rep a) (rep c) := by
      intro a c hac
      cases a with
      | inl x =>
        cases c with
        | inl y =>
          cases x with
          | ord ox =>
            cases y with
            | ord oy =>
              obtain ⟨w, hbm, hlw⟩ := hac
              obtain ⟨e, harc, hwe⟩ := hasArc_of_isBlockMSTEdge P hbm
              have h1 : OuterDirThresholdReach D cert hmst leW (.ord ox) (.ord oy) :=
                ⟨.cons (.ord (.intrastate e)) ⟨ox, oy, rfl, rfl, harc⟩ (.nil _), by
                  simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen]
                  rw [max_eq_left (G'.w_nonneg e), hwe]; exact hlw⟩
              have h2 : OuterDirThresholdReach D cert hmst leW (.ord oy) (.ord ox) :=
                ⟨.cons (.ord (.intrastate e)) ⟨oy, ox, rfl, rfl, P.hasArc_intrastate_symm harc⟩ (.nil _), by
                  simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen]
                  rw [max_eq_left (G'.w_nonneg e), hwe]; exact hlw⟩
              exact ⟨h1, h2⟩
            | treeIn _ => cases hac
            | treeOut _ => cases hac
          | treeIn _ => cases hac
          | treeOut _ => cases hac
        | inr p =>
          simp only [OuterJoinEdge] at hac
          obtain ⟨hown, th, hth, hlw⟩ := hac
          have hs := outer_theta_leW_dirThresholdSCC D cert hmst hle0 hdown hth hlw
          simpa [rep, hown] using hs
      | inr p =>
        cases c with
        | inl z =>
          simp only [OuterJoinEdge] at hac
          obtain ⟨hown, th, hth, hlw⟩ := hac
          have hs := outer_theta_leW_dirThresholdSCC D cert hmst hle0 hdown hth hlw
          exact outerDirThresholdSCC_symm D cert hmst (by simpa [rep, hown] using hs)
        | inr q =>
          exact outer_corridorStep_dirThresholdSCC D cert hmst hle0 hdown hac
    intro hconn
    have hgen : ∀ a c : OuterJoinVertex D cert hmst,
        Relation.ReflTransGen (OuterJoinEdge D cert hmst leW) a c →
        OuterDirThresholdSCC D cert hmst leW (rep a) (rep c) := by
      intro a c h
      induction h with
      | refl => exact outerDirThresholdSCC_refl D cert hmst hle0 _
      | tail _ hstep ih => exact outerDirThresholdSCC_trans D cert hmst ih (hstep_scc _ _ hstep)
    exact hgen (.inl z₁) (.inl z₂) hconn
  · -- Direction 2: `OuterDirThresholdSCC → OuterJoinConnected`.
    rintro ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    let c := p₁.append p₂
    have hc_le : leW c.maxArcLen := by
      rw [AugStateWalk.maxArcLen_append]
      rcases le_total p₁.maxArcLen p₂.maxArcLen with h | h
      · rw [max_eq_right h]; exact hp₂
      · rw [max_eq_left h]; exact hp₁
    by_cases hmf : c.isMacroFree
    · -- Case A: `c` is macro-free, so `augPot z₁ = augPot z₂` and every arc on `p₁` is ordinary intrastate!
      have ⟨hmf₁, hmf₂⟩ := (AugStateWalk.isMacroFree_append p₁ p₂).mp hmf
      have hpot_eq : augPot D cert hmst z₁ = augPot D cert hmst z₂ := by
        rcases augMacroFree_walk_pot_le D cert hmst p₁ hmf₁ with h1 | h1
        · exact h1
        · rcases augMacroFree_walk_pot_le D cert hmst p₂ hmf₂ with h2 | h2
          · exfalso; rw [h2] at h1; exact RadialParams.lexLt_irrefl _ h1
          · exfalso; exact RadialParams.lexLt_irrefl _ (RadialParams.lexLt_trans h1 h2)
      -- Every macro-free walk `w : a → b` with `augPot a = augPot b` either is `.nil` or stays in one ordinary block!
      have hintra_conn : ∀ {a c' : AugState D cert hmst} (w : AugStateWalk D cert hmst a c'),
          w.isMacroFree → augPot D cert hmst a = augPot D cert hmst c' → leW w.maxArcLen →
          OuterJoinConnected D cert hmst leW a c' := by
        -- First show: if `a = .ord ox`, `c' = .ord oy`, `w` macro-free, `augPot a = augPot c'`, then
        -- `ox` and `oy` lie in the same ordinary block `B` and have a `blockMultigraph` walk of maxEdge `≤ w.maxArcLen`!
        have hintra_walk : ∀ {a c' : AugState D cert hmst} (w : AugStateWalk D cert hmst a c'),
            w.isMacroFree → augPot D cert hmst a = augPot D cert hmst c' →
            (a = c') ∨
            (∃ (ox oy : RadialParams.StateVertex P) (B : Fin P.numBlocks)
               (ha : P.blockOf ox = B) (hc' : P.blockOf oy = B),
              a = .ord ox ∧ c' = .ord oy ∧
              ∃ pw : (blockMultigraph P B).Walk
                  ((blockStateEquiv P B).symm ⟨ox, ha⟩)
                  ((blockStateEquiv P B).symm ⟨oy, hc'⟩),
                pw.maxEdge ≤ w.maxArcLen) := by
          intro a c' w
          induction w with
          | nil a => intro _ _; exact Or.inl rfl
          | cons k harc rest ih =>
            intro ⟨hnm, hrmf⟩ hpoteq
            have hk_intra : k.isIntrastate = true := by
              by_contra hni
              have hlt1 := augMacroFree_nonIntrastate_pot_lt D cert hmst harc hnm (Bool.eq_false_iff.mpr hni)
              rcases augMacroFree_walk_pot_le D cert hmst rest hrmf with heq2 | hlt2
              · rw [heq2, ← hpoteq] at hlt1; exact RadialParams.lexLt_irrefl _ hlt1
              · rw [← hpoteq] at hlt2; exact RadialParams.lexLt_irrefl _ (RadialParams.lexLt_trans hlt1 hlt2)
            cases k with
            | ord k' =>
              cases k' with
              | intrastate e =>
                obtain ⟨ox, oy, rfl, rfl, he⟩ := harc
                have hpot_xy := augIntrastate_preserves_pot D cert hmst ⟨ox, oy, rfl, rfl, he⟩
                let B := P.blockOf ox
                have hoy_B : P.blockOf oy = B :=
                  (P.blockOf_eq_iff oy ox).mpr (Relation.ReflTransGen.single ⟨e, P.hasArc_intrastate_symm he⟩)
                let ix := (blockStateEquiv P B).symm ⟨ox, rfl⟩
                let iy := (blockStateEquiv P B).symm ⟨oy, hoy_B⟩
                have hmem : (ix, iy, e) ∈ blockEdgeList P B := by
                  apply (mem_blockEdgeList P B ix iy e).mpr
                  simpa [ix, iy] using he
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
                have hst_b : (blockMultigraph P B).EdgeStep ix iy ⟨idx, hidx⟩ := by
                  left; change (blockEdgeList P B)[idx].1 = ix ∧ (blockEdgeList P B)[idx].2.1 = iy
                  rw [hget]; exact ⟨rfl, rfl⟩
                have hw_idx : (blockMultigraph P B).w ⟨idx, hidx⟩ = G'.w e := by
                  change G'.w (blockEdgeList P B)[idx].2.2 = G'.w e; rw [hget]
                rcases ih hrmf (hpot_xy.symm.trans hpoteq) with rfl | ⟨oy', oz, B', hyB', hzB', hEq, rfl, pw_rest, hpw_max⟩
                · right
                  refine ⟨ox, oy, B, rfl, hoy_B, rfl, rfl,
                    @Multigraph.Walk.cons (blockMultigraph P B) ix iy iy ⟨idx, hidx⟩ hst_b
                      (@Multigraph.Walk.nil (blockMultigraph P B) iy), ?_⟩
                  simp only [Multigraph.Walk.maxEdge, AugStateWalk.maxArcLen, augArcLen,
                    RadialParams.arcLen, hw_idx]
                  exact max_le_max_left _ rest.maxArcLen_nonneg
                · have hoy_eq : oy = oy' := AugState.ord.inj hEq
                  subst hoy_eq
                  have hB_eq : B' = B := hyB'.symm.trans hoy_B
                  subst hB_eq
                  right
                  refine ⟨ox, oz, B, rfl, hzB', rfl, rfl,
                    @Multigraph.Walk.cons (blockMultigraph P B) ix iy _ ⟨idx, hidx⟩ hst_b pw_rest, ?_⟩
                  simp only [Multigraph.Walk.maxEdge, AugStateWalk.maxArcLen, augArcLen,
                    RadialParams.arcLen, hw_idx]
                  exact max_le_max_left _ hpw_max
              | _ => simp [AugArcKind.isIntrastate, ArcKind.isIntrastate] at hk_intra
            | _ => simp [AugArcKind.isIntrastate] at hk_intra
        intro a c' w hwm hpeq hle_w
        rcases hintra_walk w hwm hpeq with rfl | ⟨ox, oy, B, ha, hc', rfl, rfl, pw, hpw_max⟩
        · exact Relation.ReflTransGen.refl
        · let S := blockMST P B
          have hbt_le : b_T S ((blockStateEquiv P B).symm ⟨ox, ha⟩)
              ((blockStateEquiv P B).symm ⟨oy, hc'⟩) ≤ pw.maxEdge :=
            mst_bottleneck_le (blockMST_isMST P B) pw
          have htp_leW : leW (treePath S ((blockStateEquiv P B).symm ⟨ox, ha⟩)
              ((blockStateEquiv P B).symm ⟨oy, hc'⟩)).maxEdge :=
            hdown (hbt_le.trans hpw_max) hle_w
          have hres := outer_blockMST_walk_joinConnected D cert hmst hdown B
            (treePath S ((blockStateEquiv P B).symm ⟨ox, ha⟩)
              ((blockStateEquiv P B).symm ⟨oy, hc'⟩))
            (treePath_usesOnly S _ _) htp_leW
          have hox_eq : (blockStateEquiv P B ((blockStateEquiv P B).symm ⟨ox, ha⟩)).1 = ox := by
            rw [Equiv.apply_symm_apply]
          have hoy_eq : (blockStateEquiv P B ((blockStateEquiv P B).symm ⟨oy, hc'⟩)).1 = oy := by
            rw [Equiv.apply_symm_apply]
          rw [hox_eq, hoy_eq] at hres
          exact hres
      exact hintra_conn p₁ hmf₁ hpot_eq hp₁
    · -- Case B: `c` uses at least one macro arc!
      have htheta_of_closed : ∀ (z : AugState D cert hmst) (w : AugStateWalk D cert hmst z z),
          ¬ w.isMacroFree → leW w.maxArcLen →
          ∃ th : ℝ, augTheta D cert hmst z = (th : WithTop ℝ) ∧ leW th := by
        intro z w hnotmf hle_w
        have hfirst_mac : ∀ {a c' : AugState D cert hmst} (q : AugStateWalk D cert hmst a c'),
            ¬ q.isMacroFree →
            ∃ (y : RadialParams.StateVertex P) (e : Fin G'.m)
              (pre : AugStateWalk D cert hmst a (.ord y)),
              pre.isMacroFree ∧ IsMacroEndpoint P e (P.statePhys y) ∧
              max (G'.w e) pre.maxArcLen ≤ q.maxArcLen := by
          intro a c' q
          induction q with
          | nil _ => intro h; exact absurd trivial h
          | cons k harc rest ih =>
            intro hnm
            cases k with
            | ord k' =>
              cases k' with
              | macroReset e =>
                obtain ⟨ox, oy, rfl, rfl, hme_arc⟩ := harc
                have hme : IsMacroEndpoint P e (P.statePhys ox) := by
                  refine ⟨hme_arc.1, ?_⟩
                  rcases hme_arc.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
                refine ⟨ox, e, .nil (.ord ox), trivial, hme, ?_⟩
                simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen,
                  max_eq_left (G'.w_nonneg e)]
                exact le_max_left _ _
              | intrastate _ | nearTransfer _ | farTransfer _ | pivotRadial _ | phaseSwitch =>
                have hnot_rest : ¬ rest.isMacroFree := fun hr => hnm ⟨rfl, hr⟩
                obtain ⟨y, e, pre, hpre_mf, hme, hmax_le⟩ := ih hnot_rest
                refine ⟨y, e, .cons _ harc pre, ⟨rfl, hpre_mf⟩, hme, ?_⟩
                simp only [AugStateWalk.maxArcLen]
                have h1 : G'.w e ≤ rest.maxArcLen := le_trans (le_max_left _ _) hmax_le
                have h2 : pre.maxArcLen ≤ rest.maxArcLen := le_trans (le_max_right _ _) hmax_le
                exact max_le (le_trans h1 (le_max_right _ _)) (max_le_max_left _ h2)
            | enterTreeIn | treeInStep _ | treeOutStep _ | exitTreeOut =>
              have hnot_rest : ¬ rest.isMacroFree := fun hr => hnm ⟨rfl, hr⟩
              obtain ⟨y, e, pre, hpre_mf, hme, hmax_le⟩ := ih hnot_rest
              refine ⟨y, e, .cons _ harc pre, ⟨rfl, hpre_mf⟩, hme, ?_⟩
              simp only [AugStateWalk.maxArcLen]
              have h1 : G'.w e ≤ rest.maxArcLen := le_trans (le_max_left _ _) hmax_le
              have h2 : pre.maxArcLen ≤ rest.maxArcLen := le_trans (le_max_right _ _) hmax_le
              exact max_le (le_trans h1 (le_max_right _ _)) (max_le_max_left _ h2)
        have hlast_mac : ∀ {a c' : AugState D cert hmst} (q : AugStateWalk D cert hmst a c'),
            ¬ q.isMacroFree →
            ∃ (h : Fin G.n) (e : Fin G'.m)
              (suf : AugStateWalk D cert hmst (.ord (P.inNativeState h)) c'),
              suf.isMacroFree ∧ IsMacroEndpoint P e h ∧
              max (G'.w e) suf.maxArcLen ≤ q.maxArcLen := by
          have hrec_mf : ∀ {u v w₀ : AugState D cert hmst} (heq : u = v)
              (q : AugStateWalk D cert hmst u w₀),
              q.isMacroFree → (heq ▸ q : AugStateWalk D cert hmst v w₀).isMacroFree := by
            rintro u _ w₀ rfl q h; exact h
          have hrec_max : ∀ {u v w₀ : AugState D cert hmst} (heq : u = v)
              (q : AugStateWalk D cert hmst u w₀),
              (heq ▸ q : AugStateWalk D cert hmst v w₀).maxArcLen = q.maxArcLen := by
            rintro u _ w₀ rfl q; rfl
          intro a c' q
          induction q with
          | nil _ => intro h; exact absurd trivial h
          | cons k harc rest ih =>
            intro hnm
            by_cases hrmf : rest.isMacroFree
            · cases k with
              | ord k' =>
                cases k' with
                | macroReset e =>
                  obtain ⟨ox, oy, rfl, rfl, hme_arc⟩ := harc
                  have hoy_eq : (AugState.ord oy : AugState D cert hmst) =
                      .ord (P.inNativeState (P.statePhys oy)) :=
                    congrArg AugState.ord (Subtype.ext (Prod.ext rfl hme_arc.2.2))
                  have hme : IsMacroEndpoint P e (P.statePhys oy) := by
                    refine ⟨hme_arc.1, ?_⟩
                    rcases hme_arc.2.1 with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
                  refine ⟨P.statePhys oy, e, hoy_eq ▸ rest, hrec_mf hoy_eq rest hrmf, hme, ?_⟩
                  simp only [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen,
                    hrec_max hoy_eq rest]
                  exact le_refl _
                | intrastate _ | nearTransfer _ | farTransfer _ | pivotRadial _ | phaseSwitch =>
                  exact absurd ⟨rfl, hrmf⟩ hnm
              | enterTreeIn | treeInStep _ | treeOutStep _ | exitTreeOut =>
                exact absurd ⟨rfl, hrmf⟩ hnm
            · obtain ⟨h, e, suf, hsuf_mf, hme, hmax_le⟩ := ih hrmf
              exact ⟨h, e, suf, hsuf_mf, hme, hmax_le.trans (le_max_right _ _)⟩
        obtain ⟨y, e_out, pre, hpre_mf, hm_out, hmax_out⟩ := hfirst_mac w hnotmf
        obtain ⟨h, e_in, suf, hsuf_mf, hm_in, hmax_in⟩ := hlast_mac w hnotmf
        have hI_le : augI_star D cert hmst z ≤ (w.maxArcLen : WithTop ℝ) :=
          (augI_star_le_of_walk D cert hmst hm_in suf hsuf_mf).trans (WithTop.coe_le_coe.mpr hmax_in)
        have hO_le : augO_star D cert hmst z ≤ (w.maxArcLen : WithTop ℝ) :=
          (augO_star_le_of_walk D cert hmst hm_out pre hpre_mf).trans (WithTop.coe_le_coe.mpr hmax_out)
        have hth_le : augTheta D cert hmst z ≤ (w.maxArcLen : WithTop ℝ) := max_le hI_le hO_le
        obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp
          (ne_of_lt (lt_of_le_of_lt hth_le (WithTop.coe_lt_top _)))
        exact ⟨th, hth.symm, hdown (WithTop.coe_le_coe.mp (hth ▸ hth_le)) hle_w⟩
      have hc'_nmf : ¬ (p₂.append p₁).isMacroFree := fun h => by
        rw [AugStateWalk.isMacroFree_append] at h
        exact hmf ((AugStateWalk.isMacroFree_append p₁ p₂).mpr ⟨h.2, h.1⟩)
      have hc'_le : leW (p₂.append p₁).maxArcLen := by
        rw [AugStateWalk.maxArcLen_append]
        rcases le_total p₂.maxArcLen p₁.maxArcLen with h | h
        · rw [max_eq_right h]; exact hp₁
        · rw [max_eq_left h]; exact hp₂
      obtain ⟨th₁, hth₁, hle₁⟩ := htheta_of_closed z₁ c hmf hc_le
      obtain ⟨th₂, hth₂, hle₂⟩ := htheta_of_closed z₂ (p₂.append p₁) hc'_nmf hc'_le
      let p₁_own : { p : Fin G.n // p ∈ D.A } := ⟨D.owner (augPhys D cert hmst z₁), D.owner_mem_A _⟩
      let p₂_own : { p : Fin G.n // p ∈ D.A } := ⟨D.owner (augPhys D cert hmst z₂), D.owner_mem_A _⟩
      have hjoin₁ : OuterJoinEdge D cert hmst leW (.inl z₁) (.inr p₁_own) := by
        simp only [OuterJoinEdge]; exact ⟨rfl, th₁, hth₁, hle₁⟩
      have hjoin₂ : OuterJoinEdge D cert hmst leW (.inr p₂_own) (.inl z₂) := by
        simp only [OuterJoinEdge]; exact ⟨rfl, th₂, hth₂, hle₂⟩
      have hpiv_r : PivotTreeReachable D leW p₁_own.1 p₂_own.1 :=
        outer_dirWalk_owners_pivotTreeReachable D cert hmst hle0 hdown p₁ hp₁
      have hlift_piv : ∀ (a c' : Fin G.n), PivotTreeReachable D leW a c' →
          ∀ (ha : a ∈ D.A) (hc' : c' ∈ D.A),
            Relation.ReflTransGen (OuterJoinEdge D cert hmst leW) (.inr ⟨a, ha⟩) (.inr ⟨c', hc'⟩) := by
        intro a c' hab
        induction hab with
        | refl => intro _ _; exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rename_i r s _
          intro ha hs
          have hr : r ∈ D.A := by
            obtain ⟨e, _, _, hor⟩ := hstep
            rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> exact D.owner_mem_A _
          exact Relation.ReflTransGen.tail (ih ha hr) hstep
      exact Relation.ReflTransGen.head hjoin₁
        (Relation.ReflTransGen.tail (hlift_piv _ _ hpiv_r p₁_own.2 p₂_own.2) hjoin₂)

/-- **Lemma 8.3 (`lem:support`, non-strict threshold `≤ W`)**. -/
theorem outer_threshold_join_le_iff_scc {W : ℝ} (hW : 0 < W) (z₁ z₂ : AugState D cert hmst) :
    OuterJoinConnected D cert hmst (· ≤ W) z₁ z₂ ↔
      OuterDirThresholdSCC D cert hmst (· ≤ W) z₁ z₂ :=
  outer_threshold_join_iff_scc D cert hmst (leW := (· ≤ W)) (le_of_lt hW)
    (fun hac hc => hac.trans hc) z₁ z₂

/-- **Lemma 8.3 (`lem:support`, strict threshold `< W`)**. -/
theorem outer_threshold_join_lt_iff_scc {W : ℝ} (hW : 0 < W) (z₁ z₂ : AugState D cert hmst) :
    OuterJoinConnected D cert hmst (· < W) z₁ z₂ ↔
      OuterDirThresholdSCC D cert hmst (· < W) z₁ z₂ :=
  outer_threshold_join_iff_scc D cert hmst (leW := (· < W)) hW
    (fun hac hc => lt_of_le_of_lt hac hc) z₁ z₂


/-- Exact equivalence between `StateDirSCC` on `outerStateGraph`, `OuterDirThresholdSCC`, and
`OuterJoinConnected` (Lemma 8.3 transferred to `outerStateGraph`). -/
theorem outerStateGraph_scc_iff_join {leW : ℝ → Prop}
    (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (u v : Fin (outerStateGraph D cert hmst).N) :
    StateDirSCC (outerStateGraph D cert hmst)
      (fun i => leW ((outerStateGraph D cert hmst).len i)) u v ↔
    OuterJoinConnected D cert hmst leW
      ((outerStateEquiv D cert hmst).symm u) ((outerStateEquiv D cert hmst).symm v) := by
  rw [outer_threshold_join_iff_scc D cert hmst hle0 hdown]
  constructor
  · rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    obtain ⟨w1, _, hw1⟩ := stateGraphWalkToAug D cert hmst q1
    obtain ⟨w2, _, hw2⟩ := stateGraphWalkToAug D cert hmst q2
    exact ⟨⟨w1, hw1 leW hle0 hq1⟩, ⟨w2, hw2 leW hle0 hq2⟩⟩
  · rintro ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    obtain ⟨q1, _, hq1⟩ := augWalkToStateGraph D cert hmst w1
    obtain ⟨q2, _, hq2⟩ := augWalkToStateGraph D cert hmst w2
    have hcast : ∀ {a₁ b₁ a₂ b₂ : Fin (outerStateGraph D cert hmst).N}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (q : (outerStateGraph D cert hmst).Walk a₁ b₁)
        {Q : Fin (outerStateGraph D cert hmst).M → Prop},
        StateWalkAllArcs Q q → StateWalkAllArcs Q (ha ▸ hb ▸ q) := by
      rintro _ _ _ _ rfl rfl _ _ h; exact h
    have h1 := Equiv.apply_symm_apply (outerStateEquiv D cert hmst) u
    have h2 := Equiv.apply_symm_apply (outerStateEquiv D cert hmst) v
    exact ⟨⟨h1 ▸ h2 ▸ q1, hcast h1 h2 q1 (hq1 leW (fun a ha => hdown ha hw1))⟩,
           ⟨h2 ▸ h1 ▸ q2, hcast h2 h1 q2 (hq2 leW (fun a ha => hdown ha hw2))⟩⟩


end OuterSupport

end SSSP.Outer
