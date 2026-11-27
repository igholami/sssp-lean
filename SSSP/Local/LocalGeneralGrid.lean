import SSSP.Local.LocalGeneralGraph

/-! # General branch of Algorithm 3: grid context and join-path classification. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams

section GeneralBranch

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

/-! ### 3.3 Global Doubling Grids and Binary Search Classification -/

/-! ### 3.4 Modular General-Branch Hierarchy Construction -/

/-- Bundled global grid, alignment classification, and cutoffs for the general branch. -/
structure GeneralGridCtx (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) where
  globGrid : DoublingGrid
  blkHasAtt : Fin (localRadialParams G T D).numBlocks → Prop
  blkAligned : Fin (localRadialParams G T D).numBlocks → Prop
  blkCutoff : Fin (localRadialParams G T D).numBlocks → ℝ
  localSteps : ℕ
  sepUpper : Fin (localRadialParams G T D).numBlocks → ℕ → ℝ
  blkHasAtt_iff : ∀ B, blkHasAtt B ↔
    ∃ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B ∧
      theta (localRadialParams G T D) z < ⊤
  blkAligned_ns : ∀ B, blkAligned B → 2 ≤ blockSize (localRadialParams G T D) B
  blkCutoff_le_scale : ∀ B, blkCutoff B ≤ blockScale G T D B
  blkCutoff_pos : ∀ B, 2 ≤ blockSize (localRadialParams G T D) B → 0 < blkCutoff B
  blkCutoff_notAligned : ∀ B, ¬ blkAligned B → blkCutoff B = blockScale G T D B
  blkCutoff_aligned : ∀ B, blkAligned B → ∃ kB : Fin globGrid.len,
    blkCutoff B = globGrid.base kB ∧ blockScale G T D B < 2 * globGrid.base kB
  glob_covers_corridor : ∀ e ∈ D.cutEdges,
    ∃ k : Fin globGrid.len, globGrid.base k ≤ (reducedGraph G T).w e ∧
      (reducedGraph G T).w e < 2 * globGrid.base k
  glob_covers_theta : ∀ (z : StateVertex (localRadialParams G T D)) {th : ℝ},
    theta (localRadialParams G T D) z = (th : WithTop ℝ) →
    ∃ k : Fin globGrid.len, globGrid.base k ≤ th ∧ th < 2 * globGrid.base k
  glob_covers_aligned_edge : ∀ (B : Fin (localRadialParams G T D).numBlocks),
    blkAligned B → ∀ (e : Fin (blockMultigraph (localRadialParams G T D) B).m),
    blkCutoff B ≤ (blockMultigraph (localRadialParams G T D) B).w e →
    ∃ k : Fin globGrid.len, globGrid.base k ≤ (blockMultigraph (localRadialParams G T D) B).w e ∧
      (blockMultigraph (localRadialParams G T D) B).w e < 2 * globGrid.base k
  localSteps_cov : ∀ (B : Fin (localRadialParams G T D).numBlocks),
    2 ≤ blockSize (localRadialParams G T D) B →
    ∀ e : Fin (blockMultigraph (localRadialParams G T D) B).m,
      (blockMultigraph (localRadialParams G T D) B).w e <
        (2 : ℝ) ^ localSteps * blockScale G T D B
  sepUpper_le_double : ∀ B r, sepUpper B r ≤ (2 : ℝ) ^ (r + 1) * blockScale G T D B
  sepUpper_mono : ∀ B {r1 r2 : ℕ}, r1 ≤ r2 → sepUpper B r1 ≤ sepUpper B r2
  unaligned_spec : ∀ B, 2 ≤ blockSize (localRadialParams G T D) B → ¬ blkAligned B → blkHasAtt B →
    ∃ (thU σU : ℝ) (kStar : Fin globGrid.len),
      0 < σU ∧ σU ≤ thU ∧
      blockScale G T D B < σU / 2 ∧
      (∀ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B →
        theta (localRadialParams G T D) z = (thU : WithTop ℝ)) ∧
      (∀ e ∈ (blockMST (localRadialParams G T D) B).edges,
        (blockMultigraph (localRadialParams G T D) B).w e < σU / 2) ∧
      (∀ r : ℕ, sepUpper B r = min ((2 : ℝ) ^ (r + 1) * blockScale G T D B) (σU / 2)) ∧
      globGrid.base kStar ≤ thU ∧ thU < 2 * globGrid.base kStar ∧ σU / 2 < globGrid.base kStar
  noAtt_sepUpper : ∀ B, ¬ blkHasAtt B → ∀ r : ℕ,
    sepUpper B r = (2 : ℝ) ^ (r + 1) * blockScale G T D B

noncomputable def mkGeneralGridCtx (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    GeneralGridCtx G T hmst hN D := by
  classical
  let G' := reducedGraph G T
  let P := localRadialParams G T D
  have hcorridor_ex : ∀ z : StateVertex P, theta P z < ⊤ →
      ∃ σ : ℝ, (∃ e ∈ D.cutEdges, G'.w e = σ) ∧ 0 < σ ∧
        ∀ th : ℝ, theta P z = (th : WithTop ℝ) →
          σ ≤ th ∧ th ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * (G.n : ℝ) ^ 3 * σ := by
    intro z hz
    obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hz)
    have hB0_lt := (local_supportbase G T hmst hN D z).1.mpr hz
    obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
    obtain ⟨_, _, _, eMac, heMac, hsig_le, hth_le⟩ :=
      (local_supportbase G T hmst hN D z).2 b0 th hb0.symm hth.symm
    have hown_ne : D.owner (G'.u eMac) ≠ D.owner (G'.v eMac) := ((localIsMacro_iff G T D eMac).mp heMac).1
    obtain ⟨ec, hec_cut, _, hec_w⟩ := D.pivot_bottleneck_cutEdge
      (D.owner (G'.u eMac)) (D.owner_mem_A _) (D.owner (G'.v eMac)) (D.owner_mem_A _) hown_ne
    refine ⟨G'.w ec, ⟨ec, hec_cut, rfl⟩, G'.w_pos ec, fun th' hth' => ?_⟩
    have hteq : th' = th := WithTop.coe_injective (hth'.symm.trans hth.symm)
    subst hteq
    have hsig_eq : D.sigma (D.owner (G'.u eMac)) (D.owner (G'.v eMac)) = G'.w ec := hec_w.symm
    rw [hsig_eq] at hsig_le hth_le
    exact ⟨hsig_le, hth_le⟩
  let blkHasAtt : Fin P.numBlocks → Prop := fun B =>
    ∃ z : StateVertex P, P.blockOf z = B ∧ theta P z < ⊤
  let blkMinZ : Fin P.numBlocks → StateVertex P := fun B =>
    ((blockStates P B).exists_min_image (theta P) (blockStates_nonempty P B)).choose
  have hblkMinZ_spec : ∀ B, P.blockOf (blkMinZ B) = B ∧
      ∀ z : StateVertex P, P.blockOf z = B → theta P (blkMinZ B) ≤ theta P z := by
    intro B
    have hsp := ((blockStates P B).exists_min_image (theta P) (blockStates_nonempty P B)).choose_spec
    exact ⟨(Finset.mem_filter.mp hsp.1).2, fun z hz => hsp.2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)⟩
  have hblkMinZ_lt : ∀ B, blkHasAtt B → theta P (blkMinZ B) < ⊤ := by
    intro B ⟨z0, hz0B, hz0lt⟩; exact lt_of_le_of_lt ((hblkMinZ_spec B).2 z0 hz0B) hz0lt
  -- Independent of proof of `blkHasAtt B`:
  let blkSigma : Fin P.numBlocks → ℝ := fun B =>
    if h : blkHasAtt B then (hcorridor_ex (blkMinZ B) (hblkMinZ_lt B h)).choose else 0
  have hblkSigma_spec : ∀ B (h : blkHasAtt B),
      (∃ e ∈ D.cutEdges, G'.w e = blkSigma B) ∧ 0 < blkSigma B ∧
      ∀ th : ℝ, theta P (blkMinZ B) = (th : WithTop ℝ) →
        blkSigma B ≤ th ∧ th ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * (G.n : ℝ) ^ 3 * blkSigma B := by
    intro B h; dsimp only [blkSigma]; rw [dif_pos h]
    exact (hcorridor_ex (blkMinZ B) (hblkMinZ_lt B h)).choose_spec
  let blkAligned : Fin P.numBlocks → Prop := fun B =>
    2 ≤ blockSize P B ∧ blkHasAtt B ∧ blkSigma B / (G.n : ℝ) ^ 10 ≤ blockScale G T D B
  let sigList : List ℝ := (D.cutEdges.image G'.w).toList
  let alignedScalesFor : ℝ → List ℝ := fun σ =>
    (List.finRange P.numBlocks).filterMap fun B =>
      if blkAligned B ∧ blkSigma B = σ then some (blockScale G T D B) else none
  let loFor : ℝ → ℝ := fun σ => (alignedScalesFor σ).foldr min σ
  have hloFor_le : ∀ σ, loFor σ ≤ σ := by
    intro σ; dsimp only [loFor]
    induction (alignedScalesFor σ) with
    | nil => exact le_refl _
    | cons a rest ih => exact le_trans (min_le_right _ _) ih
  have hloFor_le_mem : ∀ σ s, s ∈ alignedScalesFor σ → loFor σ ≤ s := by
    intro σ s hs; dsimp only [loFor]
    generalize alignedScalesFor σ = l at hs ⊢
    induction l with
    | nil => cases hs
    | cons a rest ih =>
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hs')
  have hloFor_pos : ∀ σ, 0 < σ → 0 < loFor σ := by
    intro σ hσ
    have hge : σ / (G.n : ℝ) ^ 10 ≤ loFor σ := by
      dsimp only [loFor]
      have haux : ∀ l : List ℝ, (∀ s ∈ l, σ / (G.n : ℝ) ^ 10 ≤ s) →
          σ / (G.n : ℝ) ^ 10 ≤ l.foldr min σ := by
        intro l hl
        induction l with
        | nil =>
          simp only [List.foldr_nil]
          have hN1 : (1 : ℝ) ≤ (G.n : ℝ) ^ 10 := one_le_pow₀ (by exact_mod_cast G.n_pos)
          rw [div_le_iff₀ (by positivity)]; nlinarith
        | cons a rest ih =>
          exact le_min (hl a List.mem_cons_self) (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))
      apply haux; intro s hs
      obtain ⟨B, _, hfm⟩ := List.mem_filterMap.mp hs
      split_ifs at hfm with h1
      · cases hfm; rw [← h1.2]; exact h1.1.2.2
    have hdiv_pos : 0 < σ / (G.n : ℝ) ^ 10 := div_pos hσ (pow_pos (by exact_mod_cast G.n_pos) 10)
    linarith
  let globIntervals : List (ℝ × ℝ) := sigList.map fun σ => (loFor σ, (G.n : ℝ) ^ 16 * σ)
  have hglobInt_pos : ∀ p ∈ globIntervals, 0 < p.1 ∧ p.1 ≤ p.2 := by
    intro p hp
    obtain ⟨σ, hσm, rfl⟩ := List.mem_map.mp hp
    rw [Finset.mem_toList] at hσm
    obtain ⟨ec, _, rfl⟩ := Finset.mem_image.mp hσm
    have hpos := G'.w_pos ec
    have hN1 : (1 : ℝ) ≤ (G.n : ℝ) ^ 16 := one_le_pow₀ (by exact_mod_cast G.n_pos)
    exact ⟨hloFor_pos _ hpos, (hloFor_le _).trans (by nlinarith)⟩
  let globPair := buildMergedDoublingGrid globIntervals hglobInt_pos
  let globGrid := globPair.1
  have hglobCov := globPair.2
  have hglob_cor : ∀ e ∈ D.cutEdges,
      ∃ k : Fin globGrid.len, globGrid.base k ≤ G'.w e ∧ G'.w e < 2 * globGrid.base k := by
    intro e he
    have hmem : (loFor (G'.w e), (G.n : ℝ) ^ 16 * G'.w e) ∈ globIntervals :=
      List.mem_map.mpr ⟨G'.w e, Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨e, he, rfl⟩), rfl⟩
    have hN1 : (1 : ℝ) ≤ (G.n : ℝ) ^ 16 := one_le_pow₀ (by exact_mod_cast G.n_pos)
    exact hglobCov _ hmem (G'.w e) (hloFor_le _) (by nlinarith [G'.w_pos e])
  have hglob_th : ∀ (z : StateVertex P) {th : ℝ}, theta P z = (th : WithTop ℝ) →
      ∃ k : Fin globGrid.len, globGrid.base k ≤ th ∧ th < 2 * globGrid.base k := by
    intro z th hth
    have hlt : theta P z < ⊤ := by rw [hth]; exact WithTop.coe_lt_top _
    obtain ⟨σ, ⟨ec, hec, rfl⟩, hσpos, hbounds⟩ := hcorridor_ex z hlt
    obtain ⟨hσ_le, hth_le⟩ := hbounds th hth
    have ⟨hpoly, _⟩ := local_poly_factor_le G T hN D
    have hth_le16 : th ≤ (G.n : ℝ) ^ 16 * G'.w ec := by
      have h8 : th ≤ (G.n : ℝ) ^ 8 * G'.w ec := by
        calc th ≤ (3 * (D.h : ℝ) * (P.K : ℝ) ^ 2) * ((G.n : ℝ) ^ 3 * G'.w ec) := by linarith
          _ ≤ (G.n : ℝ) ^ 5 * ((G.n : ℝ) ^ 3 * G'.w ec) := mul_le_mul_of_nonneg_right hpoly (by positivity)
          _ = (G.n : ℝ) ^ 8 * G'.w ec := by ring
      have h816 : (G.n : ℝ) ^ 8 ≤ (G.n : ℝ) ^ 16 := pow_le_pow_right₀ (by exact_mod_cast G.n_pos) (by norm_num)
      exact h8.trans (mul_le_mul_of_nonneg_right h816 (le_of_lt hσpos))
    have hmem : (loFor (G'.w ec), (G.n : ℝ) ^ 16 * G'.w ec) ∈ globIntervals :=
      List.mem_map.mpr ⟨G'.w ec, Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨ec, hec, rfl⟩), rfl⟩
    exact hglobCov _ hmem th ((hloFor_le _).trans hσ_le) hth_le16
  have hglob_al_scale : ∀ B, blkAligned B →
      ∃ k : Fin globGrid.len, globGrid.base k ≤ blockScale G T D B ∧ blockScale G T D B < 2 * globGrid.base k := by
    intro B hAl
    have hσ_sp := hblkSigma_spec B hAl.2.1
    obtain ⟨ec, hec, hec_w⟩ := hσ_sp.1
    obtain ⟨thU, hthU⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B hAl.2.1))
    have hbounds := hσ_sp.2.2 thU hthU.symm
    have hAlB := aligned_block_bounds G T hmst hN D hAl.1 (hblkMinZ_spec B).1 hthU.symm hσ_sp.2.1 hbounds.2
    have h816 : (G.n : ℝ) ^ 8 ≤ (G.n : ℝ) ^ 16 := pow_le_pow_right₀ (by exact_mod_cast G.n_pos) (by norm_num)
    have hN16 : blockScale G T D B ≤ (G.n : ℝ) ^ 16 * blkSigma B :=
      (hAlB.1.trans hAlB.2.1).trans (mul_le_mul_of_nonneg_right h816 (le_of_lt hσ_sp.2.1))
    have hs_in : blockScale G T D B ∈ alignedScalesFor (blkSigma B) :=
      List.mem_filterMap.mpr ⟨B, List.mem_finRange B, by simp [hAl]⟩
    have hmem : (loFor (blkSigma B), (G.n : ℝ) ^ 16 * blkSigma B) ∈ globIntervals :=
      List.mem_map.mpr ⟨blkSigma B, Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨ec, hec, hec_w⟩), rfl⟩
    exact hglobCov _ hmem (blockScale G T D B) (hloFor_le_mem _ _ hs_in) hN16
  let blkCutoff : Fin P.numBlocks → ℝ := fun B =>
    if hAl : blkAligned B then globGrid.base (hglob_al_scale B hAl).choose else blockScale G T D B
  let localSteps : ℕ := Nat.clog 2 (3 * D.h * P.K ^ 2 + 1) + 1
  let sepUpper : Fin P.numBlocks → ℕ → ℝ := fun B r =>
    if blkHasAtt B then min ((2 : ℝ) ^ (r + 1) * blockScale G T D B) (blkSigma B / 2)
    else (2 : ℝ) ^ (r + 1) * blockScale G T D B
  refine
    { globGrid := globGrid
      blkHasAtt := blkHasAtt
      blkAligned := blkAligned
      blkCutoff := blkCutoff
      localSteps := localSteps
      sepUpper := sepUpper
      blkHasAtt_iff := fun _ => Iff.rfl
      blkAligned_ns := fun _ h => h.1
      blkCutoff_le_scale := fun B => by
        dsimp only [blkCutoff]; split_ifs with hAl
        · exact (hglob_al_scale B hAl).choose_spec.1
        · exact le_refl _
      blkCutoff_pos := fun B hns => by
        dsimp only [blkCutoff]; split_ifs with hAl
        · exact globGrid.base_pos _
        · have hz0 := (blockStates_nonempty P B).choose_spec
          exact (stateBlockScale_bounds G T D (nonsingleton_block_pos G T D hns (Finset.mem_filter.mp hz0).2)).1
      blkCutoff_notAligned := fun B hna => by dsimp only [blkCutoff]; rw [dif_neg hna]
      blkCutoff_aligned := fun B hAl => ⟨(hglob_al_scale B hAl).choose,
        by dsimp only [blkCutoff]; rw [dif_pos hAl], (hglob_al_scale B hAl).choose_spec.2⟩
      glob_covers_corridor := hglob_cor
      glob_covers_theta := hglob_th
      glob_covers_aligned_edge := fun B hAl e hge => by
        have hσ_sp := hblkSigma_spec B hAl.2.1
        obtain ⟨ec, hec, hec_w⟩ := hσ_sp.1
        obtain ⟨thU, hthU⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B hAl.2.1))
        have hbounds := hσ_sp.2.2 thU hthU.symm
        have hAlB := aligned_block_bounds G T hmst hN D hAl.1 (hblkMinZ_spec B).1 hthU.symm hσ_sp.2.1 hbounds.2
        have hw_le : (blockMultigraph P B).w e ≤ (G.n : ℝ) ^ 16 * blkSigma B := by
          let t := (blockEdgeList P B)[e]
          have ht_mem : t ∈ blockEdgeList P B := List.getElem_mem e.isLt
          let i := t.1
          let j := t.2.1
          let f := t.2.2
          have harc := (mem_blockEdgeList P B i j f).mp ht_mem
          have hteq : (i,j,f) = t := rfl
          have hwf : (blockMultigraph P B).w e = G'.w f := by change G'.w t.2.2 = G'.w f; rw [← hteq]
          rw [hwf]
          exact (block_intrastate_edge_le G T hN D (blockStateEquiv P B i).2 harc).trans (le_of_lt hAlB.2.2.2)
        set kB := (hglob_al_scale B hAl).choose
        have hge_kB : globGrid.base kB ≤ (blockMultigraph P B).w e := by simpa [blkCutoff, hAl] using hge
        by_cases hlt2 : (blockMultigraph P B).w e < 2 * globGrid.base kB
        · exact ⟨kB, hge_kB, hlt2⟩
        · push Not at hlt2
          have hkB_gt := (hglob_al_scale B hAl).choose_spec.2
          have hs_in : blockScale G T D B ∈ alignedScalesFor (blkSigma B) :=
            List.mem_filterMap.mpr ⟨B, List.mem_finRange B, by simp [hAl]⟩
          have hlo_le : loFor (blkSigma B) ≤ (blockMultigraph P B).w e :=
            (hloFor_le_mem _ _ hs_in).trans (le_of_lt (lt_of_lt_of_le hkB_gt hlt2))
          have hmem : (loFor (blkSigma B), (G.n : ℝ) ^ 16 * blkSigma B) ∈ globIntervals :=
            List.mem_map.mpr ⟨blkSigma B, Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨ec, hec, hec_w⟩), rfl⟩
          exact hglobCov _ hmem _ hlo_le hw_le
      localSteps_cov := fun B hns e => by
        let t := (blockEdgeList P B)[e]
        have ht_mem : t ∈ blockEdgeList P B := List.getElem_mem e.isLt
        let i := t.1
        let j := t.2.1
        let f := t.2.2
        have harc := (mem_blockEdgeList P B i j f).mp ht_mem
        have hteq : (i,j,f) = t := rfl
        have hwf : (blockMultigraph P B).w e = G'.w f := by change G'.w t.2.2 = G'.w f; rw [← hteq]
        rw [hwf]
        have hle := block_intrastate_edge_le G T hN D (blockStateEquiv P B i).2 harc
        have hs_pos : 0 < blockScale G T D B := by
          have hz0 := (blockStates_nonempty P B).choose_spec
          exact (stateBlockScale_bounds G T D (nonsingleton_block_pos G T D hns (Finset.mem_filter.mp hz0).2)).1
        have hpow : (3 * (D.h : ℝ) * (P.K : ℝ) ^ 2) < (2 : ℝ) ^ localSteps := by
          have hnat : 3 * D.h * P.K ^ 2 + 1 ≤ 2 ^ Nat.clog 2 (3 * D.h * P.K ^ 2 + 1) :=
            Nat.le_pow_clog (by norm_num) _
          have hnat2 : 3 * D.h * P.K ^ 2 < 2 ^ localSteps := by
            have hstep : 2 ^ localSteps = 2 ^ Nat.clog 2 (3 * D.h * P.K ^ 2 + 1) * 2 := by
              dsimp only [localSteps]; rw [Nat.pow_succ]
            omega
          exact_mod_cast hnat2
        nlinarith
      sepUpper_le_double := fun B r => by
        dsimp only [sepUpper]; split_ifs; exact min_le_left _ _; exact le_refl _
      sepUpper_mono := fun B {r1 r2} h12 => by
        dsimp only [sepUpper]
        have hpow : (2 : ℝ) ^ (r1 + 1) ≤ (2 : ℝ) ^ (r2 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hm := mul_le_mul_of_nonneg_right hpow (blockScale_nonneg G T D B)
        split_ifs
        · exact min_le_min hm (le_refl _)
        · exact hm
      unaligned_spec := fun B hns hna hAtt => by
        obtain ⟨thU, hthU⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B hAtt))
        have hσ_sp := hblkSigma_spec B hAtt
        have hunal : blockScale G T D B < blkSigma B / (G.n : ℝ) ^ 10 := by
          by_contra hge; push Not at hge; exact hna ⟨hns, hAtt, hge⟩
        have ⟨_, hedge_lt, hth_const⟩ := unaligned_block_properties G T hmst hN D
          (hblkMinZ_spec B).1 (hblkMinZ_spec B).2 hthU.symm hσ_sp.2.1 (hσ_sp.2.2 thU hthU.symm).1 hunal
        obtain ⟨kStar, hk1, hk2⟩ := hglob_th (blkMinZ B) hthU.symm
        have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
        have hN10 : (2 : ℝ) ≤ (G.n : ℝ) ^ 10 := by
          have : 2 ≤ G.n ^ 10 := by calc 2 ≤ G.n := by omega
            _ = G.n ^ 1 := (pow_one _).symm
            _ ≤ G.n ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
          exact_mod_cast this
        have hsc_lt : blockScale G T D B < blkSigma B / 2 :=
          lt_of_lt_of_le hunal (div_le_div_of_nonneg_left (le_of_lt hσ_sp.2.1) (by norm_num) hN10)
        refine ⟨thU, blkSigma B, kStar, hσ_sp.2.1, (hσ_sp.2.2 thU hthU.symm).1, hsc_lt,
          hth_const, hedge_lt, fun r => by dsimp only [sepUpper]; rw [if_pos hAtt],
          hk1, hk2, by linarith [(hσ_sp.2.2 thU hthU.symm).1]⟩
      noAtt_sepUpper := fun B hno r => by dsimp only [sepUpper]; rw [if_neg hno] }

/-- Block isolation lemma: if no state in `B` has `theta` satisfying `leW`, then `JoinConnected leW`
from any `z ∈ B` stays inside `B`. -/
theorem joinConnected_block_isol
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks} {leW : ℝ → Prop}
    (hno_att : ∀ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B →
      ∀ th : ℝ, theta (localRadialParams G T D) z = (th : WithTop ℝ) → ¬ leW th)
    {z y : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B)
    (hconn : JoinConnected G T D leW z y) :
    (localRadialParams G T D).blockOf y = B := by
  let P := localRadialParams G T D
  have hgen : ∀ v : JoinVertex G T D, Relation.ReflTransGen (JoinEdge G T D leW) (.inl z) v →
      ∃ w : StateVertex P, v = .inl w ∧ P.blockOf w = B := by
    intro v hv
    induction hv with
    | refl => exact ⟨z, rfl, hz⟩
    | @tail a b _ hab ih =>
      obtain ⟨w, rfl, hwB⟩ := ih
      cases b with
      | inl w' =>
        obtain ⟨_, hbm, _⟩ := hab
        obtain ⟨f, harc, _⟩ := hasArc_of_isBlockMSTEdge P hbm
        exact ⟨w', rfl,
          ((P.blockOf_eq_iff w' w).mpr (Relation.ReflTransGen.single ⟨f, P.hasArc_intrastate_symm harc⟩)).trans hwB⟩
      | inr p =>
        obtain ⟨_, th, hth, hlw⟩ := hab
        exact absurd hlw (hno_att w hwB th hth)
  obtain ⟨w, heq, hwB⟩ := hgen (.inl y) hconn
  cases heq; exact hwB

theorem joinConnected_tiny_isol (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D)
    {B : Fin (localRadialParams G T D).numBlocks} (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {leW : ℝ → Prop} (hbelow : ∀ a : ℝ, leW a → a < ctx.blkCutoff B)
    {z y : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B)
    (hconn : JoinConnected G T D leW z y) :
    (localRadialParams G T D).blockOf y = B := by
  apply joinConnected_block_isol G T D _ hz hconn
  intro w hwB th hth hlw
  have hlt := hbelow th hlw
  have hw_pos := nonsingleton_block_pos G T D hns hwB
  have ⟨_, hs_le_r, _⟩ := stateBlockScale_bounds G T D hw_pos
  rw [← blockScale_eq_stateBlockScale G T D B hwB] at hs_le_r
  have hB0_lt := (local_supportbase G T hmst hN D w).1.mpr (by rw [hth]; exact WithTop.coe_lt_top _)
  obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
  have hr_le_th := ((local_supportbase G T hmst hN D w).2 b0 th hb0.symm hth).1
  linarith [ctx.blkCutoff_le_scale B]

/-- Predicate that a state `z` is globally active at threshold `W`. -/
def IsGlobActive (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D) (W : ℝ)
    (z : StateVertex (localRadialParams G T D)) : Prop :=
  theta (localRadialParams G T D) z < (W : WithTop ℝ) ∨
    (ctx.blkAligned ((localRadialParams G T D).blockOf z) ∧
      ctx.blkCutoff ((localRadialParams G T D).blockOf z) < W)

/-- No state in a nonsingleton block `B` can be `IsGlobActive W` when `W ≤ ctx.blkCutoff B` (aligned)
or `W ≤ thU` (unaligned) or `¬ ctx.blkHasAtt B` (no-attachment). -/
theorem not_globActive_in_block (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D)
    {B : Fin (localRadialParams G T D).numBlocks} (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {W : ℝ} {z : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B)
    (hW : (ctx.blkAligned B → W ≤ ctx.blkCutoff B) ∧
          (¬ ctx.blkAligned B → ∀ th : ℝ, theta (localRadialParams G T D) z = (th : WithTop ℝ) → W ≤ th)) :
    ¬ IsGlobActive G T hmst hN D ctx W z := by
  intro hact
  rcases hact with hth_lt | ⟨hAl, hcut_lt⟩
  · by_cases hAl : ctx.blkAligned B
    · obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_trans hth_lt (WithTop.coe_lt_top _)))
      have hth_lt' := WithTop.coe_lt_coe.mp (hth ▸ hth_lt)
      have hz_pos := nonsingleton_block_pos G T D hns hz
      have ⟨_, hs_le_r, _⟩ := stateBlockScale_bounds G T D hz_pos
      rw [← blockScale_eq_stateBlockScale G T D B hz] at hs_le_r
      have hB0_lt := (local_supportbase G T hmst hN D z).1.mpr (by rw [← hth]; exact WithTop.coe_lt_top _)
      obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
      have hr_le_th := ((local_supportbase G T hmst hN D z).2 b0 th hb0.symm hth.symm).1
      linarith [ctx.blkCutoff_le_scale B, hW.1 hAl]
    · obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_trans hth_lt (WithTop.coe_lt_top _)))
      have hth_lt' := WithTop.coe_lt_coe.mp (hth ▸ hth_lt)
      linarith [hW.2 hAl th hth.symm]
  · rw [hz] at hAl hcut_lt
    linarith [hW.1 hAl]

/-- Key helper: if `z ∈ B` (nonsingleton) is `JoinConnected (< 2 * base k)` to a state `z_act`
satisfying `IsGlobActive (2 * base k) z_act`, then:
- `ctx.blkCutoff B ≤ ctx.globGrid.base k`
- if `¬ ctx.blkAligned B`, then `ctx.blkHasAtt B` AND `∀ r, ctx.sepUpper B r < ctx.globGrid.base k`! -/
theorem active_overlap_block_bound (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D)
    {B : Fin (localRadialParams G T D).numBlocks} (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {k : Fin ctx.globGrid.len}
    {z0 zact : StateVertex (localRadialParams G T D)} (hz0 : (localRadialParams G T D).blockOf z0 = B)
    (hconn : JoinConnected G T D (· < 2 * ctx.globGrid.base k) z0 zact)
    (hact : IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) zact) :
    ctx.blkCutoff B ≤ ctx.globGrid.base k ∧
    (¬ ctx.blkAligned B → ctx.blkHasAtt B ∧ ∀ r, ctx.sepUpper B r < ctx.globGrid.base k) := by
  by_cases hAl : ctx.blkAligned B
  · refine ⟨?_, fun hna => absurd hAl hna⟩
    obtain ⟨kB, hcut_eq, _⟩ := ctx.blkCutoff_aligned B hAl
    rw [hcut_eq]
    by_contra hlt_k; push Not at hlt_k
    have hk_lt : k.val < kB.val := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [show k = kB from Fin.ext heq.symm] at hlt_k; exact lt_irrefl _ hlt_k
      · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kB]
    have h2k_le : 2 * ctx.globGrid.base k ≤ ctx.blkCutoff B := by
      rw [hcut_eq]; exact ctx.globGrid.base_strictMono hk_lt
    have hzactB : (localRadialParams G T D).blockOf zact = B :=
      joinConnected_tiny_isol G T hmst hN D ctx hns (fun a ha => lt_of_lt_of_le ha h2k_le) hz0 hconn
    exact not_globActive_in_block G T hmst hN D ctx hns hzactB ⟨fun _ => h2k_le, fun hna => absurd hAl hna⟩ hact
  · have hAtt : ctx.blkHasAtt B := by
      by_contra hno
      have hzactB : (localRadialParams G T D).blockOf zact = B := by
        apply joinConnected_block_isol G T D _ hz0 hconn
        intro w hwB th hth _; exact hno ((ctx.blkHasAtt_iff B).mpr ⟨w, hwB, by rw [hth]; exact WithTop.coe_lt_top _⟩)
      exact not_globActive_in_block G T hmst hN D ctx hns hzactB
        ⟨fun h => absurd h hAl, fun _ th hth =>
          absurd ((ctx.blkHasAtt_iff B).mpr ⟨zact, hzactB, by rw [hth]; exact WithTop.coe_lt_top _⟩) hno⟩ hact
    obtain ⟨thU, σU, kStar, _, _, hsc_lt, hth_const, _, hsep_eq, hkS1, _, hsig_lt⟩ :=
      ctx.unaligned_spec B hns hAl hAtt
    have hkStar_le : kStar.val ≤ k.val := by
      by_contra hgt; push Not at hgt
      have h2k_le := ctx.globGrid.base_strictMono hgt
      have hzactB : (localRadialParams G T D).blockOf zact = B := by
        apply joinConnected_block_isol G T D _ hz0 hconn
        intro w hwB th hth hlt
        have := WithTop.coe_injective (hth.symm.trans (hth_const w hwB)); linarith
      exact not_globActive_in_block G T hmst hN D ctx hns hzactB
        ⟨fun h => absurd h hAl, fun _ th hth => by
          have := WithTop.coe_injective (hth.symm.trans (hth_const zact hzactB)); linarith⟩ hact
    have hbase_le : ctx.globGrid.base kStar ≤ ctx.globGrid.base k := by
      rcases eq_or_lt_of_le hkStar_le with heq | hlt
      · rw [show kStar = k from Fin.ext heq]
      · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos kStar]
    have hcut_eq := ctx.blkCutoff_notAligned B hAl
    refine ⟨by linarith, fun _ => ⟨hAtt, fun r => ?_⟩⟩
    rw [hsep_eq r]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hsig_lt hbase_le)

set_option maxHeartbeats 600000 in
/-- Classify any `JoinEdge G T D leP` path starting at `.inl x0` into either an intra-block
`blockMST` path or a global-grid path at some `k : Fin ctx.globGrid.len`. -/
theorem join_path_classify (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D)
    {leP : ℝ → Prop} (_hleP0 : leP 0) (hleP_down : ∀ {a c : ℝ}, a ≤ c → leP c → leP a)
    (x0 : StateVertex (localRadialParams G T D)) (b : JoinVertex G T D)
    (hab : Relation.ReflTransGen (JoinEdge G T D leP) (.inl x0) b) :
    (∃ (y : StateVertex (localRadialParams G T D)) (w : ℝ),
      b = .inl y ∧ (localRadialParams G T D).blockOf y = (localRadialParams G T D).blockOf x0 ∧
      (y = x0 ∨ (0 < w ∧ leP w ∧
        (∃ e ∈ (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges,
          (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).w e = w) ∧
        Relation.ReflTransGen (JoinEdge G T D (· ≤ w)) (.inl x0) (.inl y)))) ∨
    (∃ (k : Fin ctx.globGrid.len),
      leP (ctx.globGrid.base k) ∧
      Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k)) (.inl x0) b ∧
      (∃ z : StateVertex (localRadialParams G T D),
        Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k)) (.inl x0) (.inl z) ∧
        IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) z)) := by
  have hlift_join : ∀ {P1 P2 : ℝ → Prop}, (∀ a, P1 a → P2 a) →
      ∀ {a c : JoinVertex G T D},
        Relation.ReflTransGen (JoinEdge G T D P1) a c →
        Relation.ReflTransGen (JoinEdge G T D P2) a c := by
    intro P1 P2 h12 a c h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      refine Relation.ReflTransGen.tail ih ?_
      cases u <;> cases v
      · obtain ⟨w, hbm, h1⟩ := huv; exact ⟨w, hbm, h12 w h1⟩
      · obtain ⟨hown, th, hth, h1⟩ := huv; exact ⟨hown, th, hth, h12 th h1⟩
      · obtain ⟨hown, th, hth, h1⟩ := huv; exact ⟨hown, th, hth, h12 th h1⟩
      · obtain ⟨e, he, h1, hor⟩ := huv; exact ⟨e, he, h12 _ h1, hor⟩
  have hact_mono : ∀ {W1 W2 : ℝ} {z : StateVertex (localRadialParams G T D)}, W1 ≤ W2 →
      IsGlobActive G T hmst hN D ctx W1 z → IsGlobActive G T hmst hN D ctx W2 z := by
    intro W1 W2 z h12 h
    rcases h with h1 | ⟨h1, h2⟩
    · exact Or.inl (lt_of_lt_of_le h1 (WithTop.coe_le_coe.mpr h12))
    · exact Or.inr ⟨h1, lt_of_lt_of_le h2 h12⟩
  have hbm_edge_mem : ∀ {y1 y2 : StateVertex (localRadialParams G T D)} {w : ℝ},
      IsBlockMSTEdge (localRadialParams G T D) y1 y2 w →
      (localRadialParams G T D).blockOf y2 = (localRadialParams G T D).blockOf y1 ∧ 0 < w ∧
      ∃ e ∈ (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf y1)).edges,
        (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf y1)).w e = w := by
    intro y1 y2 w hbm
    obtain ⟨B, e, he, hw, hor⟩ := hbm
    have hB1 : (localRadialParams G T D).blockOf y1 = B := by
      rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> exact (blockStateEquiv (localRadialParams G T D) B _).2
    have hB2 : (localRadialParams G T D).blockOf y2 = B := by
      rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [← h2]; rw [← h1]] <;> exact (blockStateEquiv (localRadialParams G T D) B _).2
    have hwpos : 0 < w := by rw [← hw]; exact blockMultigraph_w_pos (localRadialParams G T D) B e
    subst hB1; exact ⟨hB2, hwpos, e, he, hw⟩
  have hns_of_edge : ∀ (B : Fin (localRadialParams G T D).numBlocks)
      (e : Fin (blockMultigraph (localRadialParams G T D) B).m),
      e ∈ (blockMST (localRadialParams G T D) B).edges → 2 ≤ blockSize (localRadialParams G T D) B := by
    intro B e he
    have hcard := (blockMST (localRadialParams G T D) B).card_edges (blockSize_pos (localRadialParams G T D) B)
    have hpos_e : 1 ≤ (blockMST (localRadialParams G T D) B).edges.card := Finset.card_pos.mpr ⟨e, he⟩
    change (blockMST (localRadialParams G T D) B).edges.card + 1 = blockSize (localRadialParams G T D) B at hcard; omega
  induction hab with
  | refl => exact Or.inl ⟨x0, 0, rfl, rfl, Or.inl rfl⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨y, w1, rfl, hyB, hy_eq | ⟨hw1_pos, hw1_le, ⟨e1, he1, hwe1⟩, hpath1⟩⟩ | ⟨k1, hk1_le, hpath1, z1, hz1_path, hz1_act⟩
    · subst hy_eq
      cases d with
      | inl y' =>
        obtain ⟨w2, hbm, hw2_le⟩ := hcd
        obtain ⟨hy'B, hw2_pos, e2, he2, hwe2⟩ := hbm_edge_mem hbm
        have hstep : JoinEdge G T D (· ≤ w2) (.inl y) (.inl y') := ⟨w2, hbm, le_refl w2⟩
        have hrt : Relation.ReflTransGen (JoinEdge G T D (· ≤ w2)) (.inl y) (.inl y') :=
          Relation.ReflTransGen.single hstep
        exact Or.inl ⟨y', w2, rfl, hy'B, Or.inr ⟨hw2_pos, hw2_le, ⟨e2, he2, hwe2⟩, hrt⟩⟩
      | inr p =>
        obtain ⟨hown, th, hth, hth_le⟩ := hcd
        obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_theta y hth
        have hstep : JoinEdge G T D (· < 2 * ctx.globGrid.base k) (.inl y) (.inr p) := ⟨hown, th, hth, hk2⟩
        have hrt : Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k)) (.inl y) (.inr p) :=
          Relation.ReflTransGen.single hstep
        exact Or.inr ⟨k, hleP_down hk1 hth_le, hrt,
          y, Relation.ReflTransGen.refl, Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hk2)⟩
    · cases d with
      | inl y' =>
        obtain ⟨w2, hbm, hw2_le⟩ := hcd
        obtain ⟨hy'B, hw2_pos, hex2⟩ := hbm_edge_mem hbm
        rw [hyB] at hy'B hex2
        obtain ⟨e2, he2, hwe2⟩ := hex2
        rcases le_total w1 w2 with h12 | h12
        · have hstep : JoinEdge G T D (· ≤ w2) (.inl y) (.inl y') := ⟨w2, hbm, le_refl w2⟩
          exact Or.inl ⟨y', w2, rfl, hy'B, Or.inr ⟨hw2_pos, hw2_le, ⟨e2, he2, hwe2⟩,
            Relation.ReflTransGen.tail (hlift_join (fun a ha => ha.trans h12) hpath1) hstep⟩⟩
        · have hstep : JoinEdge G T D (· ≤ w1) (.inl y) (.inl y') := ⟨w2, hbm, h12⟩
          exact Or.inl ⟨y', w1, rfl, hy'B, Or.inr ⟨hw1_pos, hw1_le, ⟨e1, he1, hwe1⟩,
            Relation.ReflTransGen.tail hpath1 hstep⟩⟩
      | inr p =>
        obtain ⟨hown, th, hth, hth_le⟩ := hcd
        obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_theta y hth
        by_cases hw1_lt : w1 < 2 * ctx.globGrid.base k
        · have hstep : JoinEdge G T D (· < 2 * ctx.globGrid.base k) (.inl y) (.inr p) := ⟨hown, th, hth, hk2⟩
          refine Or.inr ⟨k, hleP_down hk1 hth_le,
            Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_le_of_lt ha hw1_lt) hpath1) hstep,
            y, hlift_join (fun a ha => lt_of_le_of_lt ha hw1_lt) hpath1,
            Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hk2)⟩
        · push Not at hw1_lt
          have hns0 := hns_of_edge ((localRadialParams G T D).blockOf x0) e1 he1
          have hAtt0 : ctx.blkHasAtt ((localRadialParams G T D).blockOf x0) :=
            (ctx.blkHasAtt_iff _).mpr ⟨y, hyB, by rw [hth]; exact WithTop.coe_lt_top _⟩
          have hAl0 : ctx.blkAligned ((localRadialParams G T D).blockOf x0) := by
            by_contra hna
            obtain ⟨thU, σU, _, hσpos, hσle, _, hth_const, hedge_lt, _, _, _, _⟩ :=
              ctx.unaligned_spec ((localRadialParams G T D).blockOf x0) hns0 hna hAtt0
            have := WithTop.coe_injective (hth.symm.trans (hth_const y hyB))
            have hlt := hedge_lt e1 he1; rw [hwe1] at hlt; linarith
          have hcut_le : ctx.blkCutoff ((localRadialParams G T D).blockOf x0) ≤ w1 := by
            have hy_pos := nonsingleton_block_pos G T D hns0 hyB
            have ⟨_, hs_le_r, _⟩ := stateBlockScale_bounds G T D hy_pos
            rw [← blockScale_eq_stateBlockScale G T D ((localRadialParams G T D).blockOf x0) hyB] at hs_le_r
            have hB0_lt := (local_supportbase G T hmst hN D y).1.mpr (by rw [hth]; exact WithTop.coe_lt_top _)
            obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
            have hr_le_th := ((local_supportbase G T hmst hN D y).2 b0 th hb0.symm hth).1
            linarith [ctx.blkCutoff_le_scale ((localRadialParams G T D).blockOf x0)]
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_aligned_edge ((localRadialParams G T D).blockOf x0) hAl0 e1 (hwe1.symm ▸ hcut_le)
          rw [hwe1] at hk2_1 hk2_2
          have hth_lt2 : th < 2 * ctx.globGrid.base k2 := lt_of_lt_of_le hk2 (hw1_lt.trans (le_of_lt hk2_2))
          have hstep : JoinEdge G T D (· < 2 * ctx.globGrid.base k2) (.inl y) (.inr p) := ⟨hown, th, hth, hth_lt2⟩
          exact Or.inr ⟨k2, hleP_down hk2_1 hw1_le,
            Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_le_of_lt ha hk2_2) hpath1) hstep,
            y, hlift_join (fun a ha => lt_of_le_of_lt ha hk2_2) hpath1,
            Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hth_lt2)⟩
    · cases c with
      | inl y =>
        cases d with
        | inl y' =>
          obtain ⟨w2, hbm, hw2_le⟩ := hcd
          by_cases hw2_lt : w2 < 2 * ctx.globGrid.base k1
          · exact Or.inr ⟨k1, hk1_le, Relation.ReflTransGen.tail hpath1 ⟨w2, hbm, hw2_lt⟩, z1, hz1_path, hz1_act⟩
          · push Not at hw2_lt
            obtain ⟨_, _, e2, he2, hwe2⟩ := hbm_edge_mem hbm
            have hnsy := hns_of_edge ((localRadialParams G T D).blockOf y) e2 he2
            have hsymm_k1 : ∀ {u v : JoinVertex G T D},
                Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k1)) u v →
                Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k1)) v u := by
              intro u v h
              induction h with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hst ihs => exact Relation.ReflTransGen.head (joinEdge_symm G T D hst) ihs
            have hy_z1 : JoinConnected G T D (· < 2 * ctx.globGrid.base k1) y z1 :=
              Relation.ReflTransGen.trans (hsymm_k1 hpath1) hz1_path
            have ⟨hcut_le_k1, hna_spec⟩ := active_overlap_block_bound G T hmst hN D ctx hnsy rfl hy_z1 hz1_act
            have hAl_y : ctx.blkAligned ((localRadialParams G T D).blockOf y) := by
              by_contra hna
              obtain ⟨hAtt, _⟩ := hna_spec hna
              obtain ⟨_, σU, kStar, _, _, _, _, hedge_lt, hsep_eq, _, _, hsig_lt⟩ :=
                ctx.unaligned_spec ((localRadialParams G T D).blockOf y) hnsy hna hAtt
              have hlt := hwe2 ▸ hedge_lt e2 he2
              have hw_ls := hwe2 ▸ ctx.localSteps_cov ((localRadialParams G T D).blockOf y) hnsy e2
              have hsep_ls := (hna_spec hna).2 ctx.localSteps
              have hle_min : w2 < min ((2 : ℝ) ^ (ctx.localSteps + 1) * blockScale G T D ((localRadialParams G T D).blockOf y)) (σU / 2) := by
                refine lt_min ?_ hlt
                have hs_nn := blockScale_nonneg G T D ((localRadialParams G T D).blockOf y)
                have : (2 : ℝ) ^ ctx.localSteps ≤ (2 : ℝ) ^ (ctx.localSteps + 1) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith
              rw [← hsep_eq ctx.localSteps] at hle_min
              linarith [ctx.globGrid.base_pos k1]
            have hcut_le_w2 : ctx.blkCutoff ((localRadialParams G T D).blockOf y) ≤ w2 := by linarith [ctx.globGrid.base_pos k1]
            obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_aligned_edge ((localRadialParams G T D).blockOf y) hAl_y e2 (hwe2.symm ▸ hcut_le_w2)
            rw [hwe2] at hk2_1 hk2_2
            have h12 : 2 * ctx.globGrid.base k1 ≤ 2 * ctx.globGrid.base k2 := by linarith
            exact Or.inr ⟨k2, hleP_down hk2_1 hw2_le,
              Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_lt_of_le ha h12) hpath1) ⟨w2, hbm, hk2_2⟩,
              z1, hlift_join (fun a ha => lt_of_lt_of_le ha h12) hz1_path, hact_mono h12 hz1_act⟩
        | inr p =>
          obtain ⟨hown, th, hth, hth_le⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_theta y hth
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr ⟨k2, hleP_down hk2_1 hth_le,
              Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨hown, th, hth, hk2_2⟩,
              z1, hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩
          · exact Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨hown, th, hth, lt_of_lt_of_le hk2_2 (by linarith)⟩,
              z1, hz1_path, hz1_act⟩
      | inr p =>
        cases d with
        | inl y =>
          obtain ⟨hown, th, hth, hth_le⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_theta y hth
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr ⟨k2, hleP_down hk2_1 hth_le,
              Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨hown, th, hth, hk2_2⟩,
              z1, hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩
          · exact Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨hown, th, hth, lt_of_lt_of_le hk2_2 (by linarith)⟩,
              z1, hz1_path, hz1_act⟩
        | inr q =>
          obtain ⟨e, he_cut, hwe_le, hor⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_corridor e he_cut
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr ⟨k2, hleP_down hk2_1 hwe_le,
              Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨e, he_cut, hk2_2, hor⟩,
              z1, hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩
          · exact Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨e, he_cut, lt_of_lt_of_le hk2_2 (by linarith), hor⟩,
              z1, hz1_path, hz1_act⟩

end GeneralBranch

end SSSP.Local
