import SSSP.Outer.OuterScales
import SSSP.Auxiliary.Calendars

/-!
# Outer Doubling Grids and Aligned/Unaligned Block Classification (Section 8.2)

Formalizes:
1. Unaligned block attachment constancy (`outer_unaligned_theta_const`).
2. `OuterGridCtx`, its returned inputs `OuterGridInputs` and the assembly `mkOuterGridCtxOf`
   (the traced inputs are computed in `OuterGridConstruction`): classifies nonsingleton positive ordinary
   blocks into aligned (`F^2 * s_U ≥ a_U`) and unaligned (`F^2 * s_U < a_U`) blocks, builds the
   merged global `DoublingGrid` and separate local block grids, and assigns cutoffs
   `s_U / 2 < t_U ≤ s_U`.
-/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ### Section 2b: Unaligned/Aligned Blocks, Global Doubling Grid, and Cutoffs (Lemma 8.4) -/

section OuterGridContext

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- In an ordinary block `B`, if every edge of `blockMultigraph P B` has weight `≤ th`, then
`augTheta` is constant on `B` once any state in `B` has `augTheta = th` and every state in `B`
has `augTheta ≥ th`. -/
theorem outer_unaligned_theta_const {B : Fin (outerRadialParams D cert hmst).numBlocks}
    {th : ℝ} (hth_pos : 0 < th)
    (hmin : ∃ z0 : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z0 = B ∧
      augTheta D cert hmst (.ord z0) = (th : WithTop ℝ))
    (hge : ∀ z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z = B →
      (th : WithTop ℝ) ≤ augTheta D cert hmst (.ord z))
    (hedge : ∀ x y : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf x = B →
      ∀ i : Fin (outerPrunedGraph D cert hmst).m,
      (outerRadialParams D cert hmst).HasArc x y (.intrastate i) →
      (outerPrunedGraph D cert hmst).w i ≤ th) :
    ∀ z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z = B →
      augTheta D cert hmst (.ord z) = (th : WithTop ℝ) := by
  let P := outerRadialParams D cert hmst
  obtain ⟨z0, hz0B, hz0th⟩ := hmin
  -- Every pair in `B` is reachable via intrastate arcs of length `≤ th`.
  have hwalk_le : ∀ x y : StateVertex P, P.InSameBlock x y → P.blockOf x = B →
      ∃ q : AugStateWalk D cert hmst (.ord x) (.ord y), q.isMacroFree ∧ q.maxArcLen ≤ th := by
    intro x y hxy hxB
    induction hxy with
    | refl => exact ⟨.nil (.ord x), trivial, le_of_lt hth_pos⟩
    | @tail a c _ hstep ih =>
      obtain ⟨q1, hq1mf, hq1max⟩ := ih
      obtain ⟨i, harc⟩ := hstep
      have haB : P.blockOf a = B := ((P.blockOf_eq_iff x a).mpr ‹_›).symm.trans hxB
      have hwi : (outerPrunedGraph D cert hmst).w i ≤ th := hedge a c haB i harc
      have haug : AugHasArc D cert hmst (.ord a) (.ord c) (.ord (.intrastate i)) :=
        ⟨a, c, rfl, rfl, harc⟩
      let q2 : AugStateWalk D cert hmst (.ord a) (.ord c) := .cons (.ord (.intrastate i)) haug (.nil _)
      refine ⟨q1.append q2, (AugStateWalk.isMacroFree_append _ _).mpr ⟨hq1mf, ⟨rfl, trivial⟩⟩, ?_⟩
      rw [AugStateWalk.maxArcLen_append]
      refine max_le hq1max ?_
      simp only [q2, AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen]
      exact max_le hwi (le_of_lt hth_pos)
  intro z hzB
  apply le_antisymm _ (hge z hzB)
  have hI_z0 : augI_star D cert hmst (.ord z0) ≤ (th : WithTop ℝ) := by
    rw [← hz0th]; exact le_max_left _ _
  have hO_z0 : augO_star D cert hmst (.ord z0) ≤ (th : WithTop ℝ) := by
    rw [← hz0th]; exact le_max_right _ _
  obtain ⟨di, hdi⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hI_z0 (WithTop.coe_lt_top th)))
  obtain ⟨do_, hdo⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hO_z0 (WithTop.coe_lt_top th)))
  have hdi_le : di ≤ th := WithTop.coe_le_coe.mp (hdi ▸ hI_z0)
  have hdo_le : do_ ≤ th := WithTop.coe_le_coe.mp (hdo ▸ hO_z0)
  obtain ⟨ei, hi, qi, hmi, hqimf, hqimax⟩ := augI_star_attained D cert hmst hdi.symm
  obtain ⟨eo, yo, qo, hmo, hqomf, hqomax⟩ := augO_star_attained D cert hmst hdo.symm
  obtain ⟨q_to, hqto_mf, hqto_max⟩ := hwalk_le z0 z ((P.blockOf_eq_iff z0 z).mp (hz0B.trans hzB.symm)) hz0B
  obtain ⟨q_from, hqfrom_mf, hqfrom_max⟩ := hwalk_le z z0 ((P.blockOf_eq_iff z z0).mp (hzB.trans hz0B.symm)) hzB
  have hIz : augI_star D cert hmst (.ord z) ≤ (th : WithTop ℝ) := by
    have h1 := augI_star_le_of_walk D cert hmst hmi (qi.append q_to)
      ((AugStateWalk.isMacroFree_append _ _).mpr ⟨hqimf, hqto_mf⟩)
    refine h1.trans (WithTop.coe_le_coe.mpr ?_)
    rw [AugStateWalk.maxArcLen_append]
    have hwe : (outerPrunedGraph D cert hmst).w ei ≤ th := (le_max_left _ _).trans (le_of_eq hqimax |>.trans hdi_le)
    have hqi : qi.maxArcLen ≤ th := (le_max_right _ _).trans (le_of_eq hqimax |>.trans hdi_le)
    exact max_le hwe (max_le hqi hqto_max)
  have hOz : augO_star D cert hmst (.ord z) ≤ (th : WithTop ℝ) := by
    have h1 := augO_star_le_of_walk D cert hmst hmo (q_from.append qo)
      ((AugStateWalk.isMacroFree_append _ _).mpr ⟨hqfrom_mf, hqomf⟩)
    refine h1.trans (WithTop.coe_le_coe.mpr ?_)
    rw [AugStateWalk.maxArcLen_append]
    have hwe : (outerPrunedGraph D cert hmst).w eo ≤ th := (le_max_left _ _).trans (le_of_eq hqomax |>.trans hdo_le)
    have hqo : qo.maxArcLen ≤ th := (le_max_right _ _).trans (le_of_eq hqomax |>.trans hdo_le)
    exact max_le hwe (max_le hqfrom_max hqo)
  exact max_le hIz hOz

/-- Bundled global doubling grid, alignment classification, local grids, and cutoffs
for the outer hierarchy (Section 8.2 / Lemma 8.4). -/
structure OuterGridCtx {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST) where
  globGrid : DoublingGrid
  blkHasAtt : Fin (outerRadialParams D cert hmst).numBlocks → Prop
  blkAligned : Fin (outerRadialParams D cert hmst).numBlocks → Prop
  blkCutoff : Fin (outerRadialParams D cert hmst).numBlocks → ℝ
  localSteps : ℕ
  sepUpper : Fin (outerRadialParams D cert hmst).numBlocks → ℕ → ℝ
  blkHasAtt_iff : ∀ B, blkHasAtt B ↔
    ∃ z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z = B ∧ augTheta D cert hmst (.ord z) < ⊤
  blkAligned_ns : ∀ B, blkAligned B → 2 ≤ blockSize (outerRadialParams D cert hmst) B
  blkAligned_hasAtt : ∀ B, blkAligned B → blkHasAtt B
  blkCutoff_le_scale : ∀ B, blkCutoff B ≤ outerBlockScale D cert hmst B
  blkCutoff_half_lt : ∀ B, 2 ≤ blockSize (outerRadialParams D cert hmst) B →
    outerBlockScale D cert hmst B / 2 < blkCutoff B
  blkCutoff_pos : ∀ B, 2 ≤ blockSize (outerRadialParams D cert hmst) B → 0 < blkCutoff B
  blkCutoff_notAligned : ∀ B, ¬ blkAligned B → blkCutoff B = outerBlockScale D cert hmst B
  blkCutoff_aligned : ∀ B, blkAligned B → ∃ kB : Fin globGrid.len,
    blkCutoff B = globGrid.base kB ∧ outerBlockScale D cert hmst B < 2 * globGrid.base kB
  glob_covers_corridor : ∀ e ∈ D.cutEdges,
    ∃ k : Fin globGrid.len, globGrid.base k ≤ G.w e ∧ G.w e < 2 * globGrid.base k
  glob_covers_theta : ∀ (z : AugState D cert hmst) {th : ℝ},
    augTheta D cert hmst z = (th : WithTop ℝ) →
    ∃ k : Fin globGrid.len, globGrid.base k ≤ th ∧ th < 2 * globGrid.base k
  glob_covers_aligned_edge : ∀ (B : Fin (outerRadialParams D cert hmst).numBlocks),
    blkAligned B → ∀ (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m),
    blkCutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e →
    ∃ k : Fin globGrid.len,
      globGrid.base k ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e ∧
      (blockMultigraph (outerRadialParams D cert hmst) B).w e < 2 * globGrid.base k
  localSteps_cov : ∀ (B : Fin (outerRadialParams D cert hmst).numBlocks),
    2 ≤ blockSize (outerRadialParams D cert hmst) B →
    ∀ e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
      (blockMultigraph (outerRadialParams D cert hmst) B).w e <
        (2 : ℝ) ^ localSteps * blkCutoff B
  sepUpper_le_double : ∀ B r, sepUpper B r ≤ (2 : ℝ) ^ (r + 1) * blkCutoff B
  sepUpper_mono : ∀ B {r1 r2 : ℕ}, r1 ≤ r2 → sepUpper B r1 ≤ sepUpper B r2
  unaligned_spec : ∀ B, 2 ≤ blockSize (outerRadialParams D cert hmst) B →
    ¬ blkAligned B → blkHasAtt B →
    ∃ (thU aU : ℝ) (kStar : Fin globGrid.len),
      0 < aU ∧ aU ≤ thU ∧
      outerBlockScale D cert hmst B < aU / 2 ∧
      (∀ z : StateVertex (outerRadialParams D cert hmst),
        (outerRadialParams D cert hmst).blockOf z = B →
        augTheta D cert hmst (.ord z) = (thU : WithTop ℝ)) ∧
      (∀ e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
        (blockMultigraph (outerRadialParams D cert hmst) B).w e < aU / 2) ∧
      (∀ r : ℕ, sepUpper B r = min ((2 : ℝ) ^ (r + 1) * blkCutoff B) (aU / 2)) ∧
      globGrid.base kStar ≤ thU ∧ thU < 2 * globGrid.base kStar ∧ aU / 2 < globGrid.base kStar
  noAtt_sepUpper : ∀ B, ¬ blkHasAtt B → ∀ r : ℕ,
    sepUpper B r = (2 : ℝ) ^ (r + 1) * blkCutoff B

/-- Returned per-block and grid data from which `OuterGridCtx` is assembled (Lemma 8.4):
attachment flags, minimizing states, compressed block names, alignment flags, the merged global
doubling grid with its coverage certificates, and the stored cutoffs. All values are data; the
remaining fields are erased correctness certificates. -/
structure OuterGridInputs {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST) where
  hasAtt : Fin (outerRadialParams D cert hmst).numBlocks → Bool
  hasAtt_iff : ∀ B, hasAtt B = true ↔
    ∃ z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z = B ∧ augTheta D cert hmst (.ord z) < ⊤
  minState : Fin (outerRadialParams D cert hmst).numBlocks → StateVertex (outerRadialParams D cert hmst)
  minState_spec : ∀ B, hasAtt B = true →
    (outerRadialParams D cert hmst).blockOf (minState B) = B ∧
    ∀ z : StateVertex (outerRadialParams D cert hmst), (outerRadialParams D cert hmst).blockOf z = B →
      augTheta D cert hmst (.ord (minState B)) ≤ augTheta D cert hmst (.ord z)
  name : Fin (outerRadialParams D cert hmst).numBlocks → ℝ
  name_spec : ∀ B, hasAtt B = true →
    (∃ idx : Fin cert.dict.length, (macroEdgesWithIdx D cert hmst idx).Nonempty ∧
        compressedName D cert hmst idx = name B) ∧
    0 < name B ∧
    ∀ th : ℝ, augTheta D cert hmst (.ord (minState B)) = (th : WithTop ℝ) →
      name B ≤ th ∧ th < outerF D cert * name B
  aligned : Fin (outerRadialParams D cert hmst).numBlocks → Bool
  aligned_iff : ∀ B, aligned B = true ↔
    2 ≤ blockSize (outerRadialParams D cert hmst) B ∧ hasAtt B = true ∧
      name B ≤ outerF D cert ^ 2 * outerBlockScale D cert hmst B
  grid : DoublingGrid
  cover_corridor : ∀ e ∈ D.cutEdges,
    ∃ k : Fin grid.len, grid.base k ≤ G.w e ∧ G.w e < 2 * grid.base k
  cover_name : ∀ idx : Fin cert.dict.length, (macroEdgesWithIdx D cert hmst idx).Nonempty →
    ∀ x : ℝ, compressedName D cert hmst idx ≤ x → x ≤ outerF D cert * compressedName D cert hmst idx →
      ∃ k : Fin grid.len, grid.base k ≤ x ∧ x < 2 * grid.base k
  cover_aligned : ∀ B, aligned B = true →
    ∀ x : ℝ, min (name B) (outerBlockScale D cert hmst B) ≤ x → x ≤ outerF D cert ^ 3 * name B →
      ∃ k : Fin grid.len, grid.base k ≤ x ∧ x < 2 * grid.base k
  cutoff : Fin (outerRadialParams D cert hmst).numBlocks → ℝ
  cutoff_aligned : ∀ B, aligned B = true → ∃ k : Fin grid.len,
    cutoff B = grid.base k ∧ grid.base k ≤ outerBlockScale D cert hmst B ∧
      outerBlockScale D cert hmst B < 2 * grid.base k
  cutoff_notAligned : ∀ B, aligned B = false → cutoff B = outerBlockScale D cert hmst B

/-- Assemble the `OuterGridCtx` for Lemma 8.4 from returned grid inputs:
aligned blocks (`a_U ≤ F^2 * s_U`) use the floor of `s_U` on the merged global grid, every
other block uses `s_U` with its separate local doubling grid capped below `a_U / 2`. -/
noncomputable def mkOuterGridCtxOf (I : OuterGridInputs D cert hmst) : OuterGridCtx D cert hmst := by
  classical
  let P := outerRadialParams D cert hmst
  let F := outerF D cert
  have hF2 : (2 : ℝ) ≤ F := outerF_ge_two D cert
  have hFpos : 0 < F := outerF_pos D cert
  let blkHasAtt : Fin P.numBlocks → Prop := fun B => I.hasAtt B = true
  have hminZ_lt : ∀ B, blkHasAtt B → augTheta D cert hmst (.ord (I.minState B)) < ⊤ := by
    intro B h
    obtain ⟨z0, hz0B, hz0lt⟩ := (I.hasAtt_iff B).mp h
    exact lt_of_le_of_lt ((I.minState_spec B h).2 z0 hz0B) hz0lt
  let blkAligned : Fin P.numBlocks → Prop := fun B => I.aligned B = true
  have hal_iff : ∀ B, blkAligned B ↔
      2 ≤ blockSize P B ∧ blkHasAtt B ∧ I.name B ≤ F ^ 2 * outerBlockScale D cert hmst B :=
    fun B => I.aligned_iff B
  let localSteps : ℕ := Nat.clog 2 (8 * 16 ^ 2 * D.h + 1)
  have hlocalSteps : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) < (2 : ℝ) ^ localSteps := by
    have h1 : 8 * 16 ^ 2 * D.h + 1 ≤ 2 ^ localSteps := Nat.le_pow_clog (by norm_num) _
    have h2 : ((8 * 16 ^ 2 * D.h + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ localSteps := by exact_mod_cast h1
    push_cast at h2; linarith
  have hcut_le : ∀ B, I.cutoff B ≤ outerBlockScale D cert hmst B := by
    intro B
    cases hB : I.aligned B
    · rw [I.cutoff_notAligned B hB]
    · obtain ⟨k, hk, hk1, _⟩ := I.cutoff_aligned B hB; rw [hk]; exact hk1
  have hcut_lt : ∀ B, 2 ≤ blockSize P B → outerBlockScale D cert hmst B < 2 * I.cutoff B := by
    intro B hns
    cases hB : I.aligned B
    · rw [I.cutoff_notAligned B hB]; linarith [outerBlockScale_pos D cert hmst hns]
    · obtain ⟨k, hk, _, hk2⟩ := I.cutoff_aligned B hB; rw [hk]; exact hk2
  have hcut_pos : ∀ B, 2 ≤ blockSize P B → 0 < I.cutoff B := by
    intro B hns
    cases hB : I.aligned B
    · rw [I.cutoff_notAligned B hB]; exact outerBlockScale_pos D cert hmst hns
    · obtain ⟨k, hk, _, _⟩ := I.cutoff_aligned B hB; rw [hk]; exact I.grid.base_pos k
  have hcut_nn : ∀ B, 0 ≤ I.cutoff B := by
    intro B
    cases hB : I.aligned B
    · rw [I.cutoff_notAligned B hB]
      obtain ⟨z, _, hrz⟩ := outerBlockScale_attained D cert hmst B
      rw [← hrz]; exact D.r_nonneg _
    · obtain ⟨k, hk, _, _⟩ := I.cutoff_aligned B hB; rw [hk]; exact le_of_lt (I.grid.base_pos k)
  let sepUpper : Fin P.numBlocks → ℕ → ℝ := fun B r =>
    if I.hasAtt B = true then min ((2 : ℝ) ^ (r + 1) * I.cutoff B) (I.name B / 2)
    else (2 : ℝ) ^ (r + 1) * I.cutoff B
  refine
    { globGrid := I.grid
      blkHasAtt := blkHasAtt
      blkAligned := blkAligned
      blkCutoff := I.cutoff
      localSteps := localSteps
      sepUpper := sepUpper
      blkHasAtt_iff := I.hasAtt_iff
      blkAligned_ns := fun B h => ((hal_iff B).mp h).1
      blkAligned_hasAtt := fun B h => ((hal_iff B).mp h).2.1
      blkCutoff_le_scale := hcut_le
      blkCutoff_half_lt := fun B hns => by have := hcut_lt B hns; linarith
      blkCutoff_pos := hcut_pos
      blkCutoff_notAligned := fun B h => I.cutoff_notAligned B (by simpa [blkAligned] using h)
      blkCutoff_aligned := fun B h => by
        obtain ⟨k, hk, _, hk2⟩ := I.cutoff_aligned B h
        exact ⟨k, hk, hk2⟩
      glob_covers_corridor := I.cover_corridor
      glob_covers_theta := fun z th hth => by
        obtain ⟨e, hm, hle, hlt⟩ := exists_compressedName_for_augTheta D cert hmst hth
        let idx := outerMacroDictIdx D cert hmst e hm
        have hne : (macroEdgesWithIdx D cert hmst idx).Nonempty :=
          ⟨e, by simp [macroEdgesWithIdx, idx, hm]⟩
        exact I.cover_name idx hne th hle (le_of_lt hlt)
      glob_covers_aligned_edge := fun B hal e he_ge => by
        have hal' := (hal_iff B).mp hal
        have hw_le : (blockMultigraph P B).w e ≤ 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B :=
          outer_blockMultigraph_edge_le D cert hmst B e
        obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hminZ_lt B hal'.2.1))
        obtain ⟨_, hth_lt⟩ := (I.name_spec B hal'.2.1).2.2 th hth.symm
        obtain ⟨hb0, hb0_eq⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt
          ((outer_bottleneck D cert hmst (.ord (I.minState B))).1.mpr (by rw [← hth]; exact WithTop.coe_lt_top th)))
        have hr_le_th : D.r (P.statePhys (I.minState B)) ≤ th :=
          ((outer_bottleneck D cert hmst (.ord (I.minState B))).2 hb0 th hb0_eq.symm hth.symm).1
        have hs_le_th : outerBlockScale D cert hmst B ≤ th :=
          (outerBlockScale_le D cert hmst (I.minState_spec B hal'.2.1).1).trans hr_le_th
        have hrat : 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) < F := by linarith [outer_edge_ratio_lt_F D cert]
        have ha_pos : 0 < I.name B := (I.name_spec B hal'.2.1).2.1
        have hs_pos : 0 < outerBlockScale D cert hmst B := outerBlockScale_pos D cert hmst hal'.1
        have hw_upper : (blockMultigraph P B).w e ≤ F ^ 3 * I.name B := by
          have h1 : 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B ≤ F * (F * I.name B) := by
            have hlt1 : outerBlockScale D cert hmst B ≤ F * I.name B := le_of_lt (lt_of_le_of_lt hs_le_th hth_lt)
            nlinarith
          have h2 : F * (F * I.name B) ≤ F ^ 3 * I.name B := by
            have : F ^ 2 ≤ F ^ 3 := by nlinarith
            nlinarith
          linarith
        by_cases hge_min : min (I.name B) (outerBlockScale D cert hmst B) ≤ (blockMultigraph P B).w e
        · exact I.cover_aligned B hal _ hge_min hw_upper
        · push Not at hge_min
          obtain ⟨k, hk, _, hk2⟩ := I.cutoff_aligned B hal
          refine ⟨k, ?_, ?_⟩
          · rw [← hk]; exact he_ge
          · exact lt_trans (lt_of_lt_of_le hge_min (min_le_right _ _)) hk2
      localSteps_cov := fun B hns e => by
        have hw := outer_blockMultigraph_edge_le D cert hmst B e
        have ht := hcut_lt B hns
        have htpos := hcut_pos B hns
        have h1 : 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B <
            8 * (16 : ℝ) ^ 2 * (D.h : ℝ) * I.cutoff B := by
          have hc : (0 : ℝ) < 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) := by
            have : 1 ≤ D.h := by unfold OwnerDecomp.h; omega
            positivity
          nlinarith
        have h2 : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) * I.cutoff B < (2 : ℝ) ^ localSteps * I.cutoff B :=
          mul_lt_mul_of_pos_right hlocalSteps htpos
        linarith
      sepUpper_le_double := fun B r => by
        dsimp only [sepUpper]; split_ifs
        · exact min_le_left _ _
        · exact le_refl _
      sepUpper_mono := fun B {r1 r2} hr => by
        have hpow : (2 : ℝ) ^ (r1 + 1) ≤ (2 : ℝ) ^ (r2 + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hmul : (2 : ℝ) ^ (r1 + 1) * I.cutoff B ≤ (2 : ℝ) ^ (r2 + 1) * I.cutoff B :=
          mul_le_mul_of_nonneg_right hpow (hcut_nn B)
        dsimp only [sepUpper]; split_ifs
        · exact min_le_min_right _ hmul
        · exact hmul
      unaligned_spec := fun B hns hnotAl hAtt => by
        have hlt_s : F ^ 2 * outerBlockScale D cert hmst B < I.name B := by
          by_contra hge; push Not at hge; exact hnotAl ((hal_iff B).mpr ⟨hns, hAtt, hge⟩)
        obtain ⟨thU, hthU⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hminZ_lt B hAtt))
        obtain ⟨⟨idx, hne_idx, hidx_eq⟩, ha_pos, hth_bnds⟩ := I.name_spec B hAtt
        obtain ⟨ha_le_th, hth_lt_Fa⟩ := hth_bnds thU hthU.symm
        have hs_pos := outerBlockScale_pos D cert hmst hns
        have hrat := outer_edge_ratio_lt_F D cert
        have hedge_lt : ∀ x y : StateVertex P, P.blockOf x = B →
            ∀ i : Fin (outerPrunedGraph D cert hmst).m,
            P.HasArc x y (.intrastate i) →
            (outerPrunedGraph D cert hmst).w i < I.name B / 2 := by
          intro x y hxB i harc
          have hw := outer_block_intrastate_edge_le D cert hmst hxB harc
          have h1 : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B < F ^ 2 * outerBlockScale D cert hmst B := by
            have hF_sq : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) < F ^ 2 := by nlinarith
            exact mul_lt_mul_of_pos_right hF_sq hs_pos
          linarith
        have hbm_lt : ∀ e : Fin (blockMultigraph P B).m,
            (blockMultigraph P B).w e < I.name B / 2 := by
          intro e
          have hw := outer_blockMultigraph_edge_le D cert hmst B e
          have h1 : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B < F ^ 2 * outerBlockScale D cert hmst B := by
            have hF_sq : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) < F ^ 2 := by nlinarith
            exact mul_lt_mul_of_pos_right hF_sq hs_pos
          linarith
        have hth_const : ∀ z : StateVertex P, P.blockOf z = B →
            augTheta D cert hmst (.ord z) = (thU : WithTop ℝ) :=
          outer_unaligned_theta_const D cert hmst (by linarith)
            ⟨I.minState B, (I.minState_spec B hAtt).1, hthU.symm⟩
            (fun z hz => by rw [hthU]; exact (I.minState_spec B hAtt).2 z hz)
            (fun x y hxB i harc => le_of_lt (lt_of_lt_of_le (hedge_lt x y hxB i harc) (by linarith)))
        obtain ⟨kStar, hk1, hk2⟩ := I.cover_name idx hne_idx thU (by rw [hidx_eq]; exact ha_le_th)
          (by rw [hidx_eq]; exact le_of_lt hth_lt_Fa)
        refine ⟨thU, I.name B, kStar, ha_pos, ha_le_th, by nlinarith, hth_const, hbm_lt,
          fun r => by dsimp only [sepUpper]; rw [if_pos hAtt], hk1, hk2, ?_⟩
        linarith
      noAtt_sepUpper := fun B hno r => by
        dsimp only [sepUpper]; rw [if_neg hno] }

end OuterGridContext

end SSSP.Outer
