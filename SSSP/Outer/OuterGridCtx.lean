import SSSP.Outer.OuterScales
import SSSP.Auxiliary.Calendars

/-!
# Outer Doubling Grids and Aligned/Unaligned Block Classification (Section 8.2)

Formalizes:
1. Unaligned block attachment constancy (`outer_unaligned_theta_const`).
2. `OuterGridCtx` and constructive `mkOuterGridCtx`: classifies nonsingleton positive ordinary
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

/-- Construct the `OuterGridCtx` for Lemma 8.4:
1. Compress macro names to `compressedName idx` (`idx : Fin cert.dict.length`).
2. Classify each nonsingleton positive ordinary block `B` with finite attachment as aligned
   (`a_B ≤ F^2 * s_B`) or unaligned (`F^2 * s_B < a_B`).
3. Form support intervals `[min(a, min_{aligned B → a} s_B), F^3 * a]` for every used dictionary
   name and `[w(e), w(e)]` for every corridor cut edge `e ∈ D.cutEdges`, and merge them via
   `buildMergedDoublingGrid`. -/
noncomputable def mkOuterGridCtx : OuterGridCtx D cert hmst := by
  classical
  let P := outerRadialParams D cert hmst
  let F := outerF D cert
  have hF2 : (2 : ℝ) ≤ F := outerF_ge_two D cert
  have hFpos : 0 < F := outerF_pos D cert
  let blkHasAtt : Fin P.numBlocks → Prop := fun B =>
    ∃ z : StateVertex P, P.blockOf z = B ∧ augTheta D cert hmst (.ord z) < ⊤
  let blkMinZ : Fin P.numBlocks → StateVertex P := fun B =>
    ((blockStates P B).exists_min_image (fun z => augTheta D cert hmst (.ord z))
      (blockStates_nonempty P B)).choose
  have hblkMinZ_spec : ∀ B, P.blockOf (blkMinZ B) = B ∧
      ∀ z : StateVertex P, P.blockOf z = B →
        augTheta D cert hmst (.ord (blkMinZ B)) ≤ augTheta D cert hmst (.ord z) := by
    intro B
    have hsp := ((blockStates P B).exists_min_image (fun z => augTheta D cert hmst (.ord z))
      (blockStates_nonempty P B)).choose_spec
    exact ⟨(Finset.mem_filter.mp hsp.1).2, fun z hz => hsp.2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)⟩
  have hblkMinZ_lt : ∀ B, blkHasAtt B → augTheta D cert hmst (.ord (blkMinZ B)) < ⊤ := by
    intro B ⟨z0, hz0B, hz0lt⟩; exact lt_of_le_of_lt ((hblkMinZ_spec B).2 z0 hz0B) hz0lt
  -- Extract a compressed name `a_B` for every block with finite attachment.
  have hblkName_ex : ∀ B (h : blkHasAtt B),
      ∃ (idx : Fin cert.dict.length),
        (macroEdgesWithIdx D cert hmst idx).Nonempty ∧
        0 < compressedName D cert hmst idx ∧
        ∀ th : ℝ, augTheta D cert hmst (.ord (blkMinZ B)) = (th : WithTop ℝ) →
          compressedName D cert hmst idx ≤ th ∧ th < F * compressedName D cert hmst idx := by
    intro B h
    obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B h))
    obtain ⟨e, hm, hle, hlt⟩ := exists_compressedName_for_augTheta D cert hmst hth.symm
    refine ⟨outerMacroDictIdx D cert hmst e hm, ⟨e, by simp [macroEdgesWithIdx, hm]⟩,
      (outerMacroName_bounds D cert hmst e hm).1, fun th' hth' => ?_⟩
    have heq : th' = th := WithTop.coe_injective (hth'.symm.trans hth.symm)
    subst heq; exact ⟨hle, hlt⟩
  let blkName : Fin P.numBlocks → ℝ := fun B =>
    if h : blkHasAtt B then compressedName D cert hmst (hblkName_ex B h).choose else 0
  have hblkName_spec : ∀ B (h : blkHasAtt B),
      (∃ idx : Fin cert.dict.length, (macroEdgesWithIdx D cert hmst idx).Nonempty ∧
        compressedName D cert hmst idx = blkName B) ∧
      0 < blkName B ∧
      ∀ th : ℝ, augTheta D cert hmst (.ord (blkMinZ B)) = (th : WithTop ℝ) →
        blkName B ≤ th ∧ th < F * blkName B := by
    intro B h
    dsimp only [blkName]; rw [dif_pos h]
    have hsp := (hblkName_ex B h).choose_spec
    exact ⟨⟨(hblkName_ex B h).choose, hsp.1, rfl⟩, hsp.2.1, hsp.2.2⟩
  let blkAligned : Fin P.numBlocks → Prop := fun B =>
    2 ≤ blockSize P B ∧ blkHasAtt B ∧ blkName B ≤ F ^ 2 * outerBlockScale D cert hmst B
  -- Collect all positive support intervals for the global doubling grid:
  -- 1. `[w(e), w(e)]` for every corridor cut edge `e ∈ D.cutEdges`.
  let corrIntervals : List (ℝ × ℝ) :=
    D.cutEdges.toList.map fun e => (G.w e, G.w e)
  -- 2. `[compressedName idx, F * compressedName idx]` for every used macro dictionary index `idx`.
  let nameIntervals : List (ℝ × ℝ) :=
    ((List.finRange cert.dict.length).filter fun idx =>
      decide (macroEdgesWithIdx D cert hmst idx).Nonempty).map fun idx =>
        (compressedName D cert hmst idx, F * compressedName D cert hmst idx)
  -- 3. `[min (blkName B) (outerBlockScale B), F^3 * blkName B]` for every aligned block `B`.
  let alignedIntervals : List (ℝ × ℝ) :=
    ((List.finRange P.numBlocks).filter fun B => decide (blkAligned B)).map fun B =>
      (min (blkName B) (outerBlockScale D cert hmst B), F ^ 3 * blkName B)
  let allIntervals : List (ℝ × ℝ) := corrIntervals ++ nameIntervals ++ alignedIntervals
  have hall_pos : ∀ p ∈ allIntervals, 0 < p.1 ∧ p.1 ≤ p.2 := by
    intro p hp
    simp only [allIntervals, List.mem_append] at hp
    rcases hp with (h1 | h2) | h3
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h1
      exact ⟨G.w_pos e, le_refl _⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h2
      have hne : (macroEdgesWithIdx D cert hmst idx).Nonempty := by
        simpa [List.mem_filter] using hidx
      obtain ⟨e, he⟩ := hne
      obtain ⟨hm, heidx⟩ := (Finset.mem_filter.mp he).2
      have hpos : 0 < compressedName D cert hmst idx := by
        rw [← heidx]; exact (outerMacroName_bounds D cert hmst e hm).1
      exact ⟨hpos, by nlinarith⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h3
      have hal : blkAligned B := by simpa [List.mem_filter] using hB
      have ha_pos : 0 < blkName B := (hblkName_spec B hal.2.1).2.1
      have hs_pos : 0 < outerBlockScale D cert hmst B := outerBlockScale_pos D cert hmst hal.1
      have hF3 : (1 : ℝ) ≤ F ^ 3 := one_le_pow₀ (by linarith)
      exact ⟨lt_min ha_pos hs_pos, (min_le_left _ _).trans (by nlinarith)⟩
  let globBuild := buildMergedDoublingGrid allIntervals hall_pos
  let globGrid := globBuild.1
  have hglob_cov := globBuild.2
  -- Cutoff `t_B`: grid floor of `s_B` in `globGrid` when aligned, `s_B` otherwise.
  have haligned_s_cov : ∀ B, blkAligned B →
      ∃ k : Fin globGrid.len,
        globGrid.base k ≤ outerBlockScale D cert hmst B ∧
        outerBlockScale D cert hmst B < 2 * globGrid.base k := by
    intro B hal
    have hmem : (min (blkName B) (outerBlockScale D cert hmst B), F ^ 3 * blkName B) ∈ allIntervals := by
      simp only [allIntervals, List.mem_append]; right
      exact List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨List.mem_finRange B, decide_eq_true hal⟩, rfl⟩
    obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B hal.2.1))
    obtain ⟨_, hth_lt⟩ := (hblkName_spec B hal.2.1).2.2 th hth.symm
    obtain ⟨hb0, hb0_eq⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt
      ((outer_bottleneck D cert hmst (.ord (blkMinZ B))).1.mpr (by rw [← hth]; exact WithTop.coe_lt_top th)))
    have hr_le_th : D.r (P.statePhys (blkMinZ B)) ≤ th :=
      ((outer_bottleneck D cert hmst (.ord (blkMinZ B))).2 hb0 th hb0_eq.symm hth.symm).1
    have hs_le_th : outerBlockScale D cert hmst B ≤ th :=
      (outerBlockScale_le D cert hmst (hblkMinZ_spec B).1).trans hr_le_th
    have ha_pos : 0 < blkName B := (hblkName_spec B hal.2.1).2.1
    have hF12 : F ≤ F ^ 2 := by nlinarith
    have hF13 : F ≤ F ^ 3 := by nlinarith
    exact hglob_cov _ hmem (outerBlockScale D cert hmst B) (min_le_right _ _) (by nlinarith)
  let blkCutoff : Fin P.numBlocks → ℝ := fun B =>
    if h : blkAligned B then globGrid.base (haligned_s_cov B h).choose
    else outerBlockScale D cert hmst B
  -- Local steps covering `4 * 16^2 * D.h * s_B < 2^localSteps * t_B` (since `s_B < 2 * t_B`, need `8 * 16^2 * D.h < 2^localSteps`).
  let localSteps : ℕ := Nat.clog 2 (8 * 16 ^ 2 * D.h + 1)
  have hlocalSteps : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) < (2 : ℝ) ^ localSteps := by
    have h1 : 8 * 16 ^ 2 * D.h + 1 ≤ 2 ^ localSteps := Nat.le_pow_clog (by norm_num) _
    have h2 : ((8 * 16 ^ 2 * D.h + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ localSteps := by exact_mod_cast h1
    push_cast at h2; linarith
  let sepUpper : Fin P.numBlocks → ℕ → ℝ := fun B r =>
    if blkHasAtt B then min ((2 : ℝ) ^ (r + 1) * blkCutoff B) (blkName B / 2)
    else (2 : ℝ) ^ (r + 1) * blkCutoff B
  refine
    { globGrid := globGrid
      blkHasAtt := blkHasAtt
      blkAligned := blkAligned
      blkCutoff := blkCutoff
      localSteps := localSteps
      sepUpper := sepUpper
      blkHasAtt_iff := fun _ => Iff.rfl
      blkAligned_ns := fun _ h => h.1
      blkAligned_hasAtt := fun _ h => h.2.1
      blkCutoff_le_scale := fun B => by
        dsimp only [blkCutoff]; split_ifs with h
        · exact (haligned_s_cov B h).choose_spec.1
        · exact le_refl _
      blkCutoff_half_lt := fun B hns => by
        dsimp only [blkCutoff]; split_ifs with h
        · have := (haligned_s_cov B h).choose_spec.2; linarith
        · linarith [outerBlockScale_pos D cert hmst hns]
      blkCutoff_pos := fun B hns => by
        dsimp only [blkCutoff]; split_ifs with h
        · exact globGrid.base_pos _
        · exact outerBlockScale_pos D cert hmst hns
      blkCutoff_notAligned := fun B h => by dsimp only [blkCutoff]; rw [dif_neg h]
      blkCutoff_aligned := fun B h => ⟨(haligned_s_cov B h).choose, by dsimp only [blkCutoff]; rw [dif_pos h],
        (haligned_s_cov B h).choose_spec.2⟩
      glob_covers_corridor := fun e he => by
        have hmem : (G.w e, G.w e) ∈ allIntervals := by
          simp only [allIntervals, List.mem_append]; left; left
          exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩
        exact hglob_cov _ hmem (G.w e) (le_refl _) (le_refl _)
      glob_covers_theta := fun z th hth => by
        obtain ⟨e, hm, hle, hlt⟩ := exists_compressedName_for_augTheta D cert hmst hth
        let idx := outerMacroDictIdx D cert hmst e hm
        have hne : (macroEdgesWithIdx D cert hmst idx).Nonempty := ⟨e, by simp [macroEdgesWithIdx, idx, hm]⟩
        have hmem : (compressedName D cert hmst idx, F * compressedName D cert hmst idx) ∈ allIntervals := by
          simp only [allIntervals, List.mem_append]; left; right
          exact List.mem_map.mpr ⟨idx, List.mem_filter.mpr ⟨List.mem_finRange idx, decide_eq_true hne⟩, rfl⟩
        exact hglob_cov _ hmem th hle (le_of_lt hlt)
      glob_covers_aligned_edge := fun B hal e he_ge => by
        have hmem : (min (blkName B) (outerBlockScale D cert hmst B), F ^ 3 * blkName B) ∈ allIntervals := by
          simp only [allIntervals, List.mem_append]; right
          exact List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨List.mem_finRange B, decide_eq_true hal⟩, rfl⟩
        have hw_le : (blockMultigraph P B).w e ≤ 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B :=
          outer_blockMultigraph_edge_le D cert hmst B e
        obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B hal.2.1))
        obtain ⟨_, hth_lt⟩ := (hblkName_spec B hal.2.1).2.2 th hth.symm
        obtain ⟨hb0, hb0_eq⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt
          ((outer_bottleneck D cert hmst (.ord (blkMinZ B))).1.mpr (by rw [← hth]; exact WithTop.coe_lt_top th)))
        have hr_le_th : D.r (P.statePhys (blkMinZ B)) ≤ th :=
          ((outer_bottleneck D cert hmst (.ord (blkMinZ B))).2 hb0 th hb0_eq.symm hth.symm).1
        have hs_le_th : outerBlockScale D cert hmst B ≤ th :=
          (outerBlockScale_le D cert hmst (hblkMinZ_spec B).1).trans hr_le_th
        have hrat : 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) < F := by linarith [outer_edge_ratio_lt_F D cert]
        have ha_pos : 0 < blkName B := (hblkName_spec B hal.2.1).2.1
        have hs_pos : 0 < outerBlockScale D cert hmst B := outerBlockScale_pos D cert hmst hal.1
        have hw_upper : (blockMultigraph P B).w e ≤ F ^ 3 * blkName B := by
          have h1 : 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B ≤ F * (F * blkName B) := by
            have hlt1 : outerBlockScale D cert hmst B ≤ F * blkName B := le_of_lt (lt_of_le_of_lt hs_le_th hth_lt)
            nlinarith
          have h2 : F * (F * blkName B) ≤ F ^ 3 * blkName B := by
            have : F ^ 2 ≤ F ^ 3 := by nlinarith
            nlinarith
          linarith
        -- Either `w e ≥ min (blkName B) s_B`, or `t_B ≤ w e < min (blkName B) s_B ≤ s_B < 2 * t_B`!
        by_cases hge_min : min (blkName B) (outerBlockScale D cert hmst B) ≤ (blockMultigraph P B).w e
        · exact hglob_cov _ hmem _ hge_min hw_upper
        · push Not at hge_min
          refine ⟨(haligned_s_cov B hal).choose, ?_, ?_⟩
          · dsimp only [blkCutoff] at he_ge; rw [dif_pos hal] at he_ge; exact he_ge
          · exact lt_trans (lt_of_lt_of_le hge_min (min_le_right _ _)) (haligned_s_cov B hal).choose_spec.2
      localSteps_cov := fun B hns e => by
        have hw := outer_blockMultigraph_edge_le D cert hmst B e
        have ht : outerBlockScale D cert hmst B < 2 * blkCutoff B := by
          dsimp only [blkCutoff]; split_ifs with h
          · exact (haligned_s_cov B h).choose_spec.2
          · linarith [outerBlockScale_pos D cert hmst hns]
        have htpos : 0 < blkCutoff B := by
          dsimp only [blkCutoff]; split_ifs with h
          · exact globGrid.base_pos _
          · exact outerBlockScale_pos D cert hmst hns
        have h1 : 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B <
            8 * (16 : ℝ) ^ 2 * (D.h : ℝ) * blkCutoff B := by
          have hc : (0 : ℝ) < 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) := by
            have : 1 ≤ D.h := by unfold OwnerDecomp.h; omega
            positivity
          nlinarith
        have h2 : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) * blkCutoff B < (2 : ℝ) ^ localSteps * blkCutoff B :=
          mul_lt_mul_of_pos_right hlocalSteps htpos
        linarith
      sepUpper_le_double := fun B r => by
        dsimp only [sepUpper]; split_ifs
        · exact min_le_left _ _
        · exact le_refl _
      sepUpper_mono := fun B {r1 r2} hr => by
        have ht_nn : 0 ≤ blkCutoff B := by
          dsimp only [blkCutoff]; split_ifs with h
          · exact le_of_lt (globGrid.base_pos _)
          · obtain ⟨z, _, hrz⟩ := outerBlockScale_attained D cert hmst B
            rw [← hrz]; exact D.r_nonneg _
        have hpow : (2 : ℝ) ^ (r1 + 1) ≤ (2 : ℝ) ^ (r2 + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hmul : (2 : ℝ) ^ (r1 + 1) * blkCutoff B ≤ (2 : ℝ) ^ (r2 + 1) * blkCutoff B :=
          mul_le_mul_of_nonneg_right hpow ht_nn
        dsimp only [sepUpper]; split_ifs
        · exact min_le_min_right _ hmul
        · exact hmul
      unaligned_spec := fun B hns hnotAl hAtt => by
        have hlt_s : F ^ 2 * outerBlockScale D cert hmst B < blkName B := by
          by_contra hge; push Not at hge; exact hnotAl ⟨hns, hAtt, hge⟩
        obtain ⟨thU, hthU⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B hAtt))
        obtain ⟨⟨idx, hne_idx, hidx_eq⟩, ha_pos, hth_bnds⟩ := hblkName_spec B hAtt
        obtain ⟨ha_le_th, hth_lt_Fa⟩ := hth_bnds thU hthU.symm
        have hs_pos := outerBlockScale_pos D cert hmst hns
        have hrat := outer_edge_ratio_lt_F D cert
        have hedge_lt : ∀ x y : StateVertex P, P.blockOf x = B →
            ∀ i : Fin (outerPrunedGraph D cert hmst).m,
            P.HasArc x y (.intrastate i) →
            (outerPrunedGraph D cert hmst).w i < blkName B / 2 := by
          intro x y hxB i harc
          have hw := outer_block_intrastate_edge_le D cert hmst hxB harc
          have h1 : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B < F ^ 2 * outerBlockScale D cert hmst B := by
            have hF_sq : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) < F ^ 2 := by nlinarith
            exact mul_lt_mul_of_pos_right hF_sq hs_pos
          linarith
        have hbm_lt : ∀ e : Fin (blockMultigraph P B).m,
            (blockMultigraph P B).w e < blkName B / 2 := by
          intro e
          have hw := outer_blockMultigraph_edge_le D cert hmst B e
          have h1 : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) * outerBlockScale D cert hmst B < F ^ 2 * outerBlockScale D cert hmst B := by
            have hF_sq : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) < F ^ 2 := by nlinarith
            exact mul_lt_mul_of_pos_right hF_sq hs_pos
          linarith
        have hth_const : ∀ z : StateVertex P, P.blockOf z = B →
            augTheta D cert hmst (.ord z) = (thU : WithTop ℝ) :=
          outer_unaligned_theta_const D cert hmst (by linarith)
            ⟨blkMinZ B, (hblkMinZ_spec B).1, hthU.symm⟩
            (fun z hz => by rw [hthU]; exact (hblkMinZ_spec B).2 z hz)
            (fun x y hxB i harc => le_of_lt (lt_of_lt_of_le (hedge_lt x y hxB i harc) (by linarith)))
        have hmem_name : (compressedName D cert hmst idx, F * compressedName D cert hmst idx) ∈ allIntervals := by
          simp only [allIntervals, List.mem_append]; left; right
          exact List.mem_map.mpr ⟨idx, List.mem_filter.mpr ⟨List.mem_finRange idx, decide_eq_true hne_idx⟩, rfl⟩
        obtain ⟨kStar, hk1, hk2⟩ := hglob_cov _ hmem_name thU (by rw [hidx_eq]; exact ha_le_th)
          (by rw [hidx_eq]; exact le_of_lt hth_lt_Fa)
        refine ⟨thU, blkName B, kStar, ha_pos, ha_le_th, by nlinarith, hth_const, hbm_lt,
          fun r => by dsimp only [sepUpper]; rw [if_pos hAtt], hk1, hk2, ?_⟩
        -- Since `thU < 2 * base kStar` and `blkName B ≤ thU`, `blkName B / 2 < base kStar`!
        linarith
      noAtt_sepUpper := fun B hno r => by dsimp only [sepUpper]; rw [if_neg hno] }

end OuterGridContext

end SSSP.Outer
