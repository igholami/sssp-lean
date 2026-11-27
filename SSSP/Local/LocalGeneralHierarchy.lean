import SSSP.Local.LocalGeneralGrid

/-! # General branch of Algorithm 3: the general local hierarchy. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams

section GeneralBranch

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

set_option maxHeartbeats 2000000 in
/-- **General-Branch Ordered Hierarchy (`N > 2 * (L N)^4`)** via `buildLaminarHierarchyWithRoot`. -/
noncomputable def generalLocalHierarchyWithRoot (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    { H : OrderedHierarchy (localStateGraph G T D) //
      H.c0 = 2 ∧ ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r } := by
  classical
  let P := localRadialParams G T D
  let DS := localStateGraph G T D
  let eqv := localStateEquiv G T D
  let ctx := mkGeneralGridCtx G T hmst hN D
  let sccLe : ℝ → Fin DS.N → Finset (Fin DS.N) := fun W u =>
    Finset.univ.filter fun v => StateDirSCC DS (fun i => DS.len i ≤ W) u v
  let sccLt : ℝ → Fin DS.N → Finset (Fin DS.N) := fun W u =>
    Finset.univ.filter fun v => StateDirSCC DS (fun i => DS.len i < W) u v
  let sccAll : Fin DS.N → Finset (Fin DS.N) := fun u =>
    Finset.univ.filter fun v => StateDirSCC DS (fun _ => True) u v
  let isSepBlk : Fin P.numBlocks → Prop := fun B => 2 ≤ blockSize P B ∧ ¬ ctx.blkAligned B
  let type1Cl : Finset (Finset (Fin DS.N)) :=
    (Finset.univ : Finset (Fin (localRadialParams G T D).numBlocks)).biUnion fun B =>
      if 2 ≤ blockSize (localRadialParams G T D) B then
        ((blockMST (localRadialParams G T D) B).edges.filter fun e =>
          (blockMultigraph (localRadialParams G T D) B).w e < ctx.blkCutoff B).biUnion fun e =>
          let w := (blockMultigraph (localRadialParams G T D) B).w e
          ((blockStates (localRadialParams G T D) B).image fun z => sccLe w (eqv z)).filter fun C =>
            ∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => DS.len i < w) u v
      else ∅
  let type2Cl : Finset (Finset (Fin DS.N)) :=
    (Finset.univ : Finset (Fin P.numBlocks)).biUnion fun B =>
      if isSepBlk B then
        (Finset.range ctx.localSteps).biUnion fun r =>
          let h0 := (2 : ℝ) ^ r * blockScale G T D B
          let u0 := ctx.sepUpper B r
          if h0 < u0 then
            ((blockStates P B).image fun z => sccLt u0 (eqv z)).filter fun C =>
              ∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => DS.len i < h0) u v
          else ∅
      else ∅
  let type3Cl : Finset (Finset (Fin DS.N)) :=
    (Finset.univ : Finset (Fin ctx.globGrid.len)).biUnion fun k =>
      let h0 := ctx.globGrid.base k
      let u0 := 2 * h0
      ((Finset.univ : Finset (Fin DS.N)).image fun u => sccLt u0 u).filter fun C =>
        (∃ u ∈ C, IsGlobActive G T hmst hN D ctx u0 (eqv.symm u)) ∧
        (∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => DS.len i < h0) u v)
  let leafCl : Finset (Finset (Fin DS.N)) := Finset.univ.image fun u : Fin DS.N => ({u} : Finset (Fin DS.N))
  let nonLeafCl : Finset (Finset (Fin DS.N)) := type1Cl ∪ type2Cl ∪ type3Cl
  let allClusters : Finset (Finset (Fin DS.N)) := leafCl ∪ nonLeafCl
  let IsLevelCluster : Finset (Fin DS.N) → ℝ → (Fin DS.M → Prop) → Prop := fun C h P_up =>
    0 < h ∧
    (∀ i, P_up i → DS.len i ≤ 2 * h) ∧
    (∀ i, DS.len i < h → P_up i) ∧
    (∀ u ∈ C, ∀ v : Fin DS.N, v ∈ C ↔ StateDirSCC DS P_up u v) ∧
    (∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => DS.len i < h) u v)
  -- Specs of Type 1, 2, 3 clusters:
  have htype1_spec : ∀ C ∈ type1Cl,
      ∃ (B : Fin P.numBlocks) (w : ℝ),
        2 ≤ blockSize P B ∧ 0 < w ∧ w < ctx.blkCutoff B ∧
        (∀ u ∈ C, P.blockOf (eqv.symm u) = B) ∧
        IsLevelCluster C w (fun i => DS.len i ≤ w) := by
    intro C hC
    simp only [type1Cl, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
    obtain ⟨B, hC⟩ := hC; split_ifs at hC with hns
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hC
      obtain ⟨e, ⟨_, he_lt⟩, ⟨z0, hz0, rfl⟩, hsplit⟩ := hC
      have hw_pos : 0 < (blockMultigraph (localRadialParams G T D) B).w e := blockMultigraph_w_pos (localRadialParams G T D) B e
      have hz0B : P.blockOf z0 = B := (Finset.mem_filter.mp hz0).2
      refine ⟨B, (blockMultigraph (localRadialParams G T D) B).w e, hns, hw_pos, he_lt, fun u hu => ?_, hw_pos,
        fun _ hi => by linarith, fun _ hi => le_of_lt hi, fun u hu v => ?_, hsplit⟩
      · have hscc := (Finset.mem_filter.mp hu).2
        have hjoin := (localStateGraph_scc_iff_join' G T hmst D
          (leW := (· ≤ (blockMultigraph (localRadialParams G T D) B).w e)) (le_of_lt hw_pos) (fun h1 h2 => le_trans h1 h2)
          (eqv z0) u).mp hscc
        rw [Equiv.symm_apply_apply] at hjoin
        exact joinConnected_tiny_isol G T hmst hN D ctx hns (fun a ha => lt_of_le_of_lt ha he_lt) hz0B hjoin
      · have hscc0 := (Finset.mem_filter.mp hu).2
        simp only [sccLe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hv => stateDirSCC_trans (stateDirSCC_symm hscc0) hv, fun huv => stateDirSCC_trans hscc0 huv⟩
    · exact absurd hC (Finset.notMem_empty _)
  have htype2_spec : ∀ C ∈ type2Cl,
      ∃ (B : Fin P.numBlocks) (r : ℕ),
        isSepBlk B ∧ r < ctx.localSteps ∧
        (2 : ℝ) ^ r * blockScale G T D B < ctx.sepUpper B r ∧
        ctx.sepUpper B r ≤ 2 * ((2 : ℝ) ^ r * blockScale G T D B) ∧
        (∀ u ∈ C, P.blockOf (eqv.symm u) = B) ∧
        IsLevelCluster C ((2 : ℝ) ^ r * blockScale G T D B) (fun i => DS.len i < ctx.sepUpper B r) := by
    intro C hC
    simp only [type2Cl, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
    obtain ⟨B, hC⟩ := hC; split_ifs at hC with hSep
    · simp only [Finset.mem_biUnion, Finset.mem_range] at hC
      obtain ⟨r, hr, hC⟩ := hC; split_ifs at hC with hlt
      · simp only [Finset.mem_filter, Finset.mem_image] at hC
        obtain ⟨⟨z0, hz0, rfl⟩, hsplit⟩ := hC
        have hz0B : P.blockOf z0 = B := (Finset.mem_filter.mp hz0).2
        have hs_pos : 0 < blockScale G T D B := by
          rw [blockScale_eq_stateBlockScale G T D B hz0B]
          exact (stateBlockScale_bounds G T D (nonsingleton_block_pos G T D hSep.1 hz0B)).1
        have hh0_pos : 0 < (2 : ℝ) ^ r * blockScale G T D B := mul_pos (pow_pos (by norm_num) r) hs_pos
        have hu0_pos : 0 < ctx.sepUpper B r := lt_trans hh0_pos hlt
        have hu0_le : ctx.sepUpper B r ≤ 2 * ((2 : ℝ) ^ r * blockScale G T D B) := by
          have := ctx.sepUpper_le_double B r; rw [pow_succ] at this; linarith
        refine ⟨B, r, hSep, hr, hlt, hu0_le, fun u hu => ?_, hh0_pos,
          fun _ hi => le_of_lt (lt_of_lt_of_le hi hu0_le), fun _ hi => lt_trans hi hlt, fun u hu v => ?_, hsplit⟩
        · have hscc := (Finset.mem_filter.mp hu).2
          have hjoin := (localStateGraph_scc_iff_join' G T hmst D
            (leW := (· < ctx.sepUpper B r)) hu0_pos (fun h1 h2 => lt_of_le_of_lt h1 h2)
            (eqv z0) u).mp hscc
          rw [Equiv.symm_apply_apply] at hjoin
          apply joinConnected_block_isol G T D _ hz0B hjoin
          intro w hwB th hth hlt_th
          have hAtt : ctx.blkHasAtt B := (ctx.blkHasAtt_iff B).mpr ⟨w, hwB, by rw [hth]; exact WithTop.coe_lt_top _⟩
          obtain ⟨thU, σU, _, hσpos, hσle, _, hth_const, _, hsep_eq, _, _, _⟩ := ctx.unaligned_spec B hSep.1 hSep.2 hAtt
          have := WithTop.coe_injective (hth.symm.trans (hth_const w hwB))
          rw [hsep_eq r] at hlt_th; have := lt_of_lt_of_le hlt_th (min_le_right _ _); linarith
        · have hscc0 := (Finset.mem_filter.mp hu).2
          simp only [sccLt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hv => stateDirSCC_trans (stateDirSCC_symm hscc0) hv, fun huv => stateDirSCC_trans hscc0 huv⟩
      · exact absurd hC (Finset.notMem_empty _)
    · exact absurd hC (Finset.notMem_empty _)
  have htype3_spec : ∀ C ∈ type3Cl,
      ∃ k : Fin ctx.globGrid.len,
        (∃ u ∈ C, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) ∧
        IsLevelCluster C (ctx.globGrid.base k) (fun i => DS.len i < 2 * ctx.globGrid.base k) := by
    intro C hC
    simp only [type3Cl, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image] at hC
    obtain ⟨k, ⟨u0, rfl⟩, hact, hsplit⟩ := hC
    have hk_pos := ctx.globGrid.base_pos k
    refine ⟨k, hact, hk_pos, fun _ hi => le_of_lt hi, fun _ hi => by linarith, fun u hu v => ?_, hsplit⟩
    have hscc0 := (Finset.mem_filter.mp hu).2
    simp only [sccLt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv => stateDirSCC_trans (stateDirSCC_symm hscc0) hv, fun huv => stateDirSCC_trans hscc0 huv⟩
  -- Overlap ordering lemmas (1 vs 3, 2 vs 3):
  have h13_order : ∀ {C1 C3 : Finset (Fin DS.N)}, ¬ Disjoint C1 C3 →
      ∀ (B : Fin P.numBlocks) (w : ℝ), 2 ≤ blockSize P B → w < ctx.blkCutoff B →
        (∀ u ∈ C1, P.blockOf (eqv.symm u) = B) → IsLevelCluster C1 w (fun i => DS.len i ≤ w) →
        ∀ k : Fin ctx.globGrid.len,
          (∃ u ∈ C3, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) →
          IsLevelCluster C3 (ctx.globGrid.base k) (fun i => DS.len i < 2 * ctx.globGrid.base k) →
          w < ctx.globGrid.base k ∧ C1 ⊆ C3 := by
    intro C1 C3 hnd B w hns hw_lt hC1B hC1_lc k ⟨uact, huact, hact⟩ hC3_lc
    obtain ⟨u0, hu01, hu03⟩ := Finset.not_disjoint_iff.mp hnd
    have hscc_0a := (hC3_lc.2.2.2.1 u0 hu03 uact).mp huact
    have hjoin_0a := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
      (by linarith [ctx.globGrid.base_pos k]) (fun a b => lt_of_le_of_lt a b) u0 uact).mp hscc_0a
    have ⟨hcut_le, _⟩ := active_overlap_block_bound G T hmst hN D ctx hns (hC1B u0 hu01) hjoin_0a hact
    have hw_lt_k : w < ctx.globGrid.base k := lt_of_lt_of_le hw_lt hcut_le
    refine ⟨hw_lt_k, fun u hu1 => (hC3_lc.2.2.2.1 u0 hu03 u).mpr
      (stateDirSCC_mono (fun _ hi => by linarith [ctx.globGrid.base_pos k]) ((hC1_lc.2.2.2.1 u0 hu01 u).mp hu1))⟩
  have h23_order : ∀ {C2 C3 : Finset (Fin DS.N)}, ¬ Disjoint C2 C3 →
      ∀ (B : Fin P.numBlocks) (r : ℕ), isSepBlk B →
        (∀ u ∈ C2, P.blockOf (eqv.symm u) = B) →
        IsLevelCluster C2 ((2 : ℝ) ^ r * blockScale G T D B) (fun i => DS.len i < ctx.sepUpper B r) →
        ∀ k : Fin ctx.globGrid.len,
          (∃ u ∈ C3, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) →
          IsLevelCluster C3 (ctx.globGrid.base k) (fun i => DS.len i < 2 * ctx.globGrid.base k) →
          ctx.sepUpper B r < ctx.globGrid.base k ∧ C2 ⊆ C3 := by
    intro C2 C3 hnd B r hSep hC2B hC2_lc k ⟨uact, huact, hact⟩ hC3_lc
    obtain ⟨u0, hu02, hu03⟩ := Finset.not_disjoint_iff.mp hnd
    have hscc_0a := (hC3_lc.2.2.2.1 u0 hu03 uact).mp huact
    have hjoin_0a := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
      (by linarith [ctx.globGrid.base_pos k]) (fun a b => lt_of_le_of_lt a b) u0 uact).mp hscc_0a
    have ⟨_, hna⟩ := active_overlap_block_bound G T hmst hN D ctx hSep.1 (hC2B u0 hu02) hjoin_0a hact
    have hlt_k : ctx.sepUpper B r < ctx.globGrid.base k := (hna hSep.2).2 r
    refine ⟨hlt_k, fun u hu2 => (hC3_lc.2.2.2.1 u0 hu03 u).mpr
      (stateDirSCC_mono (fun _ hi => by linarith [ctx.globGrid.base_pos k]) ((hC2_lc.2.2.2.1 u0 hu02 u).mp hu2))⟩
  -- Pairwise disjointness of `type1Cl`, `type2Cl`, `type3Cl`:
  have htype_disj_12 : ∀ C, C ∈ type1Cl → C ∈ type2Cl → False := by
    intro C h1 h2
    obtain ⟨B1, w1, _, _, hw1_lt, hC1B, hlc1⟩ := htype1_spec C h1
    obtain ⟨B2, r2, hSep2, _, _, _, hC2B, hlc2⟩ := htype2_spec C h2
    obtain ⟨u0, hu0, _, _, _⟩ := hlc1.2.2.2.2
    have hBeq : B1 = B2 := (hC1B u0 hu0).symm.trans (hC2B u0 hu0)
    subst hBeq
    have hcut_eq := ctx.blkCutoff_notAligned B1 hSep2.2
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ r2 := one_le_pow₀ (by norm_num)
    have hs_pos : 0 < blockScale G T D B1 := by linarith [ctx.blkCutoff_pos B1 hSep2.1, hcut_eq]
    have hw1_lt_h2 : w1 < (2 : ℝ) ^ r2 * blockScale G T D B1 := by nlinarith
    obtain ⟨u, hu, v, hv, hnot⟩ := hlc2.2.2.2.2
    exact hnot (stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hw1_lt_h2) ((hlc1.2.2.2.1 u hu v).mp hv))
  have htype_disj_13 : ∀ C, C ∈ type1Cl → C ∈ type3Cl → False := by
    intro C h1 h3
    obtain ⟨B1, w1, hns1, _, hw1_lt, hC1B, hlc1⟩ := htype1_spec C h1
    obtain ⟨k3, hact3, hlc3⟩ := htype3_spec C h3
    obtain ⟨u0, hu0, _, _, _⟩ := hlc1.2.2.2.2
    have ⟨hw_lt_k, _⟩ := h13_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0, hu0⟩) B1 w1 hns1 hw1_lt hC1B hlc1 k3 hact3 hlc3
    obtain ⟨u, hu, v, hv, hnot⟩ := hlc3.2.2.2.2
    exact hnot (stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hw_lt_k) ((hlc1.2.2.2.1 u hu v).mp hv))
  have htype_disj_23 : ∀ C, C ∈ type2Cl → C ∈ type3Cl → False := by
    intro C h2 h3
    obtain ⟨B2, r2, hSep2, _, _, _, hC2B, hlc2⟩ := htype2_spec C h2
    obtain ⟨k3, hact3, hlc3⟩ := htype3_spec C h3
    obtain ⟨u0, hu0, _, _, _⟩ := hlc2.2.2.2.2
    have ⟨hu_lt_k, _⟩ := h23_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0, hu0⟩) B2 r2 hSep2 hC2B hlc2 k3 hact3 hlc3
    obtain ⟨u, hu, v, hv, hnot⟩ := hlc3.2.2.2.2
    exact hnot (stateDirSCC_mono (fun _ hi => lt_trans hi hu_lt_k) ((hlc2.2.2.2.1 u hu v).mp hv))
  -- Canonical height and upper predicate on `nonLeafCl`:
  let heightFn : Finset (Fin DS.N) → ℝ := fun C =>
    if h1 : C ∈ type1Cl then (htype1_spec C h1).choose_spec.choose
    else if h2 : C ∈ type2Cl then
      (2 : ℝ) ^ (htype2_spec C h2).choose_spec.choose * blockScale G T D (htype2_spec C h2).choose
    else if h3 : C ∈ type3Cl then ctx.globGrid.base (htype3_spec C h3).choose
    else 0
  let upperPred : Finset (Fin DS.N) → Fin DS.M → Prop := fun C =>
    if h1 : C ∈ type1Cl then fun i => DS.len i ≤ (htype1_spec C h1).choose_spec.choose
    else if h2 : C ∈ type2Cl then fun i => DS.len i < ctx.sepUpper (htype2_spec C h2).choose (htype2_spec C h2).choose_spec.choose
    else if h3 : C ∈ type3Cl then fun i => DS.len i < 2 * ctx.globGrid.base (htype3_spec C h3).choose
    else fun _ => False
  have hcanon_lc : ∀ C ∈ nonLeafCl, IsLevelCluster C (heightFn C) (upperPred C) := by
    intro C hC
    simp only [nonLeafCl, Finset.mem_union] at hC
    rcases hC with (h1 | h2) | h3
    · dsimp only [heightFn, upperPred]; rw [dif_pos h1, dif_pos h1]
      exact (htype1_spec C h1).choose_spec.choose_spec.2.2.2.2
    · have hn1 : C ∉ type1Cl := fun h1 => htype_disj_12 C h1 h2
      dsimp only [heightFn, upperPred]; rw [dif_neg hn1, dif_pos h2, dif_neg hn1, dif_pos h2]
      exact (htype2_spec C h2).choose_spec.choose_spec.2.2.2.2.2
    · have hn1 : C ∉ type1Cl := fun h1 => htype_disj_13 C h1 h3
      have hn2 : C ∉ type2Cl := fun h2 => htype_disj_23 C h2 h3
      dsimp only [heightFn, upperPred]
      rw [dif_neg hn1, dif_neg hn2, dif_pos h3, dif_neg hn1, dif_neg hn2, dif_pos h3]
      exact (htype3_spec C h3).choose_spec.2
  have hnonLeaf_card2 : ∀ C ∈ nonLeafCl, 2 ≤ C.card := fun C hC => by
    obtain ⟨u, hu, v, hv, hnot⟩ := (hcanon_lc C hC).2.2.2.2
    exact Finset.one_lt_card.mpr ⟨u, hu, v, hv, fun he => hnot (he ▸ stateDirSCC_refl DS _ u)⟩
  have hmem_nonLeaf_of_card2 : ∀ C ∈ allClusters, 2 ≤ C.card → C ∈ nonLeafCl := by
    intro C hC h2
    rcases Finset.mem_union.mp hC with hl | hnl
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl; simp at h2
    · exact hnl
  -- Laminarity on `nonLeafCl`:
  have hpair_compare : ∀ {A B : Finset (Fin DS.N)}, A ∈ nonLeafCl → B ∈ nonLeafCl →
      ¬ Disjoint A B → A ⊆ B ∨ B ⊆ A := by
    intro A B hA hB hnd
    obtain ⟨u0, hu0A, hu0B⟩ := Finset.not_disjoint_iff.mp hnd
    simp only [nonLeafCl, Finset.mem_union] at hA hB
    rcases hA with (hA1 | hA2) | hA3 <;> rcases hB with (hB1 | hB2) | hB3
    · obtain ⟨_, wA, _, _, _, _, hlcA⟩ := htype1_spec A hA1
      obtain ⟨_, wB, _, _, _, _, hlcB⟩ := htype1_spec B hB1
      rcases le_total wA wB with hle | hle
      · left; intro u hu; exact (hlcB.2.2.2.1 u0 hu0B u).mpr (stateDirSCC_mono (fun _ hi => hi.trans hle) ((hlcA.2.2.2.1 u0 hu0A u).mp hu))
      · right; intro u hu; exact (hlcA.2.2.2.1 u0 hu0A u).mpr (stateDirSCC_mono (fun _ hi => hi.trans hle) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
    · obtain ⟨BA, wA, _, _, hwA_lt, hABlk, hlcA⟩ := htype1_spec A hA1
      obtain ⟨BB, rB, hSepB, _, hrB_lt, _, hBBlk, hlcB⟩ := htype2_spec B hB2
      have hBeq : BA = BB := (hABlk u0 hu0A).symm.trans (hBBlk u0 hu0B); subst hBeq
      have hcut_eq := ctx.blkCutoff_notAligned BA hSepB.2
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ rB := one_le_pow₀ (by norm_num)
      have hs_pos : 0 < blockScale G T D BA := by linarith [ctx.blkCutoff_pos BA hSepB.1, hcut_eq]
      have hwA_lt_u : wA < ctx.sepUpper BA rB := by nlinarith
      left; intro u hu
      exact (hlcB.2.2.2.1 u0 hu0B u).mpr (stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hwA_lt_u) ((hlcA.2.2.2.1 u0 hu0A u).mp hu))
    · obtain ⟨BA, wA, hnsA, _, hwA_lt, hABlk, hlcA⟩ := htype1_spec A hA1
      obtain ⟨kB, hactB, hlcB⟩ := htype3_spec B hB3
      exact Or.inl (h13_order hnd BA wA hnsA hwA_lt hABlk hlcA kB hactB hlcB).2
    · obtain ⟨BA, rA, hSepA, _, hrA_lt, _, hABlk, hlcA⟩ := htype2_spec A hA2
      obtain ⟨BB, wB, _, _, hwB_lt, hBBlk, hlcB⟩ := htype1_spec B hB1
      have hBeq : BA = BB := (hABlk u0 hu0A).symm.trans (hBBlk u0 hu0B); subst hBeq
      have hcut_eq := ctx.blkCutoff_notAligned BA hSepA.2
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ rA := one_le_pow₀ (by norm_num)
      have hs_pos : 0 < blockScale G T D BA := by linarith [ctx.blkCutoff_pos BA hSepA.1, hcut_eq]
      have hwB_lt_u : wB < ctx.sepUpper BA rA := by nlinarith
      right; intro u hu
      exact (hlcA.2.2.2.1 u0 hu0A u).mpr (stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hwB_lt_u) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
    · obtain ⟨BA, rA, _, _, _, _, hABlk, hlcA⟩ := htype2_spec A hA2
      obtain ⟨BB, rB, _, _, _, _, hBBlk, hlcB⟩ := htype2_spec B hB2
      have hBeq : BA = BB := (hABlk u0 hu0A).symm.trans (hBBlk u0 hu0B); subst hBeq
      rcases le_total (ctx.sepUpper BA rA) (ctx.sepUpper BA rB) with hle | hle
      · left; intro u hu; exact (hlcB.2.2.2.1 u0 hu0B u).mpr (stateDirSCC_mono (fun _ hi => lt_of_lt_of_le hi hle) ((hlcA.2.2.2.1 u0 hu0A u).mp hu))
      · right; intro u hu; exact (hlcA.2.2.2.1 u0 hu0A u).mpr (stateDirSCC_mono (fun _ hi => lt_of_lt_of_le hi hle) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
    · obtain ⟨BA, rA, hSepA, _, _, _, hABlk, hlcA⟩ := htype2_spec A hA2
      obtain ⟨kB, hactB, hlcB⟩ := htype3_spec B hB3
      exact Or.inl (h23_order hnd BA rA hSepA hABlk hlcA kB hactB hlcB).2
    · obtain ⟨kA, hactA, hlcA⟩ := htype3_spec A hA3
      obtain ⟨BB, wB, hnsB, _, hwB_lt, hBBlk, hlcB⟩ := htype1_spec B hB1
      exact Or.inr (h13_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩) BB wB hnsB hwB_lt hBBlk hlcB kA hactA hlcA).2
    · obtain ⟨kA, hactA, hlcA⟩ := htype3_spec A hA3
      obtain ⟨BB, rB, hSepB, _, _, _, hBBlk, hlcB⟩ := htype2_spec B hB2
      exact Or.inr (h23_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩) BB rB hSepB hBBlk hlcB kA hactA hlcA).2
    · obtain ⟨kA, _, hlcA⟩ := htype3_spec A hA3
      obtain ⟨kB, _, hlcB⟩ := htype3_spec B hB3
      rcases le_total (ctx.globGrid.base kA) (ctx.globGrid.base kB) with hle | hle
      · left; intro u hu; exact (hlcB.2.2.2.1 u0 hu0B u).mpr (stateDirSCC_mono (fun _ hi => lt_of_lt_of_le hi (by linarith)) ((hlcA.2.2.2.1 u0 hu0A u).mp hu))
      · right; intro u hu; exact (hlcA.2.2.2.1 u0 hu0A u).mpr (stateDirSCC_mono (fun _ hi => lt_of_lt_of_le hi (by linarith)) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
  -- Strict-subset separation (`A ⊂ B → heightFn A < heightFn B ∧ upperPred A → < heightFn B`):
  have hssub_sep : ∀ {A B : Finset (Fin DS.N)}, A ∈ nonLeafCl → B ∈ nonLeafCl → A ⊂ B →
      heightFn A < heightFn B ∧ ∀ i, upperPred A i → DS.len i < heightFn B := by
    intro A B hA hB hAB
    have hlcA := hcanon_lc A hA
    have hlcB := hcanon_lc B hB
    obtain ⟨u0, hu0A, _, _, _⟩ := hlcA.2.2.2.2
    have hu0B : u0 ∈ B := hAB.1 hu0A
    have hnd : ¬ Disjoint A B := Finset.not_disjoint_iff.mpr ⟨u0, hu0A, hu0B⟩
    simp only [nonLeafCl, Finset.mem_union] at hA hB
    rcases hA with (hA1 | hA2) | hA3 <;> rcases hB with (hB1 | hB2) | hB3
    · have hA_eq : heightFn A = (htype1_spec A hA1).choose_spec.choose := by simp [heightFn, hA1]
      have hB_eq : heightFn B = (htype1_spec B hB1).choose_spec.choose := by simp [heightFn, hB1]
      have hPA_eq : upperPred A = fun i => DS.len i ≤ heightFn A := by simp [upperPred, hA_eq, hA1]
      have hlt : heightFn A < heightFn B := by
        by_contra hge; push Not at hge
        have hBA : B ⊆ A := fun u hu => (hlcA.2.2.2.1 u0 hu0A u).mpr
          (stateDirSCC_mono (fun i hi => by
            have : DS.len i ≤ heightFn B := by simpa [upperPred, hB_eq, hB1] using hi
            rw [hPA_eq]; linarith) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
        exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
      exact ⟨hlt, fun i hi => by rw [hPA_eq] at hi; exact lt_of_le_of_lt hi hlt⟩
    · have hA_eq : heightFn A = (htype1_spec A hA1).choose_spec.choose := by simp [heightFn, hA1]
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_12 B h hB2
      have hB_eq : heightFn B = (2 : ℝ) ^ (htype2_spec B hB2).choose_spec.choose *
          blockScale G T D (htype2_spec B hB2).choose := by simp [heightFn, hnB1, hB2]
      have hPA_eq : upperPred A = fun i => DS.len i ≤ heightFn A := by simp [upperPred, hA_eq, hA1]
      have hspA := (htype1_spec A hA1).choose_spec.choose_spec
      have hspB := (htype2_spec B hB2).choose_spec.choose_spec
      have hBeq : (htype1_spec A hA1).choose = (htype2_spec B hB2).choose :=
        (hspA.2.2.2.1 u0 hu0A).symm.trans (hspB.2.2.2.2.1 u0 hu0B)
      have hcut_eq := ctx.blkCutoff_notAligned (htype2_spec B hB2).choose hspB.1.2
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (htype2_spec B hB2).choose_spec.choose := one_le_pow₀ (by norm_num)
      have hs_pos : 0 < blockScale G T D (htype2_spec B hB2).choose := by
        linarith [ctx.blkCutoff_pos _ hspB.1.1, hcut_eq]
      have hlt : heightFn A < heightFn B := by
        rw [hA_eq, hB_eq]
        have h1 : (htype1_spec A hA1).choose_spec.choose < ctx.blkCutoff (htype1_spec A hA1).choose := hspA.2.2.1
        have hcut_eq2 : ctx.blkCutoff (htype1_spec A hA1).choose = blockScale G T D (htype2_spec B hB2).choose := by
          rw [hBeq, hcut_eq]
        nlinarith
      exact ⟨hlt, fun i hi => by rw [hPA_eq] at hi; exact lt_of_le_of_lt hi hlt⟩
    · have hA_eq : heightFn A = (htype1_spec A hA1).choose_spec.choose := by simp [heightFn, hA1]
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_13 B h hB3
      have hnB2 : B ∉ type2Cl := fun h => htype_disj_23 B h hB3
      have hB_eq : heightFn B = ctx.globGrid.base (htype3_spec B hB3).choose := by simp [heightFn, hnB1, hnB2, hB3]
      have hPA_eq : upperPred A = fun i => DS.len i ≤ heightFn A := by simp [upperPred, hA_eq, hA1]
      have hspA := (htype1_spec A hA1).choose_spec.choose_spec
      have hspB := (htype3_spec B hB3).choose_spec
      have ⟨hlt, _⟩ := h13_order hnd _ _ hspA.1 hspA.2.2.1 hspA.2.2.2.1 hspA.2.2.2.2 _ hspB.1 hspB.2
      rw [← hA_eq, ← hB_eq] at hlt
      exact ⟨hlt, fun i hi => by rw [hPA_eq] at hi; exact lt_of_le_of_lt hi hlt⟩
    · exfalso
      have hnA1 : A ∉ type1Cl := fun h => htype_disj_12 A h hA2
      have hspA := (htype2_spec A hA2).choose_spec.choose_spec
      have hspB := (htype1_spec B hB1).choose_spec.choose_spec
      have hBeq : (htype2_spec A hA2).choose = (htype1_spec B hB1).choose :=
        (hspA.2.2.2.2.1 u0 hu0A).symm.trans (hspB.2.2.2.1 u0 hu0B)
      have hcut_eq := ctx.blkCutoff_notAligned (htype2_spec A hA2).choose hspA.1.2
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (htype2_spec A hA2).choose_spec.choose := one_le_pow₀ (by norm_num)
      have hs_pos : 0 < blockScale G T D (htype2_spec A hA2).choose := by
        linarith [ctx.blkCutoff_pos _ hspA.1.1, hcut_eq]
      have hwB_lt : (htype1_spec B hB1).choose_spec.choose <
          ctx.sepUpper (htype2_spec A hA2).choose (htype2_spec A hA2).choose_spec.choose := by
        have h1 : (htype1_spec B hB1).choose_spec.choose < ctx.blkCutoff (htype1_spec B hB1).choose := hspB.2.2.1
        have hcut_eq2 : ctx.blkCutoff (htype1_spec B hB1).choose = blockScale G T D (htype2_spec A hA2).choose := by
          rw [← hBeq, hcut_eq]
        nlinarith [hspA.2.2.1]
      have hBA : B ⊆ A := fun u hu => (hlcA.2.2.2.1 u0 hu0A u).mpr
        (stateDirSCC_mono (fun i hi => by
          have : DS.len i ≤ (htype1_spec B hB1).choose_spec.choose := by simpa [upperPred, hB1] using hi
          simpa [upperPred, hnA1, hA2] using lt_of_le_of_lt this hwB_lt) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
      exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
    · have hnA1 : A ∉ type1Cl := fun h => htype_disj_12 A h hA2
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_12 B h hB2
      set BA := (htype2_spec A hA2).choose
      set rA := (htype2_spec A hA2).choose_spec.choose
      set BB := (htype2_spec B hB2).choose
      set rB := (htype2_spec B hB2).choose_spec.choose
      have hspA := (htype2_spec A hA2).choose_spec.choose_spec
      have hspB := (htype2_spec B hB2).choose_spec.choose_spec
      have hBeq : BA = BB := (hspA.2.2.2.2.1 u0 hu0A).symm.trans (hspB.2.2.2.2.1 u0 hu0B)
      have hrA_lt_rB : rA < rB := by
        by_contra hge; push Not at hge
        have hsep_le : ctx.sepUpper BB rB ≤ ctx.sepUpper BA rA := by
          rw [← hBeq]; exact ctx.sepUpper_mono BA hge
        have hBA : B ⊆ A := fun u hu => (hlcA.2.2.2.1 u0 hu0A u).mpr
          (stateDirSCC_mono (fun i hi => by
            have h1 : DS.len i < ctx.sepUpper BB rB := by simpa [upperPred, hnB1, hB2, BB, rB] using hi
            simpa [upperPred, hnA1, hA2, BA, rA] using lt_of_lt_of_le h1 hsep_le) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
        exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
      have hs_pos : 0 < blockScale G T D BA := by
        have hcut_eq := ctx.blkCutoff_notAligned BA hspA.1.2
        linarith [ctx.blkCutoff_pos BA hspA.1.1, hcut_eq]
      have huA_le_hB : ctx.sepUpper BA rA ≤ (2 : ℝ) ^ rB * blockScale G T D BB := by
        rw [← hBeq]
        have hpow : (2 : ℝ) ^ (rA + 1) ≤ (2 : ℝ) ^ rB := pow_le_pow_right₀ (by norm_num) (by omega)
        exact (ctx.sepUpper_le_double BA rA).trans (mul_le_mul_of_nonneg_right hpow (le_of_lt hs_pos))
      have hA_eq : heightFn A = (2 : ℝ) ^ rA * blockScale G T D BA := by simp [heightFn, hnA1, hA2, BA, rA]
      have hB_eq : heightFn B = (2 : ℝ) ^ rB * blockScale G T D BB := by simp [heightFn, hnB1, hB2, BB, rB]
      refine ⟨by rw [hA_eq, hB_eq]; exact lt_of_lt_of_le hspA.2.2.1 huA_le_hB, fun i hi => ?_⟩
      have h1 : DS.len i < ctx.sepUpper BA rA := by simpa [upperPred, hnA1, hA2, BA, rA] using hi
      rw [hB_eq]; exact lt_of_lt_of_le h1 huA_le_hB
    · have hnA1 : A ∉ type1Cl := fun h => htype_disj_12 A h hA2
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_13 B h hB3
      have hnB2 : B ∉ type2Cl := fun h => htype_disj_23 B h hB3
      have hspA := (htype2_spec A hA2).choose_spec.choose_spec
      have hspB := (htype3_spec B hB3).choose_spec
      have ⟨hu_lt_k, _⟩ := h23_order hnd _ _ hspA.1 hspA.2.2.2.2.1 hspA.2.2.2.2.2 _ hspB.1 hspB.2
      have hA_eq : heightFn A = (2 : ℝ) ^ (htype2_spec A hA2).choose_spec.choose *
          blockScale G T D (htype2_spec A hA2).choose := by simp [heightFn, hnA1, hA2]
      have hB_eq : heightFn B = ctx.globGrid.base (htype3_spec B hB3).choose := by simp [heightFn, hnB1, hnB2, hB3]
      refine ⟨by rw [hA_eq, hB_eq]; exact lt_trans hspA.2.2.1 hu_lt_k, fun i hi => ?_⟩
      have h1 : DS.len i < ctx.sepUpper (htype2_spec A hA2).choose (htype2_spec A hA2).choose_spec.choose := by
        simpa [upperPred, hnA1, hA2] using hi
      rw [hB_eq]; exact lt_trans h1 hu_lt_k
    · exfalso
      have hspA := (htype3_spec A hA3).choose_spec
      have hspB := (htype1_spec B hB1).choose_spec.choose_spec
      have hBA := (h13_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩)
        _ _ hspB.1 hspB.2.2.1 hspB.2.2.2.1 hspB.2.2.2.2 _ hspA.1 hspA.2).2
      exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
    · exfalso
      have hspA := (htype3_spec A hA3).choose_spec
      have hspB := (htype2_spec B hB2).choose_spec.choose_spec
      have hBA := (h23_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩)
        _ _ hspB.1 hspB.2.2.2.2.1 hspB.2.2.2.2.2 _ hspA.1 hspA.2).2
      exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
    · have hnA1 : A ∉ type1Cl := fun h => htype_disj_13 A h hA3
      have hnA2 : A ∉ type2Cl := fun h => htype_disj_23 A h hA3
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_13 B h hB3
      have hnB2 : B ∉ type2Cl := fun h => htype_disj_23 B h hB3
      set kA := (htype3_spec A hA3).choose
      set kB := (htype3_spec B hB3).choose
      have hk_lt : kA.val < kB.val := by
        by_contra hge; push Not at hge
        have hbase : ctx.globGrid.base kB ≤ ctx.globGrid.base kA := by
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [show kB = kA from Fin.ext heq]
          · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos kB]
        have hBA : B ⊆ A := fun u hu => (hlcA.2.2.2.1 u0 hu0A u).mpr
          (stateDirSCC_mono (fun i hi => by
            have h1 : DS.len i < 2 * ctx.globGrid.base kB := by simpa [upperPred, hnB1, hnB2, hB3, kB] using hi
            simpa [upperPred, hnA1, hnA2, hA3, kA] using lt_of_lt_of_le h1 (by linarith))
            ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
        exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
      have hstep := ctx.globGrid.base_strictMono hk_lt
      have hA_eq : heightFn A = ctx.globGrid.base kA := by simp [heightFn, hnA1, hnA2, hA3, kA]
      have hB_eq : heightFn B = ctx.globGrid.base kB := by simp [heightFn, hnB1, hnB2, hB3, kB]
      refine ⟨by rw [hA_eq, hB_eq]; linarith [ctx.globGrid.base_pos kA], fun i hi => ?_⟩
      have h1 : DS.len i < 2 * ctx.globGrid.base kA := by simpa [upperPred, hnA1, hnA2, hA3, kA] using hi
      rw [hB_eq]; exact lt_of_lt_of_le h1 hstep
  -- Completeness: every `sccLt (heightFn C) u0` (`u0 ∈ C ∈ nonLeafCl`) and every `sccAll u0` is in `allClusters`!
  have hcomplete : ∀ (M : Finset (Fin DS.N)) (u0 : Fin DS.N) (hu0 : u0 ∈ M),
      ((∃ C ∈ nonLeafCl, M = sccLt (heightFn C) u0 ∧ u0 ∈ C) ∨ M = sccAll u0) →
      M ∈ allClusters := by
    intro M u0 hu0 hM_kind
    let cands : Finset (Finset (Fin DS.N)) := allClusters.filter fun K => u0 ∈ K ∧ K ⊆ M
    have hcands_ne : cands.Nonempty :=
      ⟨{u0}, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, rfl⟩),
        Finset.mem_singleton_self u0, Finset.singleton_subset_iff.mpr hu0⟩⟩
    obtain ⟨Kmax, hKmax_mem, hKmax_max⟩ := cands.exists_max_image Finset.card hcands_ne
    obtain ⟨hKmax_cl, hu0_Kmax, hKmax_sub⟩ := Finset.mem_filter.mp hKmax_mem
    by_cases heq : Kmax = M
    · exact heq ▸ hKmax_cl
    · exfalso
      have hno_bigger : ∀ K' ∈ nonLeafCl, u0 ∈ K' → K' ⊆ M → K' ⊆ Kmax := by
        intro K' hK' hu0' hK'M
        have hcard_le : K'.card ≤ Kmax.card :=
          hKmax_max K' (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hK', hu0', hK'M⟩)
        have hcomp : K' ⊆ Kmax ∨ Kmax ⊆ K' := by
          by_cases hK2 : 2 ≤ Kmax.card
          · exact hpair_compare hK' (hmem_nonLeaf_of_card2 Kmax hKmax_cl hK2)
              (Finset.not_disjoint_iff.mpr ⟨u0, hu0', hu0_Kmax⟩)
          · have h1 : Kmax.card = 1 := by have := Finset.card_pos.mpr ⟨u0, hu0_Kmax⟩; omega
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
            have hz_eq : z = u0 := by rw [hz, Finset.mem_singleton] at hu0_Kmax; exact hu0_Kmax.symm
            rw [hz, hz_eq]; exact Or.inr (Finset.singleton_subset_iff.mpr hu0')
        rcases hcomp with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 hcard_le).symm.subset
      obtain ⟨v0, hv0M, hv0_not⟩ : ∃ v0 ∈ M, v0 ∉ Kmax := by
        by_contra hall; push Not at hall; exact heq (Finset.Subset.antisymm hKmax_sub hall)
      set x0 := eqv.symm u0
      set B0 := P.blockOf x0
      have hns_of_edge : ∀ (e : Fin (blockMultigraph P B0).m), e ∈ (blockMST P B0).edges → 2 ≤ blockSize P B0 := by
        intro e he
        have hcard := (blockMST P B0).card_edges (blockSize_pos P B0)
        have hpos_e : 1 ≤ (blockMST P B0).edges.card := Finset.card_pos.mpr ⟨e, he⟩
        change (blockMST P B0).edges.card + 1 = blockSize P B0 at hcard; omega
      have hleM_ex : ∃ leM : ℝ → Prop, leM 0 ∧ (∀ {a c : ℝ}, a ≤ c → leM c → leM a) ∧
          (∀ v : Fin DS.N, v ∈ M ↔ StateDirSCC DS (fun i => leM (DS.len i)) u0 v) ∧
          (∀ (r : ℕ), isSepBlk B0 → leM ((2 : ℝ) ^ r * blockScale G T D B0) →
            ∀ a : ℝ, a < ctx.sepUpper B0 r → leM a) ∧
          (∀ (k : Fin ctx.globGrid.len), leM (ctx.globGrid.base k) →
            (∃ u ∈ sccLt (2 * ctx.globGrid.base k) u0, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) →
            ∀ a : ℝ, a < 2 * ctx.globGrid.base k → leM a) := by
        rcases hM_kind with ⟨C, hC_nl, rfl, hu0C⟩ | rfl
        · refine ⟨fun a => a < heightFn C, (hcanon_lc C hC_nl).1, fun h1 h2 => lt_of_le_of_lt h1 h2,
            fun v => by simp [sccLt], ?_, ?_⟩
          · intro r hSep hlr a ha
            simp only [nonLeafCl, Finset.mem_union] at hC_nl
            rcases hC_nl with (hC1 | hC2) | hC3
            · have hsp := (htype1_spec C hC1).choose_spec.choose_spec
              have hBeq : (htype1_spec C hC1).choose = B0 := (hsp.2.2.2.1 u0 hu0C).symm
              have hcut_eq := ctx.blkCutoff_notAligned B0 hSep.2
              have hC_eq : heightFn C = (htype1_spec C hC1).choose_spec.choose := by simp [heightFn, hC1]
              have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
              have hs_pos : 0 < blockScale G T D B0 := by linarith [ctx.blkCutoff_pos B0 hSep.1, hcut_eq]
              have hwlt : (htype1_spec C hC1).choose_spec.choose < ctx.blkCutoff (htype1_spec C hC1).choose := hsp.2.2.1
              have hcut2 : ctx.blkCutoff (htype1_spec C hC1).choose = blockScale G T D B0 := by rw [hBeq, hcut_eq]
              rw [hC_eq] at hlr; nlinarith
            · have hnC1 : C ∉ type1Cl := fun hc1 => htype_disj_12 C hc1 hC2
              have hsp := (htype2_spec C hC2).choose_spec.choose_spec
              set BC := (htype2_spec C hC2).choose; set rC := (htype2_spec C hC2).choose_spec.choose
              have hBeq : BC = B0 := (hsp.2.2.2.2.1 u0 hu0C).symm
              have hC_eq : heightFn C = (2 : ℝ) ^ rC * blockScale G T D BC := by simp [heightFn, hnC1, hC2, BC, rC]
              rw [hC_eq, hBeq] at hlr
              have hcut_eq := ctx.blkCutoff_notAligned B0 hSep.2
              have hs_pos : 0 < blockScale G T D B0 := by linarith [ctx.blkCutoff_pos B0 hSep.1, hcut_eq]
              have hr_lt : r < rC := by
                by_contra hge; push Not at hge
                have : (2 : ℝ) ^ rC ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hge
                nlinarith
              have hpow_le : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ rC := pow_le_pow_right₀ (by norm_num) (by omega)
              have hsep_le := (ctx.sepUpper_le_double B0 r).trans (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hs_pos))
              rw [hC_eq, hBeq]; linarith
            · have hnC1 : C ∉ type1Cl := fun hc1 => htype_disj_13 C hc1 hC3
              have hnC2 : C ∉ type2Cl := fun hc2 => htype_disj_23 C hc2 hC3
              set kC := (htype3_spec C hC3).choose; have hsp := (htype3_spec C hC3).choose_spec
              have hC_eq : heightFn C = ctx.globGrid.base kC := by simp [heightFn, hnC1, hnC2, hC3, kC]
              obtain ⟨uact, huact, hact⟩ := hsp.1
              have hscc := (hsp.2.2.2.2.1 u0 hu0C uact).mp huact
              have hjoin := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base kC))
                (by linarith [ctx.globGrid.base_pos kC]) (fun x y => lt_of_le_of_lt x y) u0 uact).mp hscc
              have ⟨_, hna⟩ := active_overlap_block_bound G T hmst hN D ctx hSep.1 rfl hjoin hact
              rw [hC_eq]; exact lt_trans ha ((hna hSep.2).2 r)
          · intro k hlk ⟨uact, huact_in, hact⟩ a ha
            simp only [nonLeafCl, Finset.mem_union] at hC_nl
            rcases hC_nl with (hC1 | hC2) | hC3
            · exfalso
              have hsp := (htype1_spec C hC1).choose_spec.choose_spec
              have hC_eq : heightFn C = (htype1_spec C hC1).choose_spec.choose := by simp [heightFn, hC1]
              have hscc := (Finset.mem_filter.mp huact_in).2
              have hjoin := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
                (by linarith [ctx.globGrid.base_pos k]) (fun x y => lt_of_le_of_lt x y) u0 uact).mp hscc
              have ⟨hcut_le, _⟩ := active_overlap_block_bound G T hmst hN D ctx hsp.1 (hsp.2.2.2.1 u0 hu0C) hjoin hact
              rw [hC_eq] at hlk
              have hlt1 : (htype1_spec C hC1).choose_spec.choose < ctx.blkCutoff (htype1_spec C hC1).choose := hsp.2.2.1
              linarith
            · exfalso
              have hnC1 : C ∉ type1Cl := fun hc1 => htype_disj_12 C hc1 hC2
              have hsp := (htype2_spec C hC2).choose_spec.choose_spec
              set BC := (htype2_spec C hC2).choose; set rC := (htype2_spec C hC2).choose_spec.choose
              have hC_eq : heightFn C = (2 : ℝ) ^ rC * blockScale G T D BC := by simp [heightFn, hnC1, hC2, BC, rC]
              have hscc := (Finset.mem_filter.mp huact_in).2
              have hjoin := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
                (by linarith [ctx.globGrid.base_pos k]) (fun x y => lt_of_le_of_lt x y) u0 uact).mp hscc
              have ⟨_, hna⟩ := active_overlap_block_bound G T hmst hN D ctx hsp.1.1 (hsp.2.2.2.2.1 u0 hu0C) hjoin hact
              have hlt_k := (hna hsp.1.2).2 rC
              rw [hC_eq] at hlk
              have hlt1 : (2 : ℝ) ^ rC * blockScale G T D BC < ctx.sepUpper BC rC := hsp.2.2.1
              linarith
            · have hnC1 : C ∉ type1Cl := fun hc1 => htype_disj_13 C hc1 hC3
              have hnC2 : C ∉ type2Cl := fun hc2 => htype_disj_23 C hc2 hC3
              set kC := (htype3_spec C hC3).choose
              have hC_eq : heightFn C = ctx.globGrid.base kC := by simp [heightFn, hnC1, hnC2, hC3, kC]
              rw [hC_eq] at hlk ⊢
              have hk_lt : k.val < kC.val := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq | hgt
                · rw [show k = kC from Fin.ext heq.symm] at hlk; exact lt_irrefl _ hlk
                · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kC]
              exact lt_of_lt_of_le ha (ctx.globGrid.base_strictMono hk_lt)
        · exact ⟨fun _ => True, trivial, fun _ _ => trivial, fun v => by simp [sccAll],
            fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
      obtain ⟨leM, hleM0, hleM_down, hM_eq_scc, hleM_sep, hleM_glob⟩ := hleM_ex
      -- Now run Case 1 (local `blockMST` edges `< blkCutoff` or `isSepBlk`) vs Case 2 (global `k`)!
      let localEdges : Finset (Fin (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).m) :=
        (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges.filter fun e =>
          let w := (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).w e
          leM w ∧ (w < ctx.blkCutoff B0 ∨ isSepBlk B0) ∧
          ∃ v : Fin DS.N, v ∈ M ∧ v ∉ Kmax ∧ JoinConnected G T D (· ≤ w) x0 (eqv.symm v)
      have hns_of_edge' : ∀ (e : Fin (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).m),
          e ∈ (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges → 2 ≤ blockSize P B0 := by
        intro e he
        have hcard := (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).card_edges
          (blockSize_pos (localRadialParams G T D) ((localRadialParams G T D).blockOf x0))
        have hpos_e : 1 ≤ (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges.card :=
          Finset.card_pos.mpr ⟨e, he⟩
        change (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges.card + 1 =
          blockSize P B0 at hcard
        omega
      by_cases hloc_ne : localEdges.Nonempty
      · obtain ⟨eMin, heMin_mem, heMin_min⟩ := localEdges.exists_min_image
          (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).w hloc_ne
        obtain ⟨heMinT, hw_leM, hw_kind, v1, hv1M, hv1_not, hconn1⟩ := Finset.mem_filter.mp heMin_mem
        set w := (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).w eMin
        have hw_pos : 0 < w := blockMultigraph_w_pos (localRadialParams G T D) ((localRadialParams G T D).blockOf x0) eMin
        have hns0 := hns_of_edge' eMin heMinT
        by_cases hlt_cut : w < ctx.blkCutoff B0
        · have hnot_lt : ¬ StateDirSCC DS (fun i => DS.len i < w) u0 v1 := by
            intro hscc_lt
            have hjoin_lt := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < w)) hw_pos
              (fun a b => lt_of_le_of_lt a b) u0 v1).mp hscc_lt
            rcases join_path_classify G T hmst hN D ctx hw_pos (fun a b => lt_of_le_of_lt a b) x0 (.inl (eqv.symm v1)) hjoin_lt with
              ⟨_, w', heqy, _, hy_eq | ⟨_, hw'_lt, ⟨e', he'T, hwe'⟩, hpath'⟩⟩ | ⟨k', hk'_lt, _, z', hz'_path, hz'_act⟩
            · cases heqy; exact hv1_not ((eqv.symm.injective hy_eq) ▸ hu0_Kmax)
            · cases heqy
              have he'_in : e' ∈ localEdges := by
                refine Finset.mem_filter.mpr ⟨he'T, ?_, ?_, v1, hv1M, hv1_not, ?_⟩
                · rw [hwe']; exact hleM_down (le_of_lt hw'_lt) hw_leM
                · rw [hwe']; exact Or.inl (lt_trans hw'_lt hlt_cut)
                · rw [hwe']; exact hpath'
              have := heMin_min e' he'_in; linarith
            · have ⟨hcut_le, _⟩ := active_overlap_block_bound G T hmst hN D ctx hns0 rfl hz'_path hz'_act
              linarith
          have hv1_scc : StateDirSCC DS (fun i => DS.len i ≤ w) u0 v1 :=
            (localStateGraph_scc_iff_join' G T hmst D (leW := (· ≤ w)) (le_of_lt hw_pos)
              (fun a b => le_trans a b) u0 v1).mpr hconn1
          have hK'_in : sccLe w u0 ∈ type1Cl := by
            simp only [type1Cl, Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨(localRadialParams G T D).blockOf x0, ?_⟩; rw [if_pos hns0]
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
            refine ⟨eMin, ⟨heMinT, hlt_cut⟩,
              ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                by congr 1; exact Equiv.apply_symm_apply (localStateEquiv G T D) u0⟩,
              u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩,
              v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1_scc⟩, hnot_lt⟩
          have hK'_sub : sccLe w u0 ⊆ M := fun v hv =>
            (hM_eq_scc v).mpr (stateDirSCC_mono (fun _ hi => hleM_down hi hw_leM) (Finset.mem_filter.mp hv).2)
          have hsub_Kmax := hno_bigger (sccLe w u0) (Finset.mem_union_left _ (Finset.mem_union_left _ hK'_in))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩) hK'_sub
          exact hv1_not (hsub_Kmax (Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1_scc⟩))
        · push Not at hlt_cut
          have hSep0 : isSepBlk B0 := hw_kind.resolve_left (not_lt.mpr hlt_cut)
          have hcut_eq := ctx.blkCutoff_notAligned B0 hSep0.2
          have hs_pos : 0 < blockScale G T D B0 := by linarith [ctx.blkCutoff_pos B0 hSep0.1, hcut_eq]
          have hw_lt_top : w < (2 : ℝ) ^ ctx.localSteps * blockScale G T D B0 :=
            ctx.localSteps_cov ((localRadialParams G T D).blockOf x0) hSep0.1 eMin
          have hex_r : ∃ r : ℕ, w < (2 : ℝ) ^ r * blockScale G T D B0 := ⟨ctx.localSteps, hw_lt_top⟩
          set r1 := Nat.find hex_r
          have hr1_spec : w < (2 : ℝ) ^ r1 * blockScale G T D B0 := Nat.find_spec hex_r
          have hr1_pos : 1 ≤ r1 := by
            by_contra h0; have hr0 : r1 = 0 := by omega
            rw [hr0, pow_zero, one_mul] at hr1_spec; linarith
          have hr1_le : r1 ≤ ctx.localSteps := Nat.find_min' hex_r hw_lt_top
          set r := r1 - 1
          have hr_lt : r < ctx.localSteps := by omega
          have hh0_le : (2 : ℝ) ^ r * blockScale G T D B0 ≤ w := by
            have hnot := Nat.find_min hex_r (by omega : r < r1); linarith
          have hw_lt_2 : w < (2 : ℝ) ^ (r + 1) * blockScale G T D B0 := by
            rw [show r + 1 = r1 by omega]; exact hr1_spec
          have hw_lt_sep : w < ctx.sepUpper B0 r := by
            by_cases hAtt : ctx.blkHasAtt B0
            · obtain ⟨_, σU, _, _, _, _, _, hedge_lt, hsep_eq, _, _, _⟩ :=
                ctx.unaligned_spec ((localRadialParams G T D).blockOf x0) hSep0.1 hSep0.2 hAtt
              rw [hsep_eq r]; exact lt_min hw_lt_2 (hedge_lt eMin heMinT)
            · rw [ctx.noAtt_sepUpper B0 hAtt r]; exact hw_lt_2
          have hh0_lt_sep : (2 : ℝ) ^ r * blockScale G T D B0 < ctx.sepUpper B0 r := lt_of_le_of_lt hh0_le hw_lt_sep
          have hh0_pos : 0 < (2 : ℝ) ^ r * blockScale G T D B0 := mul_pos (pow_pos (by norm_num) r) hs_pos
          have hnot_lt : ¬ StateDirSCC DS (fun i => DS.len i < (2 : ℝ) ^ r * blockScale G T D B0) u0 v1 := by
            intro hscc_lt
            have hjoin_lt := (localStateGraph_scc_iff_join' G T hmst D
              (leW := (· < (2 : ℝ) ^ r * blockScale G T D B0)) hh0_pos (fun a b => lt_of_le_of_lt a b) u0 v1).mp hscc_lt
            rcases join_path_classify G T hmst hN D ctx hh0_pos (fun a b => lt_of_le_of_lt a b) x0 (.inl (eqv.symm v1)) hjoin_lt with
              ⟨_, w', heqy, _, hy_eq | ⟨_, hw'_lt, ⟨e', he'T, hwe'⟩, hpath'⟩⟩ | ⟨k', hk'_lt, _, z', hz'_path, hz'_act⟩
            · cases heqy; exact hv1_not ((eqv.symm.injective hy_eq) ▸ hu0_Kmax)
            · cases heqy
              have he'_in : e' ∈ localEdges := by
                refine Finset.mem_filter.mpr ⟨he'T, ?_, Or.inr hSep0, v1, hv1M, hv1_not, ?_⟩
                · rw [hwe']; exact hleM_down (le_of_lt (lt_of_lt_of_le hw'_lt hh0_le)) hw_leM
                · rw [hwe']; exact hpath'
              have := heMin_min e' he'_in; linarith
            · have ⟨_, hna⟩ := active_overlap_block_bound G T hmst hN D ctx hSep0.1 rfl hz'_path hz'_act
              have := (hna hSep0.2).2 r; linarith
          have hv1_scc_sep : StateDirSCC DS (fun i => DS.len i < ctx.sepUpper B0 r) u0 v1 :=
            stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hw_lt_sep)
              ((localStateGraph_scc_iff_join' G T hmst D (leW := (· ≤ w)) (le_of_lt hw_pos)
                (fun a b => le_trans a b) u0 v1).mpr hconn1)
          have hK'_in : sccLt (ctx.sepUpper B0 r) u0 ∈ type2Cl := by
            simp only [type2Cl, Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨B0, ?_⟩; rw [if_pos hSep0]
            simp only [Finset.mem_biUnion, Finset.mem_range]
            refine ⟨r, hr_lt, ?_⟩; rw [if_pos hh0_lt_sep]
            simp only [Finset.mem_filter, Finset.mem_image]
            refine ⟨⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                by congr 1; exact Equiv.apply_symm_apply (localStateEquiv G T D) u0⟩,
              u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩,
              v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1_scc_sep⟩, hnot_lt⟩
          have hK'_sub : sccLt (ctx.sepUpper B0 r) u0 ⊆ M := fun v hv =>
            (hM_eq_scc v).mpr (stateDirSCC_mono
              (fun _ hi => hleM_sep r hSep0 (hleM_down hh0_le hw_leM) _ hi) (Finset.mem_filter.mp hv).2)
          have hsub_Kmax := hno_bigger (sccLt (ctx.sepUpper B0 r) u0)
            (Finset.mem_union_left _ (Finset.mem_union_right _ hK'_in))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩) hK'_sub
          exact hv1_not (hsub_Kmax (Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1_scc_sep⟩))
      · -- Case 2: `localEdges = ∅`! Pick minimum global grid class `kMin`!
        have hjoin_uv : JoinConnected G T D leM x0 (eqv.symm v0) :=
          (localStateGraph_scc_iff_join' G T hmst D (leW := leM) hleM0 hleM_down u0 v0).mp ((hM_eq_scc v0).mp hv0M)
        let globCands : Finset (Fin ctx.globGrid.len) :=
          Finset.univ.filter fun k =>
            leM (ctx.globGrid.base k) ∧
            (∃ u ∈ sccLt (2 * ctx.globGrid.base k) u0, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) ∧
            (∃ v ∈ sccLt (2 * ctx.globGrid.base k) u0, v ∈ M ∧ v ∉ Kmax)
        have hglob_ne : globCands.Nonempty := by
          rcases join_path_classify G T hmst hN D ctx hleM0 hleM_down x0 (.inl (eqv.symm v0)) hjoin_uv with
            ⟨_, w, heqy, _, hy_eq | ⟨hw_pos, hw_leM, ⟨e, heT, hwe⟩, hpath⟩⟩ | ⟨k, hk_le, hpath, z, hz_path, hz_act⟩
          · cases heqy; exact absurd ((eqv.symm.injective hy_eq) ▸ hu0_Kmax) hv0_not
          · cases heqy
            have hnot_loc : ¬ (w < ctx.blkCutoff B0 ∨ isSepBlk B0) := by
              intro h; apply hloc_ne; refine ⟨e, Finset.mem_filter.mpr ⟨heT, ?_, ?_, v0, hv0M, hv0_not, ?_⟩⟩
              · rw [hwe]; exact hw_leM
              · rw [hwe]; exact h
              · rw [hwe]; exact hpath
            push Not at hnot_loc
            have hns0 := hns_of_edge' e heT
            have hAl0 : ctx.blkAligned B0 := by by_contra hna; exact hnot_loc.2 ⟨hns0, hna⟩
            obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_aligned_edge ((localRadialParams G T D).blockOf x0) hAl0 e
              (by rw [hwe]; exact hnot_loc.1)
            rw [hwe] at hk1 hk2
            refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hleM_down hk1 hw_leM,
              ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩,
               Or.inr ⟨hAl0, lt_of_le_of_lt hnot_loc.1 hk2⟩⟩,
              ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hk2)
                  ((localStateGraph_scc_iff_join' G T hmst D (leW := (· ≤ w)) (le_of_lt hw_pos)
                    (fun a b => le_trans a b) u0 v0).mpr hpath)⟩,
               hv0M, hv0_not⟩⟩⟩
          · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_le,
              ⟨eqv z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h1 := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
                  (by linarith [ctx.globGrid.base_pos k]) (fun a b => lt_of_le_of_lt a b) u0 (eqv z)).mpr
                  (by rw [Equiv.symm_apply_apply]; exact hz_path)
                exact h1⟩, by simpa [eqv] using hz_act⟩,
              ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
                  (by linarith [ctx.globGrid.base_pos k]) (fun a b => lt_of_le_of_lt a b) u0 v0).mpr hpath⟩,
               hv0M, hv0_not⟩⟩⟩
        obtain ⟨kMin, hkMin_mem, hkMin_min⟩ := globCands.exists_min_image (fun k : Fin ctx.globGrid.len => k.val) hglob_ne
        obtain ⟨_, hkMin_leM, ⟨uact, huact_in, hact⟩, ⟨v1, hv1_in, hv1M, hv1_not⟩⟩ := Finset.mem_filter.mp hkMin_mem
        have hkMin_pos := ctx.globGrid.base_pos kMin
        have hnot_lt : ¬ StateDirSCC DS (fun i => DS.len i < ctx.globGrid.base kMin) u0 v1 := by
          intro hscc_lt
          have hjoin_lt := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < ctx.globGrid.base kMin))
            hkMin_pos (fun a b => lt_of_le_of_lt a b) u0 v1).mp hscc_lt
          rcases join_path_classify G T hmst hN D ctx hkMin_pos (fun a b => lt_of_le_of_lt a b) x0 (.inl (eqv.symm v1)) hjoin_lt with
            ⟨_, w', heqy, _, hy_eq | ⟨hw'_pos, hw'_lt, ⟨e', he'T, hwe'⟩, hpath'⟩⟩ | ⟨k', hk'_lt, hpath', z', hz'_path, hz'_act⟩
          · cases heqy; exact hv1_not ((eqv.symm.injective hy_eq) ▸ hu0_Kmax)
          · cases heqy
            have hw'_leM : leM w' := hleM_down (le_of_lt hw'_lt) hkMin_leM
            have hnot_loc : ¬ (w' < ctx.blkCutoff B0 ∨ isSepBlk B0) := by
              intro h; apply hloc_ne; refine ⟨e', Finset.mem_filter.mpr ⟨he'T, ?_, ?_, v1, hv1M, hv1_not, ?_⟩⟩
              · rw [hwe']; exact hw'_leM
              · rw [hwe']; exact h
              · rw [hwe']; exact hpath'
            push Not at hnot_loc
            have hns0 := hns_of_edge' e' he'T
            have hAl0 : ctx.blkAligned B0 := by by_contra hna; exact hnot_loc.2 ⟨hns0, hna⟩
            obtain ⟨k', hk'1, hk'2⟩ := ctx.glob_covers_aligned_edge ((localRadialParams G T D).blockOf x0) hAl0 e'
              (by rw [hwe']; exact hnot_loc.1)
            rw [hwe'] at hk'1 hk'2
            have hk'_in : k' ∈ globCands := Finset.mem_filter.mpr
              ⟨Finset.mem_univ k', hleM_down hk'1 hw'_leM,
               ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩,
                Or.inr ⟨hAl0, lt_of_le_of_lt hnot_loc.1 hk'2⟩⟩,
               ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1,
                 stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hk'2)
                   ((localStateGraph_scc_iff_join' G T hmst D (leW := (· ≤ w')) (le_of_lt hw'_pos)
                     (fun a b => le_trans a b) u0 v1).mpr hpath')⟩,
                hv1M, hv1_not⟩⟩
            have hle_idx := hkMin_min k' hk'_in
            rcases eq_or_lt_of_le hle_idx with heq | hgt
            · rw [show kMin = k' from Fin.ext heq] at hw'_lt; linarith
            · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kMin]
          · have hk'_in : k' ∈ globCands := Finset.mem_filter.mpr
              ⟨Finset.mem_univ k', hleM_down (le_of_lt hk'_lt) hkMin_leM,
               ⟨eqv z', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                 (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k'))
                   (by linarith [ctx.globGrid.base_pos k']) (fun a b => lt_of_le_of_lt a b) u0 (eqv z')).mpr
                   (by rw [Equiv.symm_apply_apply]; exact hz'_path)⟩, by simpa [eqv] using hz'_act⟩,
               ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1,
                 (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k'))
                   (by linarith [ctx.globGrid.base_pos k']) (fun a b => lt_of_le_of_lt a b) u0 v1).mpr hpath'⟩,
                hv1M, hv1_not⟩⟩
            have hle_idx := hkMin_min k' hk'_in
            rcases eq_or_lt_of_le hle_idx with heq | hgt
            · rw [show kMin = k' from Fin.ext heq] at hk'_lt; linarith
            · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kMin]
        have hK'_in : sccLt (2 * ctx.globGrid.base kMin) u0 ∈ type3Cl := by
          simp only [type3Cl, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image]
          exact ⟨kMin, ⟨u0, rfl⟩, ⟨uact, huact_in, hact⟩,
            u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩, v1, hv1_in, hnot_lt⟩
        have hK'_sub : sccLt (2 * ctx.globGrid.base kMin) u0 ⊆ M := fun v hv =>
          (hM_eq_scc v).mpr (stateDirSCC_mono
            (fun _ hi => hleM_glob kMin hkMin_leM ⟨uact, huact_in, hact⟩ _ hi) (Finset.mem_filter.mp hv).2)
        have hsub_Kmax := hno_bigger (sccLt (2 * ctx.globGrid.base kMin) u0)
          (Finset.mem_union_right _ hK'_in)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩) hK'_sub
        exact hv1_not (hsub_Kmax hv1_in)
  -- Assemble `OrderedHierarchy DS` via `buildLaminarHierarchyWithRoot`!
  refine buildLaminarHierarchyWithRoot (D := localStateGraph G T D) (c0 := 2)
    { c0_ge_one := by norm_num
      clusters := allClusters
      nonempty_mem := ?_
      singleton_mem := fun u => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
      laminar := ?_
      height := heightFn
      height_pos := fun C hC h2 => (hcanon_lc C (hmem_nonLeaf_of_card2 C hC h2)).1
      height_mono := fun A hA B hB h2A hAB => by
        have hltAB : A.card < B.card := Finset.card_lt_card hAB
        exact le_of_lt (hssub_sep (hmem_nonLeaf_of_card2 A hA h2A)
          (hmem_nonLeaf_of_card2 B hB (by omega)) hAB).1
      subclusters_lt_scc := ?_
      cluster_conn_scc := ?_
      roots_global_scc := ?_ }
  · intro C hC
    rcases Finset.mem_union.mp hC with hl | hnl
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl; exact Finset.singleton_nonempty u
    · have := hnonLeaf_card2 C hnl; exact Finset.card_pos.mp (by omega)
  · intro A hA B hB
    by_cases hdisj : Disjoint A B
    · exact Or.inl hdisj
    · right
      by_cases hA2 : 2 ≤ A.card
      · by_cases hB2 : 2 ≤ B.card
        · exact hpair_compare (hmem_nonLeaf_of_card2 A hA hA2) (hmem_nonLeaf_of_card2 B hB hB2) hdisj
        · obtain ⟨u, huA, huB⟩ := Finset.not_disjoint_iff.mp hdisj
          have h1 : B.card = 1 := by have := Finset.card_pos.mpr ⟨u, huB⟩; omega
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
          have hzu : z = u := by rw [hz, Finset.mem_singleton] at huB; exact huB.symm
          rw [hz, hzu]; exact Or.inr (Finset.singleton_subset_iff.mpr huA)
      · obtain ⟨u, huA, huB⟩ := Finset.not_disjoint_iff.mp hdisj
        have h1 : A.card = 1 := by have := Finset.card_pos.mpr ⟨u, huA⟩; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        have hzu : z = u := by rw [hz, Finset.mem_singleton] at huA; exact huA.symm
        rw [hz, hzu]; exact Or.inl (Finset.singleton_subset_iff.mpr huB)
  · intro C hC h2 u hu v hv
    have hC_nl := hmem_nonLeaf_of_card2 C hC h2
    have hC_lc := hcanon_lc C hC_nl
    constructor
    · rintro ⟨M, hM, hMC, huM, hvM⟩
      by_cases hM2 : 2 ≤ M.card
      · have hM_nl := hmem_nonLeaf_of_card2 M hM hM2
        have hM_lc := hcanon_lc M hM_nl
        have ⟨_, hsep⟩ := hssub_sep hM_nl hC_nl hMC
        exact stateDirSCC_mono hsep ((hM_lc.2.2.2.1 u huM v).mp hvM)
      · have h1 : M.card = 1 := by have := Finset.card_pos.mpr ⟨u, huM⟩; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        rw [hz, Finset.mem_singleton] at huM hvM
        rw [huM, hvM]; exact stateDirSCC_refl DS _ z
    · intro hscc
      let M := sccLt (heightFn C) u
      have huM : u ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ u, stateDirSCC_refl DS _ u⟩
      have hvM : v ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hscc⟩
      have hM_mem : M ∈ allClusters := hcomplete M u huM (Or.inl ⟨C, hC_nl, rfl, hu⟩)
      have hM_ss : M ⊂ C := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw =>
          (hC_lc.2.2.2.1 u hu w).mpr (stateDirSCC_mono hC_lc.2.2.1 (Finset.mem_filter.mp hw).2), ?_⟩
        intro heq
        obtain ⟨a, ha, b, hb, hnot⟩ := hC_lc.2.2.2.2
        rw [← heq] at ha hb
        exact hnot (stateDirSCC_trans (stateDirSCC_symm (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2)
      exact ⟨M, hM_mem, hM_ss, huM, hvM⟩
  · intro C hC h2
    have hC_lc := hcanon_lc C (hmem_nonLeaf_of_card2 C hC h2)
    exact ⟨upperPred C, hC_lc.2.1, hC_lc.2.2.2.1⟩
  · intro u v
    constructor
    · rintro ⟨R, hR, huR, hvR⟩
      by_cases hR2 : 2 ≤ R.card
      · have hR_lc := hcanon_lc R (hmem_nonLeaf_of_card2 R hR hR2)
        exact stateDirSCC_mono (fun _ _ => trivial) ((hR_lc.2.2.2.1 u huR v).mp hvR)
      · have h1 : R.card = 1 := by have := Finset.card_pos.mpr ⟨u, huR⟩; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        rw [hz, Finset.mem_singleton] at huR hvR
        rw [huR, hvR]; exact stateDirSCC_refl DS _ z
    · intro hscc
      let R := sccAll u
      have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u, stateDirSCC_refl DS _ u⟩
      have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hscc⟩
      exact ⟨R, hcomplete R u huR (Or.inr rfl), huR, hvR⟩

end GeneralBranch

end SSSP.Local
