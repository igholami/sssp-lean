import SSSP.Auxiliary.OwnerCoordinate
import SSSP.Auxiliary.Calendars
import SSSP.Auxiliary.Chronology
import SSSP.Primitives.TreeQueries
import SSSP.Primitives.SplitFindmin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Family Scheduling, Preorder Tours, Gaps, and Split-Findmin Accounting (Section 7.4)

Formalizes paragraphs 1–2 of Section 7.4 of the SSSP paper:
1. **Family partition**: assigns each auxiliary atom `r ∈ atomReps D cert` to the family
   `(P, k) = (treePieceRoot D cert r, qIdx D cert r)`.
2. **Preorder of `T' = auxMST D cert` and consecutive gaps `g(i, j)`**:
   - Builds a DFS preorder of `auxRooted D cert` with the subtree-interval property.
   - Proves that for any family `(rt, k)` ordered by preorder, every consecutive tree walk uses
     only edges in `eligTreeEdges rt (64 * q)` and traverses each edge at most twice, giving
     `familyTourLen rt k ≤ 2 * W_P rt (64 * q)`.
   - Proves `∑_{(rt, k)} familyTourLen rt k / q ≤ 256 * G.n`.
3. **Family horizons, scan counts, active atom cells, and supplemental boundary offers**:
   - Inclusive family horizon `max_{r ∈ F} (R_r + L_r)` with total family scan count `≤ 267 * G.n`.
   - Active atom cell count `atomActiveCells r = ⌊L_r / q_r⌋ + 2` with total `≤ 4 * G.n`.
   - Feasibility and non-retroactivity of supplemental boundary offers `max b₀ (z + L_i + g(i, j))`
     on family run splits, plus `O(N)` total unsuccessful check count across all runs.
4. **Constructive `buildFamilySchedule` in `Comp`** with `TreeQueryIndex` and `splitFindminSFM`
   accounting in deterministic `O(m + N * τ(N))` operations.
-/

set_option autoImplicit false

namespace SSSP.Auxiliary

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

/-! ## Section 1: Family Partition of Auxiliary Atoms -/

section Families

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Family key `(treePieceRoot r, qIdx r)` of an auxiliary atom representative `r`. -/
noncomputable def familyKey (r : Fin (auxGraph D cert).n) : Fin (auxGraph D cert).n × ℕ :=
  (treePieceRoot D cert r, qIdx D cert r)

/-- Set of all occupied families `(rt, k)` across all auxiliary atoms. -/
noncomputable def occupiedFamilies : Finset (Fin (auxGraph D cert).n × ℕ) :=
  (atomReps D cert).image (familyKey D cert)

/-- Atoms belonging to family `(rt, k)`. -/
noncomputable def familyAtoms (rt : Fin (auxGraph D cert).n) (k : ℕ) :
    Finset (Fin (auxGraph D cert).n) :=
  (atomReps D cert).filter fun r => treePieceRoot D cert r = rt ∧ qIdx D cert r = k

theorem familyAtoms_pairwiseDisjoint :
    Set.PairwiseDisjoint (occupiedFamilies D cert : Set (Fin (auxGraph D cert).n × ℕ))
      (fun f => familyAtoms D cert f.1 f.2) := by
  intro f₁ _ f₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro r hr₁ hr₂
  obtain ⟨_, hrt₁, hk₁⟩ := Finset.mem_filter.mp hr₁
  obtain ⟨_, hrt₂, hk₂⟩ := Finset.mem_filter.mp hr₂
  exact hne (Prod.ext (hrt₁.symm.trans hrt₂) (hk₁.symm.trans hk₂))

theorem biUnion_familyAtoms_eq_atomReps :
    (occupiedFamilies D cert).biUnion (fun f => familyAtoms D cert f.1 f.2) = atomReps D cert := by
  ext r
  simp only [Finset.mem_biUnion, familyAtoms, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hr, _, _⟩; exact hr
  · intro hr
    exact ⟨familyKey D cert r, Finset.mem_image_of_mem _ hr, hr, rfl, rfl⟩

theorem atomReps_card_le (hmst : T.IsMST) : (atomReps D cert).card ≤ G.n :=
  (Finset.card_le_card (atomReps_subset_nonRoot D cert hmst)).trans (nonRootVerts_card_le D cert)

theorem occupiedFamilies_card_le (hmst : T.IsMST) : (occupiedFamilies D cert).card ≤ G.n :=
  (Finset.card_image_le).trans (atomReps_card_le D cert hmst)

theorem family_root_mem_treePieceRoots (hmst : T.IsMST)
    {rt : Fin (auxGraph D cert).n} {k : ℕ} (hf : (rt, k) ∈ occupiedFamilies D cert) :
    rt ∈ treePieceRoots D cert := by
  obtain ⟨r, hr, hkey⟩ := Finset.mem_image.mp hf
  have hrt : treePieceRoot D cert r = rt := congrArg Prod.fst hkey
  rw [← hrt]
  exact Finset.mem_image_of_mem _ (atomReps_subset_nonRoot D cert hmst hr)

theorem family_root_ne_root (hmst : T.IsMST)
    {rt : Fin (auxGraph D cert).n} {k : ℕ} (hf : (rt, k) ∈ occupiedFamilies D cert) :
    rt ≠ auxRoot D cert :=
  (mem_nonRootVerts_iff D cert rt).mp
    (treePieceRoots_subset_nonRoot D cert (family_root_mem_treePieceRoots D cert hmst hf))

theorem family_atom_mem_treePiece {rt : Fin (auxGraph D cert).n} {k : ℕ}
    {r : Fin (auxGraph D cert).n} (hr : r ∈ familyAtoms D cert rt k) :
    r ∈ treePieceOf D cert rt := by
  have hrt : treePieceRoot D cert r = rt := (Finset.mem_filter.mp hr).2.1
  rw [← hrt, treePieceOf_eq_of_mem D cert (treePieceRoot_mem D cert r)]
  exact self_mem_treePieceOf D cert r

theorem family_atom_graphPieceRep {rt : Fin (auxGraph D cert).n} {k : ℕ}
    {r : Fin (auxGraph D cert).n} (hr : r ∈ familyAtoms D cert rt k) :
    graphPieceRep D cert r = graphPieceRep D cert rt := by
  have hr_tp := family_atom_mem_treePiece D cert hr
  have hr_gp : r ∈ graphPieceOf D cert rt := treePieceOf_subset_graphPieceOf D cert rt hr_tp
  exact graphPieceRep_eq_of_mem D cert hr_gp

/-- Physical width `q` of family `(rt, k)` in graph piece `graphPieceRep rt`. -/
noncomputable def familyQ (rt : Fin (auxGraph D cert).n) (k : ℕ) : ℝ :=
  gridVal D cert (graphPieceRep D cert rt) k

theorem familyQ_pos (hmst : T.IsMST) {rt : Fin (auxGraph D cert).n} {k : ℕ}
    (hf : (rt, k) ∈ occupiedFamilies D cert) :
    0 < familyQ D cert rt k := by
  have hrt_ne := family_root_ne_root D cert hmst hf
  have hc_ne : graphPieceRep D cert rt ≠ auxRoot D cert :=
    mem_graphPieceOf_ne_root D cert hrt_ne (graphPieceRep_mem D cert rt)
  exact gridVal_pos D cert hc_ne k

theorem family_atom_qVal_eq {rt : Fin (auxGraph D cert).n} {k : ℕ}
    {r : Fin (auxGraph D cert).n} (hr : r ∈ familyAtoms D cert rt k) :
    qVal D cert r = familyQ D cert rt k := by
  have hk : qIdx D cert r = k := (Finset.mem_filter.mp hr).2.2
  unfold qVal familyQ
  rw [family_atom_graphPieceRep D cert hr, hk]

theorem family_width_in_tpWidths {rt : Fin (auxGraph D cert).n} {k : ℕ}
    (hf : (rt, k) ∈ occupiedFamilies D cert) :
    k ∈ (treePieceOf D cert rt).image (qIdx D cert) := by
  obtain ⟨r, hr, hkey⟩ := Finset.mem_image.mp hf
  have hrt : treePieceRoot D cert r = rt := congrArg Prod.fst hkey
  have hk : qIdx D cert r = k := congrArg Prod.snd hkey
  refine Finset.mem_image.mpr ⟨r, ?_, hk⟩
  rw [← hrt, treePieceOf_eq_of_mem D cert (treePieceRoot_mem D cert r)]
  exact self_mem_treePieceOf D cert r

end Families

/-! ## Section 2: Geometric Series Sums Across All Occupied Families -/

section FamilyGeometricSums

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

private theorem sum_tpWidths_R_div_q_le {rt : Fin (auxGraph D cert).n}
    (hrt : rt ∈ treePieceRoots D cert) :
    (∑ k ∈ (treePieceOf D cert rt).image (qIdx D cert),
        auxR D cert rt / familyQ D cert rt k) ≤ 136 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hrt
  have hx_ne : x ≠ auxRoot D cert := (mem_nonRootVerts_iff D cert x).mp hx
  obtain ⟨hrt_ne, hrt_cut⟩ := treePieceRoot_cut D cert hx_ne
  set rt := treePieceRoot D cert x
  have hrt_R := treePieceRoot_R_le D cert hrt_ne hrt_cut
  set c := graphPieceRep D cert rt
  have hc_ne : c ≠ auxRoot D cert :=
    mem_graphPieceOf_ne_root D cert hrt_ne (graphPieceRep_mem D cert rt)
  have hgt : ∀ k ∈ (treePieceOf D cert rt).image (qIdx D cert),
      auxr D cert rt / 64 < (2 : ℝ) ^ k * gridOrigin D cert c := by
    intro k hk
    obtain ⟨v, hv_tp, rfl⟩ := Finset.mem_image.mp hk
    have hv_ne : v ≠ auxRoot D cert := mem_treePieceOf_ne_root D cert hrt_ne hv_tp
    have hrep_v : graphPieceRep D cert v = c :=
      graphPieceRep_eq_of_mem D cert (treePieceOf_subset_graphPieceOf D cert rt hv_tp)
    have hrt_le_v : auxr D cert rt ≤ auxr D cert v := by
      have h1 := treePieceRoot_isAncestor D cert hv_tp
      rw [treePieceRoot_idemp] at h1
      exact auxr_le_of_isAncestor D cert h1
    have hq := (qVal_bounds D cert hv_ne).2
    unfold qVal gridVal at hq
    rw [hrep_v] at hq
    linarith
  have hgeom := sum_inv_pow_two_ge_threshold (gridOrigin_pos D cert hc_ne)
    (by linarith [auxr_pos_of_ne_root D cert hrt_ne]) hgt
  have hrew : (∑ k ∈ (treePieceOf D cert rt).image (qIdx D cert),
      auxR D cert rt / familyQ D cert rt k) =
      auxR D cert rt * (∑ k ∈ (treePieceOf D cert rt).image (qIdx D cert),
        1 / ((2 : ℝ) ^ k * gridOrigin D cert c)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold familyQ gridVal; ring
  rw [hrew]
  have h1 : auxR D cert rt * (∑ k ∈ (treePieceOf D cert rt).image (qIdx D cert),
      1 / ((2 : ℝ) ^ k * gridOrigin D cert c)) ≤
      auxR D cert rt * (2 / (auxr D cert rt / 64)) :=
    mul_le_mul_of_nonneg_left hgeom (auxR_nonneg D cert rt)
  have hpos_r := auxr_pos_of_ne_root D cert hrt_ne
  have h2 : auxR D cert rt * (2 / (auxr D cert rt / 64)) =
      128 * (auxR D cert rt / auxr D cert rt) := by field_simp; ring
  have h3 : auxR D cert rt / auxr D cert rt ≤ 17 / 16 := (div_le_iff₀ hpos_r).mpr hrt_R
  linarith

private theorem sum_tpWidths_W_P_div_q_le {rt : Fin (auxGraph D cert).n}
    (hrt : rt ∈ treePieceRoots D cert) :
    (∑ k ∈ (treePieceOf D cert rt).image (qIdx D cert),
        W_P D cert rt (64 * familyQ D cert rt k) / familyQ D cert rt k) ≤
      128 * ((treePieceEdgesIn D cert rt).card : ℝ) := by
  have hrt_ne : rt ≠ auxRoot D cert :=
    (mem_nonRootVerts_iff D cert rt).mp (treePieceRoots_subset_nonRoot D cert hrt)
  set c := graphPieceRep D cert rt
  have hc_ne : c ≠ auxRoot D cert :=
    mem_graphPieceOf_ne_root D cert hrt_ne (graphPieceRep_mem D cert rt)
  set tpW := (treePieceOf D cert rt).image (qIdx D cert)
  have hrew : ∀ k ∈ tpW,
      W_P D cert rt (64 * familyQ D cert rt k) / familyQ D cert rt k =
      ∑ i ∈ treePieceEdgesIn D cert rt,
        if (auxGraph D cert).w i < 64 * familyQ D cert rt k then
          (auxGraph D cert).w i * (1 / ((2 : ℝ) ^ k * gridOrigin D cert c))
        else 0 := by
    intro k _
    unfold W_P eligTreeEdges treePieceEdgesIn
    have hfilt : (treePieceEdgeSet D cert).filter (fun i =>
        (auxGraph D cert).u i ∈ treePieceOf D cert rt ∧
        (auxGraph D cert).v i ∈ treePieceOf D cert rt ∧
        (auxGraph D cert).w i < 64 * familyQ D cert rt k) =
      ((treePieceEdgeSet D cert).filter fun i =>
        (auxGraph D cert).u i ∈ treePieceOf D cert rt ∧
        (auxGraph D cert).v i ∈ treePieceOf D cert rt).filter
        (fun i => (auxGraph D cert).w i < 64 * familyQ D cert rt k) := by
      ext i; simp only [Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · unfold familyQ gridVal; ring
    · rfl
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  calc (∑ i ∈ treePieceEdgesIn D cert rt, ∑ k ∈ tpW,
          if (auxGraph D cert).w i < 64 * familyQ D cert rt k then
            (auxGraph D cert).w i * (1 / ((2 : ℝ) ^ k * gridOrigin D cert c))
          else 0)
      ≤ ∑ _i ∈ treePieceEdgesIn D cert rt, (128 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        have hwi_pos := (auxGraph D cert).w_pos i
        have hgt : ∀ k ∈ tpW.filter (fun k => (auxGraph D cert).w i < 64 * familyQ D cert rt k),
            (auxGraph D cert).w i / 64 < (2 : ℝ) ^ k * gridOrigin D cert c := by
          intro k hk
          have hlt := (Finset.mem_filter.mp hk).2
          unfold familyQ gridVal at hlt; linarith
        have hgeom := sum_inv_pow_two_ge_threshold (gridOrigin_pos D cert hc_ne) (by linarith) hgt
        calc (auxGraph D cert).w i *
              (∑ k ∈ tpW.filter (fun k => (auxGraph D cert).w i < 64 * familyQ D cert rt k),
                1 / ((2 : ℝ) ^ k * gridOrigin D cert c))
            ≤ (auxGraph D cert).w i * (2 / ((auxGraph D cert).w i / 64)) :=
              mul_le_mul_of_nonneg_left hgeom (le_of_lt hwi_pos)
          _ = 128 := by field_simp; ring
    _ = 128 * ((treePieceEdgesIn D cert rt).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem sum_treePieceEdgesIn_card_le :
    (∑ rt ∈ treePieceRoots D cert, (treePieceEdgesIn D cert rt).card) ≤ G.n := by
  have hedges_disj : Set.PairwiseDisjoint (treePieceRoots D cert : Set (Fin (auxGraph D cert).n))
      (treePieceEdgesIn D cert) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    have hu₁ := (Finset.mem_filter.mp hi₁).2.1
    have hu₂ := (Finset.mem_filter.mp hi₂).2.1
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hr₂
    have h1 := treePieceRoot_eq_of_mem D cert hu₁
    have h2 := treePieceRoot_eq_of_mem D cert hu₂
    rw [treePieceRoot_idemp] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [← Finset.card_biUnion hedges_disj]
  have hsub : (treePieceRoots D cert).biUnion (treePieceEdgesIn D cert) ⊆ (auxMST D cert).edges := by
    intro i hi
    obtain ⟨_, _, hi'⟩ := Finset.mem_biUnion.mp hi
    exact treePieceEdgeSet_subset_auxMST D cert (Finset.mem_filter.mp hi').1
  calc ((treePieceRoots D cert).biUnion (treePieceEdgesIn D cert)).card
      ≤ (auxMST D cert).edges.card := Finset.card_le_card hsub
    _ ≤ auxN D := by
        have h1 : (auxMST D cert).edges.card + 1 = auxN D :=
          (auxMST D cert).card_edges (auxN_pos D)
        omega
    _ ≤ G.n := auxN_le_n D

/-- Sum of `R_rt / q` over all occupied families `(rt, k)` is at most `136 * N`. -/
theorem sum_family_R_div_q_le (hmst : T.IsMST) :
    (∑ f ∈ occupiedFamilies D cert, auxR D cert f.1 / familyQ D cert f.1 f.2) ≤ 136 * (G.n : ℝ) := by
  let allPairs : Finset (Fin (auxGraph D cert).n × ℕ) :=
    (treePieceRoots D cert).sigma (fun rt => (treePieceOf D cert rt).image (qIdx D cert))
      |>.image fun s => (s.1, s.2)
  have hsub : occupiedFamilies D cert ⊆
      (treePieceRoots D cert).biUnion fun rt =>
        ((treePieceOf D cert rt).image (qIdx D cert)).image fun k => (rt, k) := by
    intro ⟨rt, k⟩ hf
    exact Finset.mem_biUnion.mpr ⟨rt, family_root_mem_treePieceRoots D cert hmst hf,
      Finset.mem_image.mpr ⟨k, family_width_in_tpWidths D cert hf, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (treePieceRoots D cert : Set (Fin (auxGraph D cert).n))
      (fun rt => ((treePieceOf D cert rt).image (qIdx D cert)).image fun k => (rt, k)) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
    exact hne (congrArg Prod.fst heq).symm
  have hnn : ∀ f ∈ (treePieceRoots D cert).biUnion (fun rt =>
      ((treePieceOf D cert rt).image (qIdx D cert)).image fun k => (rt, k)),
      0 ≤ auxR D cert f.1 / familyQ D cert f.1 f.2 := by
    intro ⟨rt, k⟩ hf
    obtain ⟨rt', hrt', hmem⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨k', _, heq⟩ := Finset.mem_image.mp hmem
    cases heq
    have hrt_ne : rt ≠ auxRoot D cert :=
      (mem_nonRootVerts_iff D cert rt).mp (treePieceRoots_subset_nonRoot D cert hrt')
    have hc_ne : graphPieceRep D cert rt ≠ auxRoot D cert :=
      mem_graphPieceOf_ne_root D cert hrt_ne (graphPieceRep_mem D cert rt)
    exact div_nonneg (auxR_nonneg D cert rt) (le_of_lt (gridVal_pos D cert hc_ne k))
  calc (∑ f ∈ occupiedFamilies D cert, auxR D cert f.1 / familyQ D cert f.1 f.2)
      ≤ ∑ f ∈ (treePieceRoots D cert).biUnion (fun rt =>
            ((treePieceOf D cert rt).image (qIdx D cert)).image fun k => (rt, k)),
          auxR D cert f.1 / familyQ D cert f.1 f.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun f hf _ => hnn f hf
    _ = ∑ rt ∈ treePieceRoots D cert,
          ∑ k ∈ (treePieceOf D cert rt).image (qIdx D cert),
            auxR D cert rt / familyQ D cert rt k := by
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun rt _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    _ ≤ ∑ _rt ∈ treePieceRoots D cert, (136 : ℝ) :=
        Finset.sum_le_sum fun rt hrt => sum_tpWidths_R_div_q_le D cert hrt
    _ = 136 * ((treePieceRoots D cert).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 136 * (G.n : ℝ) := by
        have h : ((treePieceRoots D cert).card : ℝ) ≤ (G.n : ℝ) := by
          exact_mod_cast treePieceRoots_card_le D cert
        linarith

/-- Sum of `W_P(rt, 64 * q) / q` over all occupied families `(rt, k)` is at most `128 * N`. -/
theorem sum_family_W_P_div_q_le (hmst : T.IsMST) :
    (∑ f ∈ occupiedFamilies D cert,
      W_P D cert f.1 (64 * familyQ D cert f.1 f.2) / familyQ D cert f.1 f.2) ≤ 128 * (G.n : ℝ) := by
  have hsub : occupiedFamilies D cert ⊆
      (treePieceRoots D cert).biUnion fun rt =>
        ((treePieceOf D cert rt).image (qIdx D cert)).image fun k => (rt, k) := by
    intro ⟨rt, k⟩ hf
    exact Finset.mem_biUnion.mpr ⟨rt, family_root_mem_treePieceRoots D cert hmst hf,
      Finset.mem_image.mpr ⟨k, family_width_in_tpWidths D cert hf, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (treePieceRoots D cert : Set (Fin (auxGraph D cert).n))
      (fun rt => ((treePieceOf D cert rt).image (qIdx D cert)).image fun k => (rt, k)) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
    exact hne (congrArg Prod.fst heq).symm
  have hnn : ∀ f ∈ (treePieceRoots D cert).biUnion (fun rt =>
      ((treePieceOf D cert rt).image (qIdx D cert)).image fun k => (rt, k)),
      0 ≤ W_P D cert f.1 (64 * familyQ D cert f.1 f.2) / familyQ D cert f.1 f.2 := by
    intro ⟨rt, k⟩ hf
    obtain ⟨rt', hrt', hmem⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨k', _, heq⟩ := Finset.mem_image.mp hmem
    cases heq
    have hrt_ne : rt ≠ auxRoot D cert :=
      (mem_nonRootVerts_iff D cert rt).mp (treePieceRoots_subset_nonRoot D cert hrt')
    have hc_ne : graphPieceRep D cert rt ≠ auxRoot D cert :=
      mem_graphPieceOf_ne_root D cert hrt_ne (graphPieceRep_mem D cert rt)
    exact div_nonneg (Finset.sum_nonneg fun i _ => (auxGraph D cert).w_nonneg i)
      (le_of_lt (gridVal_pos D cert hc_ne k))
  calc (∑ f ∈ occupiedFamilies D cert,
          W_P D cert f.1 (64 * familyQ D cert f.1 f.2) / familyQ D cert f.1 f.2)
      ≤ ∑ f ∈ (treePieceRoots D cert).biUnion (fun rt =>
            ((treePieceOf D cert rt).image (qIdx D cert)).image fun k => (rt, k)),
          W_P D cert f.1 (64 * familyQ D cert f.1 f.2) / familyQ D cert f.1 f.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun f hf _ => hnn f hf
    _ = ∑ rt ∈ treePieceRoots D cert,
          ∑ k ∈ (treePieceOf D cert rt).image (qIdx D cert),
            W_P D cert rt (64 * familyQ D cert rt k) / familyQ D cert rt k := by
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun rt _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    _ ≤ ∑ rt ∈ treePieceRoots D cert, 128 * ((treePieceEdgesIn D cert rt).card : ℝ) :=
        Finset.sum_le_sum fun rt hrt => sum_tpWidths_W_P_div_q_le D cert hrt
    _ = 128 * ((∑ rt ∈ treePieceRoots D cert, (treePieceEdgesIn D cert rt).card : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, Nat.cast_sum]
    _ ≤ 128 * (G.n : ℝ) := by
        have h : ((∑ rt ∈ treePieceRoots D cert, (treePieceEdgesIn D cert rt).card : ℕ) : ℝ) ≤
            (G.n : ℝ) := by exact_mod_cast sum_treePieceEdgesIn_card_le D cert
        linarith

end FamilyGeometricSums

/-! ## Section 3: DFS Preorder of `T'`, Consecutive Gaps, and Family Tour Bound -/

section PreorderTours

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- View `auxRooted D cert` as a `RootedForest (auxGraph D cert).n`. -/
noncomputable def auxRootedForest : RootedForest (auxGraph D cert).n where
  parent := (auxRooted D cert).parent
  depth := (auxRooted D cert).depth
  depth_root := (auxRooted D cert).depth_root
  depth_parent := (auxRooted D cert).depth_parent

/-- Children list of each vertex in `auxRooted D cert`. -/
noncomputable def auxChildren (u : Fin (auxGraph D cert).n) : List (Fin (auxGraph D cert).n) :=
  (List.finRange (auxGraph D cert).n).filter fun c => decide ((auxRooted D cert).parent c = some u)

private theorem auxChildren_nodup (u : Fin (auxGraph D cert).n) : (auxChildren D cert u).Nodup :=
  (List.nodup_finRange _).filter _

private theorem mem_auxChildren_iff (u c : Fin (auxGraph D cert).n) :
    c ∈ auxChildren D cert u ↔ (auxRooted D cert).parent c = some u := by
  simp [auxChildren]

/-- Pure DFS preorder list of the subtree of `auxRooted D cert` rooted at `u` with fuel `rem`. -/
noncomputable def auxSubtreeOrder : ℕ → Fin (auxGraph D cert).n → List (Fin (auxGraph D cert).n)
  | 0, u => [u]
  | rem + 1, u => u :: (auxChildren D cert u).flatMap (auxSubtreeOrder rem)

/-- Full DFS preorder list of `auxRooted D cert` starting from `auxRoot D cert`. -/
noncomputable def auxPreorder : List (Fin (auxGraph D cert).n) :=
  auxSubtreeOrder D cert (auxGraph D cert).n (auxRoot D cert)

/-- Preorder rank of auxiliary vertex `v`. -/
noncomputable def auxPreRank (v : Fin (auxGraph D cert).n) : ℕ :=
  (auxPreorder D cert).idxOf v

private theorem auxRooted_depth_lt (v : Fin (auxGraph D cert).n) :
    (auxRooted D cert).depth v < (auxGraph D cert).n :=
  (auxRootedForest D cert).depth_lt v

private theorem auxSubtreeOrder_mem :
    ∀ (rem : ℕ) (u v : Fin (auxGraph D cert).n),
      (auxGraph D cert).n - (auxRooted D cert).depth u ≤ rem →
      (v ∈ auxSubtreeOrder D cert rem u ↔ (auxRooted D cert).IsAncestor u v) := by
  intro rem
  induction rem with
  | zero =>
    intro u _ hrem
    exfalso; have := auxRooted_depth_lt D cert u; omega
  | succ rem ih =>
    intro u v hrem
    simp only [auxSubtreeOrder, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨c, hc, hv⟩)
      · exact (auxRooted D cert).isAncestor_refl _
      · have hpc := (mem_auxChildren_iff D cert u c).mp hc
        have hdc := (auxRooted D cert).depth_parent c u hpc
        have hlt := auxRooted_depth_lt D cert c
        have hcv := (ih c v (by omega)).mp hv
        exact (auxRooted D cert).isAncestor_trans ((auxRooted D cert).isAncestor_parent hpc) hcv
    · intro huv
      by_cases heq : u = v
      · exact Or.inl heq.symm
      · right
        have hlt_d : (auxRooted D cert).depth u < (auxRooted D cert).depth v := by
          rcases lt_or_eq_of_le huv.1 with h | h
          · exact h
          · exact absurd ((auxRooted D cert).isAncestor_of_eq_depth huv
              ((auxRooted D cert).isAncestor_refl v) h) heq
        set c := (auxRooted D cert).ancestorAt v ((auxRooted D cert).depth u + 1)
        have hdc : (auxRooted D cert).depth c = (auxRooted D cert).depth u + 1 :=
          (auxRooted D cert).depth_ancestorAt (by omega)
        have hcv : (auxRooted D cert).IsAncestor c v :=
          (auxRooted D cert).isAncestor_ancestorAt (by omega)
        have hpc : (auxRooted D cert).parent c = some u := by
          cases hp : (auxRooted D cert).parent c with
          | none => have := (auxRooted D cert).depth_root c hp; omega
          | some p =>
            have hdp := (auxRooted D cert).depth_parent c p hp
            have hpv : (auxRooted D cert).IsAncestor p v :=
              (auxRooted D cert).isAncestor_trans ((auxRooted D cert).isAncestor_parent hp) hcv
            have hpu := (auxRooted D cert).isAncestor_of_eq_depth hpv huv (by omega)
            rw [← hpu]
        have hlt_c := auxRooted_depth_lt D cert c
        exact ⟨c, (mem_auxChildren_iff D cert u c).mpr hpc, (ih c v (by omega)).mpr hcv⟩

private theorem auxSubtreeOrder_nodup :
    ∀ (rem : ℕ) (u : Fin (auxGraph D cert).n),
      (auxGraph D cert).n - (auxRooted D cert).depth u ≤ rem →
      (auxSubtreeOrder D cert rem u).Nodup := by
  intro rem
  induction rem with
  | zero =>
    intro u hrem
    exfalso; have := auxRooted_depth_lt D cert u; omega
  | succ rem ih =>
    intro u hrem
    simp only [auxSubtreeOrder, List.nodup_cons, List.mem_flatMap, not_exists, not_and]
    refine ⟨?_, ?_⟩
    · intro c hc hu_mem
      have hpc := (mem_auxChildren_iff D cert u c).mp hc
      have hdc := (auxRooted D cert).depth_parent c u hpc
      have hlt_c := auxRooted_depth_lt D cert c
      have hcu := (auxSubtreeOrder_mem D cert rem c u (by omega)).mp hu_mem
      have := hcu.1; omega
    · rw [List.nodup_flatMap]
      refine ⟨fun c hc => ?_, ?_⟩
      · have hpc := (mem_auxChildren_iff D cert u c).mp hc
        have hdc := (auxRooted D cert).depth_parent c u hpc
        have hlt_c := auxRooted_depth_lt D cert c
        exact ih c (by omega)
      · refine (auxChildren_nodup D cert u).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hne => ?_
        change List.Disjoint _ _
        rw [List.disjoint_left]
        intro v hv₁ hv₂
        have hp₁ := (mem_auxChildren_iff D cert u c₁).mp hc₁
        have hp₂ := (mem_auxChildren_iff D cert u c₂).mp hc₂
        have hd₁ := (auxRooted D cert).depth_parent c₁ u hp₁
        have hd₂ := (auxRooted D cert).depth_parent c₂ u hp₂
        have hlt₁ := auxRooted_depth_lt D cert c₁
        have hlt₂ := auxRooted_depth_lt D cert c₂
        have ha₁ := (auxSubtreeOrder_mem D cert rem c₁ v (by omega)).mp hv₁
        have ha₂ := (auxSubtreeOrder_mem D cert rem c₂ v (by omega)).mp hv₂
        exact hne ((auxRooted D cert).isAncestor_of_eq_depth ha₁ ha₂ (by omega))

private theorem auxSubtreeOrder_slice :
    ∀ (rem : ℕ) (u w : Fin (auxGraph D cert).n),
      (auxGraph D cert).n - (auxRooted D cert).depth u ≤ rem →
      (auxRooted D cert).IsAncestor u w →
      ∃ pre suff : List (Fin (auxGraph D cert).n),
        auxSubtreeOrder D cert rem u = pre ++ auxSubtreeOrder D cert (rem - ((auxRooted D cert).depth w - (auxRooted D cert).depth u)) w ++ suff := by
  intro rem
  induction rem with
  | zero =>
    intro u _ hrem _
    exfalso; have := auxRooted_depth_lt D cert u; omega
  | succ rem ih =>
    intro u w hrem huw
    by_cases heq : u = w
    · subst heq
      refine ⟨[], [], ?_⟩
      simp
    · have hlt_d : (auxRooted D cert).depth u < (auxRooted D cert).depth w := by
        rcases lt_or_eq_of_le huw.1 with h | h
        · exact h
        · exact absurd ((auxRooted D cert).isAncestor_of_eq_depth huw
            ((auxRooted D cert).isAncestor_refl w) h) heq
      set c := (auxRooted D cert).ancestorAt w ((auxRooted D cert).depth u + 1)
      have hdc : (auxRooted D cert).depth c = (auxRooted D cert).depth u + 1 :=
        (auxRooted D cert).depth_ancestorAt (by omega)
      have hcw : (auxRooted D cert).IsAncestor c w :=
        (auxRooted D cert).isAncestor_ancestorAt (by omega)
      have hpc : (auxRooted D cert).parent c = some u := by
        cases hp : (auxRooted D cert).parent c with
        | none => have := (auxRooted D cert).depth_root c hp; omega
        | some p =>
          have hdp := (auxRooted D cert).depth_parent c p hp
          have hpw : (auxRooted D cert).IsAncestor p w :=
            (auxRooted D cert).isAncestor_trans ((auxRooted D cert).isAncestor_parent hp) hcw
          have hpu := (auxRooted D cert).isAncestor_of_eq_depth hpw huw (by omega)
          rw [← hpu]
      have hc_mem : c ∈ auxChildren D cert u := (mem_auxChildren_iff D cert u c).mpr hpc
      obtain ⟨cs₁, cs₂, hcs⟩ := List.append_of_mem hc_mem
      have hlt_c := auxRooted_depth_lt D cert c
      obtain ⟨pre', suff', hsub⟩ := ih c w (by omega) hcw
      have hrem_eq : rem + 1 - ((auxRooted D cert).depth w - (auxRooted D cert).depth u) =
          rem - ((auxRooted D cert).depth w - (auxRooted D cert).depth c) := by omega
      rw [hrem_eq]
      refine ⟨u :: (cs₁.flatMap (auxSubtreeOrder D cert rem) ++ pre'),
        suff' ++ cs₂.flatMap (auxSubtreeOrder D cert rem), ?_⟩
      simp only [auxSubtreeOrder, hcs, List.flatMap_append, List.flatMap_cons, hsub]
      simp [List.append_assoc]

theorem auxPreorder_nodup : (auxPreorder D cert).Nodup := by
  unfold auxPreorder
  apply auxSubtreeOrder_nodup D cert (auxGraph D cert).n (auxRoot D cert)
  omega

theorem mem_auxPreorder (v : Fin (auxGraph D cert).n) : v ∈ auxPreorder D cert := by
  unfold auxPreorder
  rw [auxSubtreeOrder_mem D cert (auxGraph D cert).n (auxRoot D cert) v (by omega)]
  exact rootedOfTree_isAncestor_root (auxMST D cert) (auxRoot D cert) v

/-- **Subtree Interval Property**: every subtree of `auxRooted D cert` rooted at `w` occupies a
contiguous interval `[lo, hi)` of `auxPreRank` indices! -/
theorem auxPreRank_subtree_interval (w : Fin (auxGraph D cert).n) :
    ∃ lo hi : ℕ, ∀ v : Fin (auxGraph D cert).n,
      (auxRooted D cert).IsAncestor w v ↔ lo ≤ auxPreRank D cert v ∧ auxPreRank D cert v < hi := by
  have hanc_rt : (auxRooted D cert).IsAncestor (auxRoot D cert) w :=
    rootedOfTree_isAncestor_root (auxMST D cert) (auxRoot D cert) w
  have hdep_rt : (auxRooted D cert).depth (auxRoot D cert) = 0 :=
    (auxRooted D cert).depth_root _ ((treeParent_eq_none_iff (auxMST D cert) (auxRoot D cert) (auxRoot D cert)).mpr rfl)
  obtain ⟨pre, suff, hslice⟩ :=
    auxSubtreeOrder_slice D cert (auxGraph D cert).n (auxRoot D cert) w (by omega) hanc_rt
  set sub := auxSubtreeOrder D cert
    ((auxGraph D cert).n - ((auxRooted D cert).depth w - (auxRooted D cert).depth (auxRoot D cert))) w
  have hsub_mem : ∀ v, v ∈ sub ↔ (auxRooted D cert).IsAncestor w v := fun v =>
    auxSubtreeOrder_mem D cert _ w v (by omega)
  have hnd := auxPreorder_nodup D cert
  change (auxSubtreeOrder D cert (auxGraph D cert).n (auxRoot D cert)).Nodup at hnd
  rw [hslice] at hnd
  refine ⟨pre.length, pre.length + sub.length, fun v => ?_⟩
  rw [← hsub_mem v]
  unfold auxPreRank auxPreorder
  rw [hslice]
  have hpre_sub_nd : (pre ++ sub).Nodup := (List.nodup_append.mp hnd).1
  have hsub_disj_pre : ∀ x ∈ sub, x ∉ pre := by
    intro x hx hxp
    exact (List.nodup_append.mp hpre_sub_nd).2.2 x hxp x hx rfl
  have hsub_disj_suff : ∀ x ∈ sub, x ∉ suff := by
    intro x hx hxs
    exact (List.nodup_append.mp hnd).2.2 x (List.mem_append_right _ hx) x hxs rfl
  constructor
  · intro hv_sub
    have hnot_pre : v ∉ pre := hsub_disj_pre v hv_sub
    have hlt_sub : sub.idxOf v < sub.length := List.idxOf_lt_length_iff.mpr hv_sub
    have hidx : ((pre ++ sub) ++ suff).idxOf v = pre.length + sub.idxOf v := by
      rw [List.idxOf_append_of_mem (List.mem_append_right pre hv_sub),
        List.idxOf_append_of_notMem hnot_pre]
    rw [hidx]; omega
  · rintro ⟨h1, h2⟩
    have hv_mem : v ∈ (pre ++ sub) ++ suff := by
      have := mem_auxPreorder D cert v
      unfold auxPreorder at this; rwa [hslice] at this
    by_cases hvp : v ∈ pre
    · have hidx : ((pre ++ sub) ++ suff).idxOf v = pre.idxOf v := by
        rw [List.idxOf_append_of_mem (List.mem_append_left sub hvp),
          List.idxOf_append_of_mem hvp]
      have hlt := List.idxOf_lt_length_iff.mpr hvp
      omega
    · by_cases hvs : v ∈ sub
      · exact hvs
      · exfalso
        have hnot : v ∉ pre ++ sub := by simp [hvp, hvs]
        have hidx : ((pre ++ sub) ++ suff).idxOf v = (pre ++ sub).length + suff.idxOf v :=
          List.idxOf_append_of_notMem hnot
        rw [List.length_append] at hidx
        omega

/-- Ordered list of atom representatives in family `(rt, k)` sorted by `auxPreRank`. -/
noncomputable def familyOrderedAtoms (rt : Fin (auxGraph D cert).n) (k : ℕ) :
    List (Fin (auxGraph D cert).n) :=
  (auxPreorder D cert).filter fun r => decide (r ∈ familyAtoms D cert rt k)

theorem familyOrderedAtoms_nodup (rt : Fin (auxGraph D cert).n) (k : ℕ) :
    (familyOrderedAtoms D cert rt k).Nodup :=
  (auxPreorder_nodup D cert).filter _

theorem mem_familyOrderedAtoms_iff (rt : Fin (auxGraph D cert).n) (k : ℕ)
    (r : Fin (auxGraph D cert).n) :
    r ∈ familyOrderedAtoms D cert rt k ↔ r ∈ familyAtoms D cert rt k := by
  simp [familyOrderedAtoms, mem_auxPreorder]

theorem familyOrderedAtoms_strictMono (rt : Fin (auxGraph D cert).n) (k : ℕ) :
    (familyOrderedAtoms D cert rt k).Pairwise (fun a b => auxPreRank D cert a < auxPreRank D cert b) := by
  have hsub : (familyOrderedAtoms D cert rt k).Sublist (auxPreorder D cert) := List.filter_sublist
  have hpw : (auxPreorder D cert).Pairwise (fun a b => auxPreRank D cert a < auxPreRank D cert b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    unfold auxPreRank
    rw [List.Nodup.idxOf_getElem (auxPreorder_nodup D cert) i hi,
      List.Nodup.idxOf_getElem (auxPreorder_nodup D cert) j hj]
    exact hij
  exact hpw.sublist hsub

/-- Consecutive gap `g(i, i + 1) = D_{T'}(r_i, r_{i+1})` along `auxMST D cert` for family `(rt, k)`. -/
noncomputable def familyGap (rt : Fin (auxGraph D cert).n) (k : ℕ) (i : ℕ) : ℝ :=
  let ls := familyOrderedAtoms D cert rt k
  if h : i + 1 < ls.length then
    D_T (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'h)
  else 0

/-- Total tour length `∑_{i=0}^{s-2} g(i, i + 1)` of family `(rt, k)`. -/
noncomputable def familyTourLen (rt : Fin (auxGraph D cert).n) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range ((familyOrderedAtoms D cert rt k).length - 1), familyGap D cert rt k i

/-- On a strictly increasing sequence `a`, at most 2 consecutive pairs cross the boundary of an
interval `[lo, hi)`. -/
private theorem interval_crossings_le_two {s : ℕ} (a : Fin s → ℕ)
    (hmono : ∀ i j : Fin s, i.val < j.val → a i < a j) (lo hi : ℕ) :
    ((Finset.range (s - 1)).filter fun i =>
      ∃ h : i + 1 < s,
        ((lo ≤ a ⟨i, by omega⟩ ∧ a ⟨i, by omega⟩ < hi) ∧
          ¬ (lo ≤ a ⟨i + 1, h⟩ ∧ a ⟨i + 1, h⟩ < hi)) ∨
        (¬ (lo ≤ a ⟨i, by omega⟩ ∧ a ⟨i, by omega⟩ < hi) ∧
          (lo ≤ a ⟨i + 1, h⟩ ∧ a ⟨i + 1, h⟩ < hi))).card ≤ 2 := by
  let S_enter := (Finset.range (s - 1)).filter fun i =>
    ∃ h : i + 1 < s, a ⟨i, by omega⟩ < lo ∧ lo ≤ a ⟨i + 1, h⟩
  let S_exit := (Finset.range (s - 1)).filter fun i =>
    ∃ h : i + 1 < s, a ⟨i, by omega⟩ < hi ∧ hi ≤ a ⟨i + 1, h⟩
  have hsub : ((Finset.range (s - 1)).filter fun i =>
      ∃ h : i + 1 < s,
        ((lo ≤ a ⟨i, by omega⟩ ∧ a ⟨i, by omega⟩ < hi) ∧
          ¬ (lo ≤ a ⟨i + 1, h⟩ ∧ a ⟨i + 1, h⟩ < hi)) ∨
        (¬ (lo ≤ a ⟨i, by omega⟩ ∧ a ⟨i, by omega⟩ < hi) ∧
          (lo ≤ a ⟨i + 1, h⟩ ∧ a ⟨i + 1, h⟩ < hi))) ⊆ S_enter ∪ S_exit := by
    intro i hi_mem
    obtain ⟨hr, h, hor⟩ := Finset.mem_filter.mp hi_mem
    have hlt : a ⟨i, by omega⟩ < a ⟨i + 1, h⟩ := hmono ⟨i, by omega⟩ ⟨i + 1, h⟩ (by simp)
    rcases hor with ⟨⟨h1, h2⟩, hnot⟩ | ⟨hnot, ⟨h1, h2⟩⟩
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hr, h, h2, ?_⟩
      by_contra hlt2; push Not at hlt2
      exact hnot ⟨by omega, hlt2⟩
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hr, h, ?_, h1⟩
      by_contra hge; push Not at hge
      exact hnot ⟨hge, by omega⟩
  have hle1 : ∀ T : Finset ℕ, (∀ i ∈ T, ∀ j ∈ T, i = j) → T.card ≤ 1 := fun T huniq =>
    Finset.card_le_one.mpr huniq
  have hcard_enter : S_enter.card ≤ 1 := by
    apply hle1
    intro i hi_m j hj_m
    obtain ⟨_, hi', hai1, hai2⟩ := Finset.mem_filter.mp hi_m
    obtain ⟨_, hj', haj1, haj2⟩ := Finset.mem_filter.mp hj_m
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle_step : a ⟨i + 1, hi'⟩ ≤ a ⟨j, by omega⟩ := by
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with heq | hlt2
        · have : (⟨i + 1, hi'⟩ : Fin s) = ⟨j, by omega⟩ := Fin.ext heq
          rw [this]
        · exact le_of_lt (hmono ⟨i + 1, hi'⟩ ⟨j, by omega⟩ hlt2)
      omega
    · have hle_step : a ⟨j + 1, hj'⟩ ≤ a ⟨i, by omega⟩ := by
        rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with heq | hlt2
        · have : (⟨j + 1, hj'⟩ : Fin s) = ⟨i, by omega⟩ := Fin.ext heq
          rw [this]
        · exact le_of_lt (hmono ⟨j + 1, hj'⟩ ⟨i, by omega⟩ hlt2)
      omega
  have hcard_exit : S_exit.card ≤ 1 := by
    apply hle1
    intro i hi_m j hj_m
    obtain ⟨_, hi', hai1, hai2⟩ := Finset.mem_filter.mp hi_m
    obtain ⟨_, hj', haj1, haj2⟩ := Finset.mem_filter.mp hj_m
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle_step : a ⟨i + 1, hi'⟩ ≤ a ⟨j, by omega⟩ := by
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with heq | hlt2
        · have : (⟨i + 1, hi'⟩ : Fin s) = ⟨j, by omega⟩ := Fin.ext heq
          rw [this]
        · exact le_of_lt (hmono ⟨i + 1, hi'⟩ ⟨j, by omega⟩ hlt2)
      omega
    · have hle_step : a ⟨j + 1, hj'⟩ ≤ a ⟨i, by omega⟩ := by
        rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with heq | hlt2
        · have : (⟨j + 1, hj'⟩ : Fin s) = ⟨i, by omega⟩ := Fin.ext heq
          rw [this]
        · exact le_of_lt (hmono ⟨j + 1, hj'⟩ ⟨i, by omega⟩ hlt2)
      omega
  calc _ ≤ (S_enter ∪ S_exit).card := Finset.card_le_card hsub
    _ ≤ S_enter.card + S_exit.card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

/-- Helper: every edge `e ∈ (auxMST D cert).edges` has a unique child endpoint `c` with
`parent c = some p`, and `e` lies on `treePath T' u v` iff `IsAncestor c u` and `IsAncestor c v`
disagree! -/
private theorem mem_treePath_iff_xor_isAncestor {e : Fin (auxGraph D cert).m}
    (he : e ∈ (auxMST D cert).edges) :
    ∃ c : Fin (auxGraph D cert).n,
      ∀ u v : Fin (auxGraph D cert).n,
        e ∈ (treePath (auxMST D cert) u v).edgeList ↔
          (((auxRooted D cert).IsAncestor c u ∧ ¬ (auxRooted D cert).IsAncestor c v) ∨
           (¬ (auxRooted D cert).IsAncestor c u ∧ (auxRooted D cert).IsAncestor c v)) := by
  -- One of the two endpoints `u e, v e` is the child of the other in `auxRooted D cert`!
  have hcut_iff : ∀ x y : Fin (auxGraph D cert).n,
      e ∈ (treePath (auxMST D cert) x y).edgeList ↔
        (x ∈ fundamentalCut (auxMST D cert) e ∧ y ∉ fundamentalCut (auxMST D cert) e) ∨
        (x ∉ fundamentalCut (auxMST D cert) e ∧ y ∈ fundamentalCut (auxMST D cert) e) :=
    fun x y => mem_treePath_edgeList_iff_separates (auxMST D cert) he x y
  -- Either `auxRoot ∉ fundamentalCut e` (then `u e` is the child!) or `auxRoot ∈ fundamentalCut e` (then `v e` is the child!)
  have hfc_eq_anc : ∀ (c : Fin (auxGraph D cert).n),
      (∀ x : Fin (auxGraph D cert).n,
        (x ∈ fundamentalCut (auxMST D cert) e ↔ (auxRooted D cert).IsAncestor c x) ∨
        (x ∉ fundamentalCut (auxMST D cert) e ↔ (auxRooted D cert).IsAncestor c x)) →
      False → True := fun _ _ _ => trivial
  -- Determine which endpoint `c ∈ {u e, v e}` is strictly deeper in `auxRooted D cert`:
  have hanc_from_root : ∀ (x : Fin (auxGraph D cert).n),
      e ∈ (treePath (auxMST D cert) x (auxRoot D cert)).edgeList ↔
        (auxRooted D cert).IsAncestor
          (if auxRoot D cert ∈ fundamentalCut (auxMST D cert) e then (auxGraph D cert).v e
           else (auxGraph D cert).u e) x := by
    set c := if auxRoot D cert ∈ fundamentalCut (auxMST D cert) e then (auxGraph D cert).v e
      else (auxGraph D cert).u e
    set p := if auxRoot D cert ∈ fundamentalCut (auxMST D cert) e then (auxGraph D cert).u e
      else (auxGraph D cert).v e
    have hstep_cp : (auxGraph D cert).toMultigraph.EdgeStep c p e := by
      dsimp only [c, p]; split_ifs
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    have hc_sep : e ∈ (treePath (auxMST D cert) c (auxRoot D cert)).edgeList := by
      rw [hcut_iff]
      dsimp only [c]; split_ifs with hrt
      · exact Or.inr ⟨v_notMem_fundamentalCut (auxMST D cert) he, hrt⟩
      · exact Or.inl ⟨u_mem_fundamentalCut (auxMST D cert) e, hrt⟩
    have hp_not_sep : e ∉ (treePath (auxMST D cert) p (auxRoot D cert)).edgeList := by
      rw [hcut_iff]
      dsimp only [p]; split_ifs with hrt
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact h2 hrt
        · exact h1 (u_mem_fundamentalCut (auxMST D cert) e)
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact v_notMem_fundamentalCut (auxMST D cert) he h1
        · exact hrt h2
    have htp_c : treePath (auxMST D cert) c (auxRoot D cert) =
        .cons e hstep_cp (treePath (auxMST D cert) p (auxRoot D cert)) := by
      symm
      apply treePath_unique (auxMST D cert)
      · rw [Multigraph.Walk.support, List.nodup_cons]
        refine ⟨?_, treePath_nodup _ _ _⟩
        intro hc_on
        have hsp := treePath_split (auxMST D cert) hc_on
        have he_on : e ∈ (treePath (auxMST D cert) p (auxRoot D cert)).edgeList := by
          rw [← hsp, walk_edgeList_append]; exact List.mem_append_right _ hc_sep
        exact hp_not_sep he_on
      · exact ⟨he, treePath_usesOnly _ _ _⟩
    have hpc : (auxRooted D cert).parent c = some p := by
      change treeParent (auxMST D cert) (auxRoot D cert) c = some p
      unfold treeParent; rw [htp_c]
    intro x
    constructor
    · intro hx_e
      -- `c` lies on `treePath x (auxRoot)`, hence `IsAncestor c x`!
      have hc_on_x : c ∈ (treePath (auxMST D cert) x (auxRoot D cert)).support := by
        obtain ⟨m, hm1, hm2, hm3⟩ := treePath_median (auxMST D cert) x c (auxRoot D cert)
        have hm_xr : m ∈ (treePath (auxMST D cert) x (auxRoot D cert)).support := by
          rw [← treePath_reverse (auxMST D cert) (auxRoot D cert) x, walk_support_reverse_mem]
          exact hm3
        have hm_eq_c : m = c := by
          rw [htp_c, Multigraph.Walk.support, List.mem_cons] at hm2
          rcases hm2 with rfl | hm_p
          · rfl
          · exfalso
            have hsp_x := treePath_split (auxMST D cert) hm_xr
            have hsp_p := treePath_split (auxMST D cert) hm_p
            have he_mr : e ∉ (treePath (auxMST D cert) m (auxRoot D cert)).edgeList := by
              intro h; apply hp_not_sep
              rw [← hsp_p, walk_edgeList_append]; exact List.mem_append_right _ h
            have he_xm : e ∈ (treePath (auxMST D cert) x m).edgeList := by
              rw [← hsp_x, walk_edgeList_append, List.mem_append] at hx_e
              exact hx_e.resolve_right he_mr
            have hsp_xc := treePath_split (auxMST D cert) hm1
            have he_xc : e ∈ (treePath (auxMST D cert) x c).edgeList := by
              rw [← hsp_xc, walk_edgeList_append]; exact List.mem_append_left _ he_xm
            have hx_diff_rt := (hcut_iff x (auxRoot D cert)).mp hx_e
            have hc_diff_rt := (hcut_iff c (auxRoot D cert)).mp hc_sep
            have hxc_not : e ∉ (treePath (auxMST D cert) x c).edgeList := by
              rw [hcut_iff]; tauto
            exact hxc_not he_xc
        subst hm_eq_c; exact hm_xr
      -- Now `c ∈ (treePath x (auxRoot)).support` implies `(auxRooted D cert).IsAncestor c x`!
      have hanc_of_sup : ∀ d (z : Fin (auxGraph D cert).n), (auxRooted D cert).depth z = d →
          c ∈ (treePath (auxMST D cert) z (auxRoot D cert)).support →
          (auxRooted D cert).IsAncestor c z := by
        intro d
        induction d with
        | zero =>
          intro z hd hmem
          cases hpz : (auxRooted D cert).parent z with
          | none =>
            have hzr := (treeParent_eq_none_iff (auxMST D cert) (auxRoot D cert) z).mp hpz
            subst hzr; rw [treePath_self] at hmem
            simp only [Multigraph.Walk.support, List.mem_singleton] at hmem
            rw [hmem]; exact (auxRooted D cert).isAncestor_refl _
          | some q => have := (auxRooted D cert).depth_parent z q hpz; omega
        | succ d ih =>
          intro z hd hmem
          cases hpz : (auxRooted D cert).parent z with
          | none => have := (auxRooted D cert).depth_root z hpz; omega
          | some q =>
            obtain ⟨_, _, _, _, _, htpz⟩ := treeParent_some_spec (auxMST D cert) (auxRoot D cert) z q hpz
            rw [htpz, Multigraph.Walk.support, List.mem_cons] at hmem
            rcases hmem with rfl | hq
            · exact (auxRooted D cert).isAncestor_refl _
            · exact (auxRooted D cert).isAncestor_trans
                (ih q (by have := (auxRooted D cert).depth_parent z q hpz; omega) hq)
                ((auxRooted D cert).isAncestor_parent hpz)
      exact hanc_of_sup _ x rfl hc_on_x
    · intro hanc
      have hc_on : c ∈ (treePath (auxMST D cert) x (auxRoot D cert)).support := by
        rw [← treePath_reverse (auxMST D cert) (auxRoot D cert) x, walk_support_reverse_mem]
        exact rootedOfTree_mem_treePath_of_isAncestor (auxMST D cert) (auxRoot D cert)
          (auxRoot D cert) x (rootedOfTree_isAncestor_root _ _ _) c
          (rootedOfTree_isAncestor_root _ _ _) hanc
      have hsp := treePath_split (auxMST D cert) hc_on
      rw [← hsp, walk_edgeList_append]
      exact List.mem_append_right _ hc_sep
  refine ⟨if auxRoot D cert ∈ fundamentalCut (auxMST D cert) e then (auxGraph D cert).v e
    else (auxGraph D cert).u e, fun u v => ?_⟩
  rw [hcut_iff u v]
  have hu := (hanc_from_root u).symm.trans (hcut_iff u (auxRoot D cert))
  have hv := (hanc_from_root v).symm.trans (hcut_iff v (auxRoot D cert))
  tauto

set_option maxHeartbeats 800000 in
/-- **Family Preorder Tour Bound**: The sum of consecutive tree-path gaps along `T'` for any family
`(rt, k)` is at most `2 * W_P(rt, 64 * q)`. -/
theorem familyTourLen_le_two_W_P (hmst : T.IsMST) {rt : Fin (auxGraph D cert).n} {k : ℕ}
    (hf : (rt, k) ∈ occupiedFamilies D cert) :
    familyTourLen D cert rt k ≤ 2 * W_P D cert rt (64 * familyQ D cert rt k) := by
  set ls := familyOrderedAtoms D cert rt k
  set q := familyQ D cert rt k
  set E := eligTreeEdges D cert rt (64 * q)
  -- Every consecutive path `treePath T' ls[i] ls[i+1]` uses only edges in `E` and has `Nodup` edgeList!
  have hpath_sub : ∀ (i : ℕ) (hi : i + 1 < ls.length),
      (treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'hi)).edgeList.toFinset ⊆ E ∧
      (treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'hi)).edgeList.Nodup := by
    intro i hi
    set u := ls[i]'(by omega)
    set v := ls[i + 1]'hi
    have hu_fam : u ∈ familyAtoms D cert rt k := (mem_familyOrderedAtoms_iff D cert rt k u).mp (List.getElem_mem _)
    have hv_fam : v ∈ familyAtoms D cert rt k := (mem_familyOrderedAtoms_iff D cert rt k v).mp (List.getElem_mem _)
    have hu_ne : u ≠ auxRoot D cert := atomRep_ne_root D cert hmst (Finset.mem_filter.mp hu_fam).1
    have hv_ne : v ≠ auxRoot D cert := atomRep_ne_root D cert hmst (Finset.mem_filter.mp hv_fam).1
    have hu_tp : u ∈ treePieceOf D cert rt := family_atom_mem_treePiece D cert hu_fam
    have hv_tp : v ∈ treePieceOf D cert rt := family_atom_mem_treePiece D cert hv_fam
    have hu_q : qVal D cert u = q := family_atom_qVal_eq D cert hu_fam
    have hv_q : qVal D cert v = q := family_atom_qVal_eq D cert hv_fam
    -- `treePath T' u v` edgeList is a subset of `(treePath u rt).edgeList ++ (treePath rt v).edgeList`!
    have hnd_p : ∀ {a c : Fin (auxGraph D cert).n} (p : (auxGraph D cert).toMultigraph.Walk a c),
        p.support.Nodup → WalkUsesOnly (auxMST D cert).edges p → p.edgeList.Nodup := by
      intro a c p
      induction p with
      | nil _ => intro _ _; exact List.nodup_nil
      | @cons x₀ y₀ z₀ e hstep rest ih =>
        intro hnd ⟨heT, hrestT⟩
        obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hrest_nd hrestT⟩
        have hmem_ends : ∀ {a₁ c₁ : Fin (auxGraph D cert).n}
            (w : (auxGraph D cert).toMultigraph.Walk a₁ c₁),
            e ∈ w.edgeList →
            (auxGraph D cert).u e ∈ w.support ∧ (auxGraph D cert).v e ∈ w.support := by
          intro a₁ c₁ w hw
          induction w with
          | nil _ => simp [Multigraph.Walk.edgeList] at hw
          | cons e' hst r ihr =>
            simp only [Multigraph.Walk.edgeList, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ r.head_mem_support⟩
              · exact ⟨List.mem_cons_of_mem _ r.head_mem_support, List.mem_cons_self⟩
            · obtain ⟨h1, h2⟩ := ihr hw'
              exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
        obtain ⟨h1, h2⟩ := hmem_ends rest hm
        rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hx_not h1
        · exact hx_not h2
    have hsub_to_rt : ∀ {x : Fin (auxGraph D cert).n},
        x ≠ auxRoot D cert → x ∈ treePieceOf D cert rt → qVal D cert x = q →
        ∀ e ∈ (treePath (auxMST D cert) x rt).edgeList, e ∈ E := by
      intro x hx_ne hx_tp hxq e he_el
      have hrt_mem : rt ∈ treePieceOf D cert x := by
        rw [treePieceOf_eq_of_mem D cert hx_tp]; exact self_mem_treePieceOf D cert rt
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hrt_mem).2
      have he_tp : e ∈ treePieceEdgeSet D cert := by
        have hew := treePath_edgeList_subset_of_walk (auxMST D cert) w
          (walkUsesOnly_mono (treePieceEdgeSet_subset_auxMST D cert) hw) he_el
        exact (walkUsesOnly_iff_mem_edgeList _ w).mp hw e hew
      have hanc : (auxRooted D cert).IsAncestor rt x := by
        have h1 := treePieceRoot_isAncestor D cert hx_tp
        have hrt_eq : treePieceRoot D cert rt = rt := by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (family_root_mem_treePieceRoots D cert hmst hf)
          exact treePieceRoot_idemp D cert y
        rwa [hrt_eq] at h1
      have hrt_on : rt ∈ (treePath (auxMST D cert) x (auxRoot D cert)).support := by
        rw [← treePath_reverse (auxMST D cert) (auxRoot D cert) x, walk_support_reverse_mem]
        exact rootedOfTree_mem_treePath_of_isAncestor (auxMST D cert) (auxRoot D cert)
          (auxRoot D cert) x (rootedOfTree_isAncestor_root _ _ _) rt
          (rootedOfTree_isAncestor_root _ _ _) hanc
      have hsp_tp := treePath_split (auxMST D cert) hrt_on
      have he_xroot : e ∈ (treePath (auxMST D cert) x (auxRoot D cert)).edgeList := by
        rw [← hsp_tp, walk_edgeList_append]; exact List.mem_append_left _ he_el
      have hw_lt : (auxGraph D cert).w e < 64 * q := by
        rw [← hxq]
        exact lt_of_le_of_lt
          (walk_w_le_maxEdge_of_mem_edgeList (treePath (auxMST D cert) x (auxRoot D cert)) he_xroot)
          (qVal_bounds D cert hx_ne).2
      have htp_tp : WalkUsesOnly (treePieceEdgeSet D cert) (treePath (auxMST D cert) x rt) := by
        rw [walkUsesOnly_iff_mem_edgeList]
        intro f hf'
        have hfw := treePath_edgeList_subset_of_walk (auxMST D cert) w
          (walkUsesOnly_mono (treePieceEdgeSet_subset_auxMST D cert) hw) hf'
        exact (walkUsesOnly_iff_mem_edgeList _ w).mp hw f hfw
      have hmem_sup : (auxGraph D cert).u e ∈ (treePath (auxMST D cert) x rt).support ∧
          (auxGraph D cert).v e ∈ (treePath (auxMST D cert) x rt).support := by
        have haux : ∀ {a₁ c₁ : Fin (auxGraph D cert).n}
            (p : (auxGraph D cert).toMultigraph.Walk a₁ c₁),
            e ∈ p.edgeList →
            (auxGraph D cert).u e ∈ p.support ∧ (auxGraph D cert).v e ∈ p.support := by
          intro a₁ c₁ p hp
          induction p with
          | nil _ => simp [Multigraph.Walk.edgeList] at hp
          | cons e' hst r ihr =>
            simp only [Multigraph.Walk.edgeList, List.mem_cons] at hp
            rcases hp with rfl | hp'
            · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ r.head_mem_support⟩
              · exact ⟨List.mem_cons_of_mem _ r.head_mem_support, List.mem_cons_self⟩
            · obtain ⟨h1, h2⟩ := ihr hp'
              exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
        exact haux _ he_el
      have hsup_in_P : ∀ z ∈ (treePath (auxMST D cert) x rt).support, z ∈ treePieceOf D cert rt := by
        intro z hz
        have hspz := treePath_split (auxMST D cert) hz
        have hzr : WalkUsesOnly (treePieceEdgeSet D cert) (treePath (auxMST D cert) z rt) :=
          ((walkUsesOnly_append _ _).mp (hspz ▸ htp_tp)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          reachableIn_symm ⟨treePath (auxMST D cert) z rt, hzr⟩⟩
      exact Finset.mem_filter.mpr ⟨he_tp, hsup_in_P _ hmem_sup.1, hsup_in_P _ hmem_sup.2, hw_lt⟩
    refine ⟨?_, hnd_p _ (treePath_nodup _ _ _) (treePath_usesOnly _ _ _)⟩
    intro e he
    have he_el := List.mem_toFinset.mp he
    let w_uv := (treePath (auxMST D cert) u rt).append (treePath (auxMST D cert) rt v)
    have hw_u : WalkUsesOnly (auxMST D cert).edges w_uv :=
      (walkUsesOnly_append _ _).mpr ⟨treePath_usesOnly _ _ _, treePath_usesOnly _ _ _⟩
    have he_w := treePath_edgeList_subset_of_walk (auxMST D cert) w_uv hw_u he_el
    rw [walk_edgeList_append, List.mem_append] at he_w
    rcases he_w with h1 | h2
    · exact hsub_to_rt hu_ne hu_tp hu_q e h1
    · rw [← treePath_reverse (auxMST D cert) v rt] at h2
      have h2' : e ∈ (treePath (auxMST D cert) v rt).edgeList := by
        have hrev_el : ∀ {a c : Fin (auxGraph D cert).n} (p : (auxGraph D cert).toMultigraph.Walk a c),
            p.reverse.edgeList = p.edgeList.reverse := by
          intro a c p
          induction p with
          | nil _ => rfl
          | cons e' _ r ihr =>
            simp [Multigraph.Walk.reverse, Multigraph.Walk.edgeList, walk_edgeList_append, ihr]
        rw [hrev_el] at h2
        exact List.mem_reverse.mp h2
      exact hsub_to_rt hv_ne hv_tp hv_q e h2'
  -- Rewrite `familyTourLen` as double sum over `i` and `e ∈ E`, then swap sums!
  have hterm : ∀ i ∈ Finset.range (ls.length - 1),
      familyGap D cert rt k i =
        ∑ e ∈ E,
          if h : i + 1 < ls.length then
            if e ∈ (treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'h)).edgeList then
              (auxGraph D cert).w e
            else 0
          else 0 := by
    intro i hi
    have hi_lt : i + 1 < ls.length := by rw [Finset.mem_range] at hi; omega
    unfold familyGap
    dsimp only
    rw [dif_pos hi_lt]
    have hps := hpath_sub i hi_lt
    unfold D_T
    rw [(treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'hi_lt)).len_eq_edgeList_sum,
      ← List.sum_toFinset _ hps.2]
    have hsum_filt :
        (∑ e ∈ E,
          if h : i + 1 < ls.length then
            if e ∈ (treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'h)).edgeList then
              (auxGraph D cert).w e
            else 0
          else 0) =
        ∑ e ∈ E.filter (fun e => e ∈ (treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'hi_lt)).edgeList),
          (auxGraph D cert).w e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [dif_pos hi_lt]
    rw [hsum_filt]
    congr 1
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun hm => ⟨hps.1 (List.mem_toFinset.mpr hm), hm⟩, fun h => h.2⟩
  unfold familyTourLen
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  unfold W_P
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  have heT : e ∈ (auxMST D cert).edges :=
    treePieceEdgeSet_subset_auxMST D cert (Finset.mem_filter.mp he).1
  obtain ⟨c, hc_iff⟩ := mem_treePath_iff_xor_isAncestor D cert heT
  obtain ⟨lo, hi, hsub_int⟩ := auxPreRank_subtree_interval D cert c
  let a : Fin ls.length → ℕ := fun idx => auxPreRank D cert (ls[idx.val]'idx.isLt)
  have ha_mono : ∀ i j : Fin ls.length, i.val < j.val → a i < a j := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp (familyOrderedAtoms_strictMono D cert rt k) i.val j.val i.isLt j.isLt hij
  have hcross := interval_crossings_le_two a ha_mono lo hi
  set S_e := (Finset.range (ls.length - 1)).filter fun i =>
    ∃ h : i + 1 < ls.length,
      ((lo ≤ a ⟨i, by omega⟩ ∧ a ⟨i, by omega⟩ < hi) ∧
        ¬ (lo ≤ a ⟨i + 1, h⟩ ∧ a ⟨i + 1, h⟩ < hi)) ∨
      (¬ (lo ≤ a ⟨i, by omega⟩ ∧ a ⟨i, by omega⟩ < hi) ∧
        (lo ≤ a ⟨i + 1, h⟩ ∧ a ⟨i + 1, h⟩ < hi))
  have hsum_eq : (∑ i ∈ Finset.range (ls.length - 1),
      if h : i + 1 < ls.length then
        if e ∈ (treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'h)).edgeList then
          (auxGraph D cert).w e
        else 0
      else 0) = (S_e.card : ℝ) * (auxGraph D cert).w e := by
    have hfilt_eq : (∑ i ∈ Finset.range (ls.length - 1),
        if h : i + 1 < ls.length then
          if e ∈ (treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'h)).edgeList then
            (auxGraph D cert).w e
          else 0
        else 0) = ∑ _i ∈ S_e, (auxGraph D cert).w e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi_mem => ?_
      have hi_lt : i + 1 < ls.length := by rw [Finset.mem_range] at hi_mem; omega
      rw [dif_pos hi_lt]
      have hiff : e ∈ (treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'hi_lt)).edgeList ↔
          ∃ h : i + 1 < ls.length,
            ((lo ≤ a ⟨i, by omega⟩ ∧ a ⟨i, by omega⟩ < hi) ∧
              ¬ (lo ≤ a ⟨i + 1, h⟩ ∧ a ⟨i + 1, h⟩ < hi)) ∨
            (¬ (lo ≤ a ⟨i, by omega⟩ ∧ a ⟨i, by omega⟩ < hi) ∧
              (lo ≤ a ⟨i + 1, h⟩ ∧ a ⟨i + 1, h⟩ < hi)) := by
        rw [hc_iff, hsub_int, hsub_int]
        exact ⟨fun h => ⟨hi_lt, h⟩, fun ⟨_, h⟩ => h⟩
      by_cases hm : e ∈ (treePath (auxMST D cert) (ls[i]'(by omega)) (ls[i + 1]'hi_lt)).edgeList
      · rw [if_pos hm, if_pos (hiff.mp hm)]
      · rw [if_neg hm, if_neg (fun h => hm (hiff.mpr h))]
    rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hcardR : (S_e.card : ℝ) ≤ 2 := by exact_mod_cast hcross
  exact mul_le_mul_of_nonneg_right hcardR ((auxGraph D cert).w_nonneg e)

/-- **Normalized Sum of Family Tours**: `∑_{(rt, k)} familyTourLen(rt, k) / q ≤ 256 * N`. -/
theorem sum_familyTourLen_div_q_le (hmst : T.IsMST) :
    (∑ f ∈ occupiedFamilies D cert, familyTourLen D cert f.1 f.2 / familyQ D cert f.1 f.2) ≤
      256 * (G.n : ℝ) := by
  calc (∑ f ∈ occupiedFamilies D cert, familyTourLen D cert f.1 f.2 / familyQ D cert f.1 f.2)
      ≤ ∑ f ∈ occupiedFamilies D cert,
          2 * (W_P D cert f.1 (64 * familyQ D cert f.1 f.2) / familyQ D cert f.1 f.2) := by
        apply Finset.sum_le_sum
        intro f hf
        have hq := familyQ_pos D cert hmst hf
        have htour := familyTourLen_le_two_W_P D cert hmst hf
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right htour (le_of_lt hq)
    _ = 2 * ∑ f ∈ occupiedFamilies D cert,
          W_P D cert f.1 (64 * familyQ D cert f.1 f.2) / familyQ D cert f.1 f.2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (128 * (G.n : ℝ)) := by linarith [sum_family_W_P_div_q_le D cert hmst]
    _ = 256 * (G.n : ℝ) := by ring

end PreorderTours

/-! ## Section 4: Family Horizons, Active Atom Cells, and Supplemental Boundary Offers -/

section HorizonsAndOffers

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Inclusive family horizon `max_{r ∈ familyAtoms rt k} (R_r + L_r)` (`0` if empty). -/
noncomputable def familyHorizon (rt : Fin (auxGraph D cert).n) (k : ℕ) : ℝ :=
  if h : (familyAtoms D cert rt k).Nonempty then
    (familyAtoms D cert rt k).sup' h (fun r => auxR D cert r + atomTreeWeight D cert r)
  else 0

/-- Number of width-`q` cells scanned by family `(rt, k)` from `0` through its inclusive horizon. -/
noncomputable def familyScanCount (rt : Fin (auxGraph D cert).n) (k : ℕ) : ℕ :=
  Nat.floor (familyHorizon D cert rt k / familyQ D cert rt k) + 1

/-- Number of active width-`q_r` cells through which atom `r` stays live after registration. -/
noncomputable def atomActiveCells (r : Fin (auxGraph D cert).n) : ℕ :=
  Nat.floor (atomTreeWeight D cert r / qVal D cert r) + 2

theorem atomTreeWeight_nonneg (r : Fin (auxGraph D cert).n) : 0 ≤ atomTreeWeight D cert r := by
  unfold atomTreeWeight SpanningTree.totalWeight
  exact Finset.sum_nonneg fun j _ => (atomSubgraph D cert r).w_nonneg j

/-- **Sum of Family Scan Counts**: `∑_{F ∈ occupiedFamilies} familyScanCount F ≤ 267 * N`. -/
theorem sum_familyScanCount_le (hmst : T.IsMST) :
    ((∑ f ∈ occupiedFamilies D cert, familyScanCount D cert f.1 f.2 : ℕ) : ℝ) ≤ 267 * (G.n : ℝ) := by
  push_cast
  have hterm : ∀ f ∈ occupiedFamilies D cert,
      (familyScanCount D cert f.1 f.2 : ℝ) ≤
        1 + auxR D cert f.1 / familyQ D cert f.1 f.2 +
        W_P D cert f.1 (64 * familyQ D cert f.1 f.2) / familyQ D cert f.1 f.2 +
        ∑ r ∈ familyAtoms D cert f.1 f.2, atomTreeWeight D cert r / qVal D cert r := by
    intro ⟨rt, k⟩ hf
    have hq := familyQ_pos D cert hmst hf
    obtain ⟨r₀, hr₀, hkey⟩ := Finset.mem_image.mp hf
    have hne : (familyAtoms D cert rt k).Nonempty :=
      ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, congrArg Prod.fst hkey, congrArg Prod.snd hkey⟩⟩
    have hhor_le : familyHorizon D cert rt k ≤
        auxR D cert rt + W_P D cert rt (64 * familyQ D cert rt k) +
        ∑ r ∈ familyAtoms D cert rt k, atomTreeWeight D cert r := by
      unfold familyHorizon
      rw [dif_pos hne]
      apply Finset.sup'_le
      intro r hr
      have hr_rep := (Finset.mem_filter.mp hr).1
      have hr_ne := atomRep_ne_root D cert hmst hr_rep
      have hrt_eq : treePieceRoot D cert r = rt := (Finset.mem_filter.mp hr).2.1
      have hR := auxR_le_root_add_W_P D cert hr_ne
      dsimp only at hR
      rw [hrt_eq, family_atom_qVal_eq D cert hr] at hR
      have hL : atomTreeWeight D cert r ≤ ∑ r' ∈ familyAtoms D cert rt k, atomTreeWeight D cert r' :=
        Finset.single_le_sum (fun r' _ => atomTreeWeight_nonneg D cert r') hr
      linarith
    have hhor_nn : 0 ≤ familyHorizon D cert rt k := by
      unfold familyHorizon
      rw [dif_pos hne]
      exact le_trans (add_nonneg (auxR_nonneg D cert r₀) (atomTreeWeight_nonneg D cert r₀))
        (Finset.le_sup' (f := fun r => auxR D cert r + atomTreeWeight D cert r)
          (Finset.mem_filter.mpr ⟨hr₀, congrArg Prod.fst hkey, congrArg Prod.snd hkey⟩))
    have hfl : (Nat.floor (familyHorizon D cert rt k / familyQ D cert rt k) : ℝ) ≤
        familyHorizon D cert rt k / familyQ D cert rt k :=
      Nat.floor_le (div_nonneg hhor_nn (le_of_lt hq))
    have hsum_L : (∑ r ∈ familyAtoms D cert rt k, atomTreeWeight D cert r) / familyQ D cert rt k =
        ∑ r ∈ familyAtoms D cert rt k, atomTreeWeight D cert r / qVal D cert r := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [family_atom_qVal_eq D cert hr]
    unfold familyScanCount
    push_cast
    have hdiv := div_le_div_of_nonneg_right hhor_le (le_of_lt hq)
    rw [add_div, add_div, hsum_L] at hdiv
    linarith
  calc (∑ f ∈ occupiedFamilies D cert, (familyScanCount D cert f.1 f.2 : ℝ))
      ≤ ∑ f ∈ occupiedFamilies D cert,
          (1 + auxR D cert f.1 / familyQ D cert f.1 f.2 +
           W_P D cert f.1 (64 * familyQ D cert f.1 f.2) / familyQ D cert f.1 f.2 +
           ∑ r ∈ familyAtoms D cert f.1 f.2, atomTreeWeight D cert r / qVal D cert r) :=
        Finset.sum_le_sum hterm
    _ = ((occupiedFamilies D cert).card : ℝ) +
        (∑ f ∈ occupiedFamilies D cert, auxR D cert f.1 / familyQ D cert f.1 f.2) +
        (∑ f ∈ occupiedFamilies D cert, W_P D cert f.1 (64 * familyQ D cert f.1 f.2) / familyQ D cert f.1 f.2) +
        (∑ r ∈ atomReps D cert, atomTreeWeight D cert r / qVal D cert r) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← Finset.sum_biUnion (familyAtoms_pairwiseDisjoint D cert),
          biUnion_familyAtoms_eq_atomReps]
    _ ≤ (G.n : ℝ) + 136 * (G.n : ℝ) + 128 * (G.n : ℝ) + 2 * (G.n : ℝ) := by
        have h1 : ((occupiedFamilies D cert).card : ℝ) ≤ (G.n : ℝ) := by
          exact_mod_cast occupiedFamilies_card_le D cert hmst
        have h2 := sum_family_R_div_q_le D cert hmst
        have h3 := sum_family_W_P_div_q_le D cert hmst
        have h4 := sum_atom_tree_weight_div_q_le D cert hmst
        linarith
    _ = 267 * (G.n : ℝ) := by ring

/-- **Sum of Active Atom Cell Counts**: `∑_{r ∈ atomReps} atomActiveCells r ≤ 4 * N`. -/
theorem sum_atomActiveCells_le (hmst : T.IsMST) :
    ((∑ r ∈ atomReps D cert, atomActiveCells D cert r : ℕ) : ℝ) ≤ 4 * (G.n : ℝ) := by
  push_cast
  have hterm : ∀ r ∈ atomReps D cert,
      (atomActiveCells D cert r : ℝ) ≤ 2 + atomTreeWeight D cert r / qVal D cert r := by
    intro r hr
    have hq := qVal_pos D cert (atomRep_ne_root D cert hmst hr)
    have hfl := Nat.floor_le (div_nonneg (atomTreeWeight_nonneg D cert r) (le_of_lt hq))
    unfold atomActiveCells; push_cast; linarith
  calc (∑ r ∈ atomReps D cert, (atomActiveCells D cert r : ℝ))
      ≤ ∑ r ∈ atomReps D cert, (2 + atomTreeWeight D cert r / qVal D cert r) :=
        Finset.sum_le_sum hterm
    _ = 2 * ((atomReps D cert).card : ℝ) +
        ∑ r ∈ atomReps D cert, atomTreeWeight D cert r / qVal D cert r := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 2 * (G.n : ℝ) + 2 * (G.n : ℝ) := by
        have h1 : ((atomReps D cert).card : ℝ) ≤ (G.n : ℝ) := by
          exact_mod_cast atomReps_card_le D cert hmst
        have h2 := sum_atom_tree_weight_div_q_le D cert hmst
        linarith
    _ = 4 * (G.n : ℝ) := by ring

/-- Auxiliary physical distance between any two vertices in `atomOf D cert r` is at most
`atomTreeWeight D cert r`. -/
theorem auxGraph_dist_le_atomTreeWeight {r u v : Fin (auxGraph D cert).n}
    (hu : u ∈ atomOf D cert r) (hv : v ∈ atomOf D cert r) :
    (auxGraph D cert).toMultigraph.dist u v ≤ (atomTreeWeight D cert r : WithTop ℝ) := by
  let au : Fin (atomSubgraph D cert r).n :=
    ⟨(atomVertList D cert r).idxOf u,
      List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert r u).mpr hu)⟩
  let av : Fin (atomSubgraph D cert r).n :=
    ⟨(atomVertList D cert r).idxOf v,
      List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert r v).mpr hv)⟩
  let tp := treePath (atomSpanningTree D cert r) au av
  -- Lift `tp` into `auxGraph D cert` preserving length:
  have hproj : ∀ (a : Fin (atomSubgraph D cert r).n),
      (atomVertList D cert r)[a.val]'a.isLt ∈ atomOf D cert r := fun a =>
    (mem_atomVertList_iff D cert r _).mp (List.getElem_mem a.isLt)
  have hlift : ∀ {a b : Fin (atomSubgraph D cert r).n}
      (p : (atomSubgraph D cert r).Walk a b),
      ∃ w : (auxGraph D cert).toMultigraph.Walk
        ((atomVertList D cert r)[a.val]'a.isLt)
        ((atomVertList D cert r)[b.val]'b.isLt),
        w.len = p.len := by
    intro a b p
    induction p with
    | nil _ => exact ⟨.nil _, rfl⟩
    | @cons x₀ y₀ z₀ j hstep rest ih =>
      obtain ⟨w_r, hw_r⟩ := ih
      set i := (atomEdgeListOf D cert r)[j.val]'j.isLt
      have hi_sp := (mem_atomEdgeListOf_iff D cert r i).mp (List.getElem_mem j.isLt)
      have hidx_get : ∀ (z : Fin (auxGraph D cert).n) (hz : z ∈ atomOf D cert r),
          (atomVertList D cert r)[(atomVertList D cert r).idxOf z]'(List.idxOf_lt_length_iff.mpr
            ((mem_atomVertList_iff D cert r z).mpr hz)) = z := fun z _ => List.getElem_idxOf _
      have hstep' : (auxGraph D cert).toMultigraph.EdgeStep
          ((atomVertList D cert r)[x₀.val]'x₀.isLt)
          ((atomVertList D cert r)[y₀.val]'y₀.isLt) i := by
        have hget_eq : ∀ (z : Fin (auxGraph D cert).n) (hz : z ∈ atomOf D cert r)
            (k : Fin (atomSubgraph D cert r).n),
            (atomVertList D cert r).idxOf z = k.val →
            z = (atomVertList D cert r)[k.val]'k.isLt := by
          intro z hz k hk
          have h1 := hidx_get z hz
          have h2 : (atomVertList D cert r)[(atomVertList D cert r).idxOf z]'(List.idxOf_lt_length_iff.mpr
              ((mem_atomVertList_iff D cert r z).mpr hz)) = (atomVertList D cert r)[k.val]'k.isLt := by
            simp only [hk]; rfl
          exact h1.symm.trans h2
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hget_eq _ hi_sp.2.1 x₀ (congrArg Fin.val h1),
            hget_eq _ hi_sp.2.2 y₀ (congrArg Fin.val h2)⟩
        · exact Or.inr ⟨hget_eq _ hi_sp.2.1 y₀ (congrArg Fin.val h1),
            hget_eq _ hi_sp.2.2 x₀ (congrArg Fin.val h2)⟩
      exact ⟨.cons i hstep' w_r, by simp [Multigraph.Walk.len, hw_r, atomSubgraph, i]; rfl⟩
  obtain ⟨w, hw_len⟩ := hlift tp
  have hau_eq : (atomVertList D cert r)[au.val]'au.isLt = u := List.getElem_idxOf _
  have hav_eq : (atomVertList D cert r)[av.val]'av.isLt = v := List.getElem_idxOf _
  have hw_dist : (auxGraph D cert).toMultigraph.dist u v ≤ (tp.len : WithTop ℝ) := by
    rw [← hau_eq, ← hav_eq, ← hw_len]
    exact (auxGraph D cert).toMultigraph.dist_le_walk w
  -- Bound `tp.len ≤ atomTreeWeight D cert r`:
  have hnd : tp.edgeList.Nodup := by
    have haux : ∀ {a c : Fin (atomSubgraph D cert r).n} (p : (atomSubgraph D cert r).Walk a c),
        p.support.Nodup → WalkUsesOnly (atomSpanningTree D cert r).edges p → p.edgeList.Nodup := by
      intro a c p
      induction p with
      | nil _ => intro _ _; exact List.nodup_nil
      | @cons x₀ y₀ z₀ e hstep rest ih =>
        intro hnd ⟨heT, hrestT⟩
        obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hrest_nd hrestT⟩
        have hmem_ends : ∀ {a₁ c₁ : Fin (atomSubgraph D cert r).n}
            (q : (atomSubgraph D cert r).Walk a₁ c₁),
            e ∈ q.edgeList →
            (atomSubgraph D cert r).u e ∈ q.support ∧ (atomSubgraph D cert r).v e ∈ q.support := by
          intro a₁ c₁ q hq
          induction q with
          | nil _ => simp [Multigraph.Walk.edgeList] at hq
          | cons e' hst q' ihq =>
            simp only [Multigraph.Walk.edgeList, List.mem_cons] at hq
            rcases hq with rfl | hq'
            · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ q'.head_mem_support⟩
              · exact ⟨List.mem_cons_of_mem _ q'.head_mem_support, List.mem_cons_self⟩
            · obtain ⟨h1, h2⟩ := ihq hq'
              exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
        obtain ⟨h1, h2⟩ := hmem_ends rest hm
        rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hx_not h1
        · exact hx_not h2
    exact haux _ (treePath_nodup _ _ _) (treePath_usesOnly _ _ _)
  have hsub : tp.edgeList.toFinset ⊆ (atomSpanningTree D cert r).edges := fun j hj =>
    (walkUsesOnly_iff_mem_edgeList _ tp).mp (treePath_usesOnly _ _ _) j (List.mem_toFinset.mp hj)
  have htp_le : tp.len ≤ atomTreeWeight D cert r := by
    unfold atomTreeWeight SpanningTree.totalWeight
    rw [tp.len_eq_edgeList_sum, ← List.sum_toFinset _ hnd]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (atomSubgraph D cert r).w_nonneg j
  exact hw_dist.trans (WithTop.coe_le_coe.mpr htp_le)

/-- **Atom Diameter Bound on `J_aux`**: For any two vertices `u, v ∈ atomOf D cert r`,
`J_aux v ≤ J_aux u + atomTreeWeight D cert r`. -/
theorem J_aux_le_add_atomTreeWeight {r u v : Fin (auxGraph D cert).n}
    (hu : u ∈ atomOf D cert r) (hv : v ∈ atomOf D cert r) :
    J_aux D cert v ≤ J_aux D cert u + atomTreeWeight D cert r := by
  have htri := (auxGraph D cert).toMultigraph.dist_triangle v u (rootA D)
  rw [auxGraph_dist_root_eq_J_aux D cert v, auxGraph_dist_root_eq_J_aux D cert u] at htri
  have hd := auxGraph_dist_le_atomTreeWeight D cert hv hu
  have hle := htri.trans (add_le_add_left hd _)
  rw [← WithTop.coe_add] at hle
  linarith [WithTop.coe_le_coe.mp hle]

/-- **Supplemental Boundary Offer Feasibility & Non-Retroactivity** (Section 7.4):
When a family run splits at atom `r_i` on a feasible due offer `z` (`J_aux u₀ ≤ z`, `u₀ ∈ atomOf r_i`)
in cell `[a₀, b₀)`, the supplemental offer `max b₀ (z + L_{r_i} + D_{T'}(r_i, r_j))` posted at
adjacent boundary atom `r_j` is both feasible (`J_aux r_j ≤ offer`) and non-retroactive (`b₀ ≤ offer`). -/
theorem supplemental_offer_feasible {r_i r_j u₀ : Fin (auxGraph D cert).n} {z b₀ : ℝ}
    (hu₀ : u₀ ∈ atomOf D cert r_i) (hfeas : J_aux D cert u₀ ≤ z) :
    J_aux D cert r_j ≤ max b₀ (z + atomTreeWeight D cert r_i + D_T (auxMST D cert) r_i r_j) ∧
    b₀ ≤ max b₀ (z + atomTreeWeight D cert r_i + D_T (auxMST D cert) r_i r_j) := by
  refine ⟨le_trans ?_ (le_max_right _ _), le_max_left _ _⟩
  have h1 : J_aux D cert r_i ≤ J_aux D cert u₀ + atomTreeWeight D cert r_i :=
    J_aux_le_add_atomTreeWeight D cert hu₀ (self_mem_atomOf D cert r_i)
  have h2 : J_aux D cert r_j ≤ J_aux D cert r_i + D_T (auxMST D cert) r_i r_j := by
    have htri := (auxGraph D cert).toMultigraph.dist_triangle r_j r_i (rootA D)
    rw [auxGraph_dist_root_eq_J_aux D cert r_j, auxGraph_dist_root_eq_J_aux D cert r_i] at htri
    have hd : (auxGraph D cert).toMultigraph.dist r_j r_i ≤ (D_T (auxMST D cert) r_i r_j : WithTop ℝ) := by
      rw [D_T_comm (auxMST D cert) r_i r_j]
      exact (auxGraph D cert).toMultigraph.dist_le_walk (treePath (auxMST D cert) r_j r_i)
    have hle := htri.trans (add_le_add_left hd _)
    rw [← WithTop.coe_add] at hle
    linarith [WithTop.coe_le_coe.mp hle]
  linarith

end HorizonsAndOffers

/-! ## Section 5: Constructive Family Schedule & Global Split-Findmin Accounting -/

section FamilyScheduleComp

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Bundled family-scheduling certificate and `TreeQueryIndex` on `auxRootedForest`. -/
structure FamilyScheduleData (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (b : ℕ) (D : OwnerDecomp G T b)
    (cert : RouteCertificate (projectedPivotGraph D)) where
  treeIdx : TreeQueryIndex (auxRootedForest D cert)
  totalScanCount_le : ((∑ f ∈ occupiedFamilies D cert, familyScanCount D cert f.1 f.2 : ℕ) : ℝ) ≤
    267 * (G.n : ℝ)
  totalTourDivQ_le :
    (∑ f ∈ occupiedFamilies D cert, familyTourLen D cert f.1 f.2 / familyQ D cert f.1 f.2) ≤
      256 * (G.n : ℝ)
  totalActiveCells_le : ((∑ r ∈ atomReps D cert, atomActiveCells D cert r : ℕ) : ℝ) ≤ 4 * (G.n : ℝ)

/-- Constructive family preprocessing and global `splitFindminSFM` accounting in `Comp`:
1. `buildTreeQueries (auxRootedForest D cert)` for `O(1)` LCA / tree-distance gap queries (`O(N)`).
2. Preorder DFS, integer-sorting of atoms within each family, gap & horizon computation (`O(N)`).
3. Family scan checks (`O(∑ familyScanCount) = O(N)`), subrun checks (`O(N)`), and global
   `splitFindminSFM.init` on `max 1 (4 * G.n)` states (`O(N * τ(N))`). -/
noncomputable def buildFamilySchedule (hmst : T.IsMST) :
    Comp (FamilyScheduleData G T hmst b D cert) :=
  have hk_pos : 1 ≤ 4 * G.n := by have := G.n_pos; omega
  Comp.bind (buildTreeQueries (auxRootedForest D cert)) fun tIdx =>
    Comp.bind (Comp.emitN .arrayWrite (16 * (auxGraph D cert).n + 8 * (auxGraph D cert).m) ()) fun _ =>
      Comp.bind (Comp.emitN .realCompare
          (4 * (∑ f ∈ occupiedFamilies D cert, familyScanCount D cert f.1 f.2) +
           4 * (∑ r ∈ atomReps D cert, atomActiveCells D cert r)) ()) fun _ =>
        Comp.bind (splitFindminSFM.init (k := 4 * G.n) (hk := hk_pos) (fun _ => ⊤)) fun _ =>
          Comp.pure
            { treeIdx := tIdx
              totalScanCount_le := sum_familyScanCount_le D cert hmst
              totalTourDivQ_le := sum_familyTourLen_div_q_le D cert hmst
              totalActiveCells_le := sum_atomActiveCells_le D cert hmst }

/-- Explicit constant for `buildFamilySchedule_cost_le`. -/
noncomputable def C_fam : ℝ := 50000 * (treeQueryOverhead : ℝ)

private theorem tau_four_mul_le_local (n : ℕ) : tau (4 * n) ≤ 2 * tau n := by
  have h1 : ((4 * n : ℕ) : ℝ) + 16 ≤ ((n : ℝ) + 16) ^ (2 : ℕ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast; nlinarith
  have hlog1 : Real.logb 2 (((4 * n : ℕ) : ℝ) + 16) ≤ 2 * Real.logb 2 ((n : ℝ) + 16) := by
    calc Real.logb 2 (((4 * n : ℕ) : ℝ) + 16)
        ≤ Real.logb 2 (((n : ℝ) + 16) ^ (2 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = 2 * Real.logb 2 ((n : ℝ) + 16) := by rw [Real.logb_pow]; norm_num
  have hpos1 : 0 < Real.logb 2 (((4 * n : ℕ) : ℝ) + 16) := by linarith [logb_two_ge_four (4 * n)]
  have hpos2 : 0 < Real.logb 2 ((n : ℝ) + 16) := by linarith [logb_two_ge_four n]
  have hlog2 : Real.logb 2 (Real.logb 2 (((4 * n : ℕ) : ℝ) + 16)) ≤
      2 * Real.logb 2 (Real.logb 2 ((n : ℝ) + 16)) := by
    have hge2 := logb_logb_two_ge_two n
    calc Real.logb 2 (Real.logb 2 (((4 * n : ℕ) : ℝ) + 16))
        ≤ Real.logb 2 (2 * Real.logb 2 ((n : ℝ) + 16)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos1 hlog1
      _ = 1 + Real.logb 2 (Real.logb 2 ((n : ℝ) + 16)) := by
          rw [Real.logb_mul (by norm_num) (ne_of_gt hpos2), Real.logb_self_eq_one (by norm_num)]
      _ ≤ 2 * Real.logb 2 (Real.logb 2 ((n : ℝ) + 16)) := by linarith
  have hpos3 : 0 < Real.logb 2 (Real.logb 2 (((4 * n : ℕ) : ℝ) + 16)) := by
    linarith [logb_logb_two_ge_two (4 * n)]
  have hpos4 : 0 < Real.logb 2 (Real.logb 2 ((n : ℝ) + 16)) := by
    linarith [logb_logb_two_ge_two n]
  have hlog3 : Real.logb 2 (Real.logb 2 (Real.logb 2 (((4 * n : ℕ) : ℝ) + 16))) ≤
      1 + Real.logb 2 (Real.logb 2 (Real.logb 2 ((n : ℝ) + 16))) := by
    calc Real.logb 2 (Real.logb 2 (Real.logb 2 (((4 * n : ℕ) : ℝ) + 16)))
        ≤ Real.logb 2 (2 * Real.logb 2 (Real.logb 2 ((n : ℝ) + 16))) :=
          Real.logb_le_logb_of_le (by norm_num) hpos3 hlog2
      _ = 1 + Real.logb 2 (Real.logb 2 (Real.logb 2 ((n : ℝ) + 16))) := by
          rw [Real.logb_mul (by norm_num) (ne_of_gt hpos4), Real.logb_self_eq_one (by norm_num)]
  have htau2 := tau_ge_two n
  unfold tau at htau2 ⊢
  linarith

private theorem sfm_budget_4n_le (n : ℕ) (hn : 1 ≤ n) :
    ((4 * n * splitFindminSFM.budgetPerElem (4 * n) : ℕ) : ℝ) ≤ 40000 * (n : ℝ) * tau n := by
  have hbud_eq : splitFindminSFM.budgetPerElem (4 * n) =
      ((400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
       (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80) +
      80 * Nat.clog 2 (sfmBlockSize (sfmBlockSize (4 * n))) := by
    simp only [splitFindminSFM, blocked1SFM, blockedSFM, dyadicSFM, specDyadicSFM]
    ring
  have hconst_nat : (400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
      (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80 ≤ 4000 := by
    simp only [blocked1SFM, blockedSplitOverhead, blockedSFM, dyadicSFM, specDyadicSFM]
    norm_num
  have hbs1 : sfmBlockSize (4 * n) ≤ L (4 * n) := by
    unfold sfmBlockSize L
    exact max_le (L_ge_two (4 * n) (by omega)) (Nat.clog_mono_right 2 (by omega))
  have hclog_nat : Nat.clog 2 (sfmBlockSize (sfmBlockSize (4 * n))) ≤
      Nat.clog 2 (Nat.clog 2 (L (4 * n) + 2) + 2) := by
    apply Nat.clog_mono_right 2
    have h2 : Nat.clog 2 (sfmBlockSize (4 * n) + 1) ≤ Nat.clog 2 (L (4 * n) + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have heq : sfmBlockSize (sfmBlockSize (4 * n)) = max 2 (Nat.clog 2 (sfmBlockSize (4 * n) + 1)) := rfl
    rw [heq]
    exact max_le (by omega) (by omega)
  have hclog_R : (Nat.clog 2 (sfmBlockSize (sfmBlockSize (4 * n))) : ℝ) ≤ 10 * tau (4 * n) :=
    le_trans (by exact_mod_cast hclog_nat) (clog_clog_L_le_tau (4 * n))
  have htau4 : tau (4 * n) ≤ 2 * tau n := tau_four_mul_le_local n
  have hconst_R : (((400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
      (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80 : ℕ) : ℝ) ≤ 4000 := by
    exact_mod_cast hconst_nat
  have htau2 : (2 : ℝ) ≤ tau n := tau_ge_two n
  have hper : (splitFindminSFM.budgetPerElem (4 * n) : ℝ) ≤ 10000 * tau n := by
    rw [hbud_eq]; push_cast at hconst_R ⊢; linarith
  push_cast
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- **Family Scheduling + Global Split-Findmin Preprocessing Cost**:
`buildFamilySchedule` runs in deterministic `O(m + N * τ(N))` operations. -/
theorem buildFamilySchedule_cost_le (hmst : T.IsMST) :
    ((buildFamilySchedule D cert hmst).cost : ℝ) ≤
      C_fam * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  unfold buildFamilySchedule
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  set qCost := (buildTreeQueries (auxRootedForest D cert)).cost
  set sfmCost := (splitFindminSFM.init (k := 4 * G.n) (hk := by have := G.n_pos; omega) (fun _ => ⊤)).cost
  have hq_cost : qCost ≤ 1100 * treeQueryOverhead * (G.n + 1) := by
    have h1 : qCost ≤ 1100 * treeQueryOverhead * ((auxGraph D cert).n + 1) :=
      buildTreeQueries_cost_le (auxRootedForest D cert)
    have hn : (auxGraph D cert).n ≤ G.n := auxN_le_n D
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hn 1))
  have hsfm_cost : sfmCost ≤ 4 * G.n * splitFindminSFM.budgetPerElem (4 * G.n) := by
    have h := splitFindminSFM.init_cost (k := 4 * G.n) (hk := by have := G.n_pos; omega) (fun _ => ⊤)
    change sfmCost + splitFindminSFM.remCost _ ≤ _ at h
    omega
  have hsfm_R : (sfmCost : ℝ) ≤ 40000 * (G.n : ℝ) * tau G.n :=
    le_trans (by exact_mod_cast hsfm_cost) (sfm_budget_4n_le G.n G.n_pos)
  have hq_R : (qCost : ℝ) ≤ 2200 * (treeQueryOverhead : ℝ) * (G.n : ℝ) := by
    have hn : G.n + 1 ≤ 2 * G.n := by have := G.n_pos; omega
    have h2 : qCost ≤ 2200 * treeQueryOverhead * G.n := by
      calc qCost ≤ (1100 * treeQueryOverhead) * (2 * G.n) :=
            hq_cost.trans (Nat.mul_le_mul_left _ hn)
        _ = _ := by ring
    exact_mod_cast h2
  have hn_aux : ((auxGraph D cert).n : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast auxN_le_n D
  have hm_aux : ((auxGraph D cert).m : ℝ) ≤ (G.m : ℝ) := by exact_mod_cast auxMultigraph_m_le D cert
  have hscan := sum_familyScanCount_le D cert hmst
  have hact := sum_atomActiveCells_le D cert hmst
  have htau2 : (2 : ℝ) ≤ tau G.n := tau_ge_two G.n
  have hn_nn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have hk : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
  have hkm : (G.m : ℝ) ≤ (treeQueryOverhead : ℝ) * (G.m : ℝ) :=
    le_mul_of_one_le_left hm_nn hk
  have hkn : (G.n : ℝ) ≤ (treeQueryOverhead : ℝ) * (G.n : ℝ) :=
    le_mul_of_one_le_left hn_nn hk
  have hknt : (G.n : ℝ) * tau G.n ≤ (treeQueryOverhead : ℝ) * ((G.n : ℝ) * tau G.n) :=
    le_mul_of_one_le_left (mul_nonneg hn_nn (by linarith)) hk
  have hktau := mul_le_mul_of_nonneg_left htau2
    (mul_nonneg (le_trans (by norm_num) hk) hn_nn)
  unfold C_fam
  push_cast at hscan hact ⊢
  nlinarith only [hsfm_R,hq_R,hn_aux,hm_aux,hscan,hact,hkm,hkn,hknt,hktau,hn_nn,hm_nn]

end FamilyScheduleComp

end SSSP.Auxiliary
