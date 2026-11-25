import SSSP.Auxiliary.OctaveSpans

/-!
# Width Cells and Coarse-to-Fine Merging (Section 7.3: Lemma 7.4 / `lem:cells`)

Formalizes Lemma 7.4 (`lem:cells`) of Section 7.3 of the SSSP paper:
- Exact cell counts `cellCount c k = 2^(max uIdx - k)` per occupied `(C, q)` pair.
- Total cell count across all `(C, q)` is `≤ 528 * N = O(N)` via `W_P(64 q)` and geometric
  series bounds.
- Integer marker coordinates `pieceMarkerCoords` with total marker count `O(N)`.
- Constructive coarse-to-fine marker merge `mergeCoarseToFine` in `Comp` running in `O(N)` ops.
-/

set_option autoImplicit false

namespace SSSP.Auxiliary

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

/-! ## Section 3: Lemma 7.4 (`lem:cells`) — Width Cells and Coarse-to-Fine Merging -/

section LemmaCells

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Vertices in graph piece `C = graphPieceOf c` assigned to width index `k`. -/
noncomputable def pieceWidthVerts (c : Fin (auxGraph D cert).n) (k : ℕ) :
    Finset (Fin (auxGraph D cert).n) :=
  (graphPieceOf D cert c).filter fun v => qIdx D cert v = k

/-- Set of occupied width indices `k` in graph piece `C = graphPieceOf c`. -/
noncomputable def occupiedWidths (c : Fin (auxGraph D cert).n) : Finset ℕ :=
  (graphPieceOf D cert c).image (qIdx D cert)

theorem mem_occupiedWidths_iff (c : Fin (auxGraph D cert).n) (k : ℕ) :
    k ∈ occupiedWidths D cert c ↔ (pieceWidthVerts D cert c k).Nonempty := by
  simp only [occupiedWidths, Finset.mem_image, pieceWidthVerts, Finset.Nonempty, Finset.mem_filter]

/-- Number of width-`q` cells `[i * q, (i + 1) * q)` in `(C, k)` from `0` through
`max_{v ∈ C, qIdx v = k} U_v^+`. -/
noncomputable def cellCount (c : Fin (auxGraph D cert).n) (k : ℕ) : ℕ :=
  if (pieceWidthVerts D cert c k).Nonempty then
    2 ^ ((pieceWidthVerts D cert c k).sup (uIdx D cert) - k)
  else 0

theorem cellCount_pos_of_occupied {c : Fin (auxGraph D cert).n} {k : ℕ}
    (hk : k ∈ occupiedWidths D cert c) : 1 ≤ cellCount D cert c k := by
  have hne := (mem_occupiedWidths_iff D cert c k).mp hk
  simp only [cellCount, hne, ↓reduceIte]
  exact Nat.one_le_pow _ 2 (by norm_num)

/-- Eligible tree edges inside tree piece `P = treePieceOf rt` of weight strictly less than `B`. -/
noncomputable def eligTreeEdges (rt : Fin (auxGraph D cert).n) (B : ℝ) :
    Finset (Fin (auxGraph D cert).m) :=
  (treePieceEdgeSet D cert).filter fun i =>
    (auxGraph D cert).u i ∈ treePieceOf D cert rt ∧
    (auxGraph D cert).v i ∈ treePieceOf D cert rt ∧
    (auxGraph D cert).w i < B

/-- Total weight `W_P(B)` of eligible tree edges in `treePieceOf rt` of length `< B`. -/
noncomputable def W_P (rt : Fin (auxGraph D cert).n) (B : ℝ) : ℝ :=
  ∑ i ∈ eligTreeEdges D cert rt B, (auxGraph D cert).w i

/-- All tree-piece edges with both endpoints inside `treePieceOf rt`. -/
noncomputable def treePieceEdgesIn (rt : Fin (auxGraph D cert).n) :
    Finset (Fin (auxGraph D cert).m) :=
  (treePieceEdgeSet D cert).filter fun i =>
    (auxGraph D cert).u i ∈ treePieceOf D cert rt ∧
    (auxGraph D cert).v i ∈ treePieceOf D cert rt

/-- Every vertex `v ∈ treePieceOf rt` with `rt = treePieceRoot v` satisfies
`R_v ≤ R_rt + W_P(rt, 64 * q_v)`. -/
theorem auxR_le_root_add_W_P {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    let rt := treePieceRoot D cert v
    auxR D cert v ≤ auxR D cert rt + W_P D cert rt (64 * qVal D cert v) := by
  set rt := treePieceRoot D cert v
  have hrt_mem : rt ∈ treePieceOf D cert v := treePieceRoot_mem D cert v
  have hanc : (auxRooted D cert).IsAncestor rt v :=
    treePieceRoot_isAncestor D cert (self_mem_treePieceOf D cert v)
  have hrt_on : rt ∈ (treePath (auxMST D cert) v (auxRoot D cert)).support := by
    rw [← treePath_reverse (auxMST D cert) (auxRoot D cert) v, walk_support_reverse_mem]
    exact rootedOfTree_mem_treePath_of_isAncestor (auxMST D cert) (auxRoot D cert)
      (auxRoot D cert) v (rootedOfTree_isAncestor_root _ _ _) rt
      (rootedOfTree_isAncestor_root _ _ _) hanc
  have hsplit := D_T_eq_add_of_mem_treePath (auxMST D cert) hrt_on
  have hR_eq : auxR D cert v = D_T (auxMST D cert) v rt + auxR D cert rt := hsplit
  -- Every edge on `treePath T' v rt` is distinct (`Nodup`) and belongs to `eligTreeEdges rt (64 * qVal v)`!
  have hnd_edges : (treePath (auxMST D cert) v rt).edgeList.Nodup := by
    have haux : ∀ {a c : Fin (auxGraph D cert).n} (p : (auxGraph D cert).toMultigraph.Walk a c),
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
            · obtain ⟨hu, hv'⟩ := ihr hw'
              exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv'⟩
        obtain ⟨hu, hv'⟩ := hmem_ends rest hm
        rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hx_not hu
        · exact hx_not hv'
    exact haux _ (treePath_nodup _ _ _) (treePath_usesOnly _ _ _)
  have hsub : (treePath (auxMST D cert) v rt).edgeList.toFinset ⊆
      eligTreeEdges D cert rt (64 * qVal D cert v) := by
    intro e he
    have he_el : e ∈ (treePath (auxMST D cert) v rt).edgeList := List.mem_toFinset.mp he
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hrt_mem).2
    have he_tp : e ∈ treePieceEdgeSet D cert := by
      have hew := treePath_edgeList_subset_of_walk (auxMST D cert) w
        (walkUsesOnly_mono (treePieceEdgeSet_subset_auxMST D cert) hw) he_el
      exact (walkUsesOnly_iff_mem_edgeList _ w).mp hw e hew
    have hsp_tp := treePath_split (auxMST D cert) hrt_on
    have he_vroot : e ∈ (treePath (auxMST D cert) v (auxRoot D cert)).edgeList := by
      rw [← hsp_tp, walk_edgeList_append]; exact List.mem_append_left _ he_el
    have hw_lt : (auxGraph D cert).w e < 64 * qVal D cert v :=
      lt_of_le_of_lt (walk_w_le_maxEdge_of_mem_edgeList (treePath (auxMST D cert) v (auxRoot D cert)) he_vroot)
        (qVal_bounds D cert hv).2
    have htp_tp : WalkUsesOnly (treePieceEdgeSet D cert) (treePath (auxMST D cert) v rt) := by
      rw [walkUsesOnly_iff_mem_edgeList]
      intro f hf
      have hfw := treePath_edgeList_subset_of_walk (auxMST D cert) w
        (walkUsesOnly_mono (treePieceEdgeSet_subset_auxMST D cert) hw) hf
      exact (walkUsesOnly_iff_mem_edgeList _ w).mp hw f hfw
    have hmem_sup : (auxGraph D cert).u e ∈ (treePath (auxMST D cert) v rt).support ∧
        (auxGraph D cert).v e ∈ (treePath (auxMST D cert) v rt).support := by
      have haux : ∀ {a₁ c₁ : Fin (auxGraph D cert).n}
          (q : (auxGraph D cert).toMultigraph.Walk a₁ c₁),
          e ∈ q.edgeList →
          (auxGraph D cert).u e ∈ q.support ∧ (auxGraph D cert).v e ∈ q.support := by
        intro a₁ c₁ q hq
        induction q with
        | nil _ => simp [Multigraph.Walk.edgeList] at hq
        | cons e' hst r ihr =>
          simp only [Multigraph.Walk.edgeList, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ r.head_mem_support⟩
            · exact ⟨List.mem_cons_of_mem _ r.head_mem_support, List.mem_cons_self⟩
          · obtain ⟨hu, hv'⟩ := ihr hq'
            exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv'⟩
      exact haux _ he_el
    have hsup_in_P : ∀ z ∈ (treePath (auxMST D cert) v rt).support, z ∈ treePieceOf D cert rt := by
      intro z hz
      have hspz := treePath_split (auxMST D cert) hz
      have hzr : WalkUsesOnly (treePieceEdgeSet D cert) (treePath (auxMST D cert) z rt) :=
        ((walkUsesOnly_append _ _).mp (hspz ▸ htp_tp)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        reachableIn_symm ⟨treePath (auxMST D cert) z rt, hzr⟩⟩
    exact Finset.mem_filter.mpr ⟨he_tp, hsup_in_P _ hmem_sup.1, hsup_in_P _ hmem_sup.2, hw_lt⟩
  have hDT_le : D_T (auxMST D cert) v rt ≤ W_P D cert rt (64 * qVal D cert v) := by
    unfold D_T W_P
    rw [(treePath (auxMST D cert) v rt).len_eq_edgeList_sum,
      ← List.sum_toFinset _ hnd_edges]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => (auxGraph D cert).w_nonneg i)
  linarith

/-- **Lemma 7.4 (`lem:cells`), Total cell count bound**:
The total number of width cells across all occupied `(C, q)` pairs is `≤ 528 * N = O(N)`. -/
theorem total_cells_le :
    (∑ c ∈ graphPieceReps D cert, ∑ k ∈ occupiedWidths D cert c, cellCount D cert c k) ≤
      528 * G.n := by
  -- Prove the bound in `ℝ`, then cast back to `ℕ`.
  suffices hR : ((∑ c ∈ graphPieceReps D cert, ∑ k ∈ occupiedWidths D cert c,
      cellCount D cert c k : ℕ) : ℝ) ≤ 528 * (G.n : ℝ) by
    exact_mod_cast hR
  push_cast
  let tpWidths : Fin (auxGraph D cert).n → Finset ℕ := fun rt =>
    (treePieceOf D cert rt).image (qIdx D cert)
  -- Step 1: For a fixed graph piece `c ∈ graphPieceReps`, bound `∑_{k ∈ occupiedWidths c} cellCount c k`:
  have hpiece : ∀ c ∈ graphPieceReps D cert,
      (∑ k ∈ occupiedWidths D cert c, (cellCount D cert c k : ℝ)) ≤
        ∑ rt ∈ treePieceRootsIn D cert c,
          (272 + 256 * ((treePieceEdgesIn D cert rt).card : ℝ)) := by
    intro c hc
    have hc_ne : c ≠ auxRoot D cert :=
      (mem_nonRootVerts_iff D cert c).mp (graphPieceReps_subset_nonRoot D cert hc)
    have hce : ∀ k ∈ occupiedWidths D cert c,
        (cellCount D cert c k : ℝ) ≤
          ∑ rt ∈ treePieceRootsIn D cert c,
            if k ∈ tpWidths rt then
              2 * (auxR D cert rt + W_P D cert rt (64 * gridVal D cert c k)) / gridVal D cert c k
            else 0 := by
      intro k hk
      have hne := (mem_occupiedWidths_iff D cert c k).mp hk
      obtain ⟨v, hv_pw, hv_max⟩ :=
        (pieceWidthVerts D cert c k).exists_max_image (uIdx D cert) hne
      have hvC : v ∈ graphPieceOf D cert c := (Finset.mem_filter.mp hv_pw).1
      have hqv : qIdx D cert v = k := (Finset.mem_filter.mp hv_pw).2
      have hv_ne : v ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hc_ne hvC
      have hrep_v : graphPieceRep D cert v = c := by
        have := graphPieceRep_eq_of_mem D cert hvC
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
        rwa [graphPieceRep_idemp] at this
      have hsup_eq : (pieceWidthVerts D cert c k).sup (uIdx D cert) = uIdx D cert v := by
        apply le_antisymm
        · exact Finset.sup_le fun w hw => hv_max w hw
        · exact Finset.le_sup (f := uIdx D cert) hv_pw
      have hk_lt_u : k ≤ uIdx D cert v := by
        have := qIdx_add_five_lt_uIdx D cert hv_ne; omega
      have hcell_eq : (cellCount D cert c k : ℝ) = uVal D cert v / gridVal D cert c k := by
        simp only [cellCount, hne, ↓reduceIte, hsup_eq]
        unfold uVal gridVal
        rw [hrep_v]
        have hgo := ne_of_gt (gridOrigin_pos D cert hc_ne)
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hsub : uIdx D cert v = k + (uIdx D cert v - k) := (Nat.add_sub_cancel' hk_lt_u).symm
        conv_rhs => rw [hsub, pow_add]
        push_cast
        field_simp
      have hcell_le_R : (cellCount D cert c k : ℝ) ≤ 2 * auxR D cert v / gridVal D cert c k := by
        rw [hcell_eq]
        exact div_le_div_of_nonneg_right (uVal_bounds D cert hv_ne).2.1
          (le_of_lt (gridVal_pos D cert hc_ne k))
      set rt := treePieceRoot D cert v
      have hrt_in : rt ∈ treePieceRootsIn D cert c := Finset.mem_image_of_mem _ hvC
      have hk_in_rt : k ∈ tpWidths rt := by
        refine Finset.mem_image.mpr ⟨v, ?_, hqv⟩
        rw [treePieceOf_eq_of_mem D cert (treePieceRoot_mem D cert v)]
        exact self_mem_treePieceOf D cert v
      have hqVal_eq : qVal D cert v = gridVal D cert c k := by
        unfold qVal; rw [hrep_v, hqv]
      have hR_bound := auxR_le_root_add_W_P D cert hv_ne
      rw [hqVal_eq] at hR_bound
      have hsingle : 2 * auxR D cert v / gridVal D cert c k ≤
          2 * (auxR D cert rt + W_P D cert rt (64 * gridVal D cert c k)) / gridVal D cert c k :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt (gridVal_pos D cert hc_ne k))
      have hnn_term : ∀ r ∈ treePieceRootsIn D cert c,
          0 ≤ (if k ∈ tpWidths r then
            2 * (auxR D cert r + W_P D cert r (64 * gridVal D cert c k)) / gridVal D cert c k
          else 0) := by
        intro r _; split_ifs
        · have h1 := auxR_nonneg D cert r
          have h2 : 0 ≤ W_P D cert r (64 * gridVal D cert c k) :=
            Finset.sum_nonneg fun i _ => (auxGraph D cert).w_nonneg i
          have h3 := gridVal_pos D cert hc_ne k
          positivity
        · exact le_refl 0
      calc (cellCount D cert c k : ℝ)
          ≤ 2 * auxR D cert v / gridVal D cert c k := hcell_le_R
        _ ≤ 2 * (auxR D cert rt + W_P D cert rt (64 * gridVal D cert c k)) / gridVal D cert c k := hsingle
        _ = (if k ∈ tpWidths rt then
              2 * (auxR D cert rt + W_P D cert rt (64 * gridVal D cert c k)) / gridVal D cert c k
            else 0) := by simp [hk_in_rt]
        _ ≤ _ := Finset.single_le_sum hnn_term hrt_in
    calc (∑ k ∈ occupiedWidths D cert c, (cellCount D cert c k : ℝ))
        ≤ ∑ k ∈ occupiedWidths D cert c, ∑ rt ∈ treePieceRootsIn D cert c,
            if k ∈ tpWidths rt then
              2 * (auxR D cert rt + W_P D cert rt (64 * gridVal D cert c k)) / gridVal D cert c k
            else 0 := Finset.sum_le_sum hce
      _ = ∑ rt ∈ treePieceRootsIn D cert c, ∑ k ∈ occupiedWidths D cert c,
            if k ∈ tpWidths rt then
              2 * (auxR D cert rt + W_P D cert rt (64 * gridVal D cert c k)) / gridVal D cert c k
            else 0 := Finset.sum_comm
      _ ≤ ∑ rt ∈ treePieceRootsIn D cert c,
            (272 + 256 * ((treePieceEdgesIn D cert rt).card : ℝ)) := by
          apply Finset.sum_le_sum
          intro rt hrt
          obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hrt
          have hx_ne : x ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hc_ne hxC
          obtain ⟨hrt_ne, hrt_cut⟩ := treePieceRoot_cut D cert hx_ne
          have hrt_R := treePieceRoot_R_le D cert hrt_ne hrt_cut
          set rt := treePieceRoot D cert x
          have htp_sub_C : treePieceOf D cert rt ⊆ graphPieceOf D cert c := by
            have hrt_C : rt ∈ graphPieceOf D cert c := by
              rw [← graphPieceOf_eq_of_mem D cert hxC]
              exact treePieceOf_subset_graphPieceOf D cert x (treePieceRoot_mem D cert x)
            rw [← graphPieceOf_eq_of_mem D cert hrt_C]
            exact treePieceOf_subset_graphPieceOf D cert rt
          have htpw_sub : tpWidths rt ⊆ occupiedWidths D cert c := Finset.image_subset_image htp_sub_C
          have hfilt_eq : (∑ k ∈ occupiedWidths D cert c,
              if k ∈ tpWidths rt then
                2 * (auxR D cert rt + W_P D cert rt (64 * gridVal D cert c k)) / gridVal D cert c k
              else 0) =
              ∑ k ∈ tpWidths rt,
                (2 * auxR D cert rt * (1 / gridVal D cert c k) +
                 2 * W_P D cert rt (64 * gridVal D cert c k) / gridVal D cert c k) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr htpw_sub]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hfilt_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
          -- First sum: `2 * R_rt * ∑_{k ∈ tpWidths rt} 1 / gridVal c k ≤ 272`
          have hsum1 : 2 * auxR D cert rt * (∑ k ∈ tpWidths rt, 1 / gridVal D cert c k) ≤ 272 := by
            have hgt : ∀ k ∈ tpWidths rt, auxr D cert rt / 64 < (2 : ℝ) ^ k * gridOrigin D cert c := by
              intro k hk
              obtain ⟨v, hv_tp, rfl⟩ := Finset.mem_image.mp hk
              have hvC : v ∈ graphPieceOf D cert c := htp_sub_C hv_tp
              have hv_ne : v ≠ auxRoot D cert := mem_graphPieceOf_ne_root D cert hc_ne hvC
              have hrep_v : graphPieceRep D cert v = c := by
                have := graphPieceRep_eq_of_mem D cert hvC
                obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
                rwa [graphPieceRep_idemp] at this
              have hrt_le_v : auxr D cert rt ≤ auxr D cert v := by
                have h1 := treePieceRoot_isAncestor D cert hv_tp
                rw [treePieceRoot_idemp] at h1
                exact auxr_le_of_isAncestor D cert h1
              have hq := (qVal_bounds D cert hv_ne).2
              unfold qVal gridVal at hq; rw [hrep_v] at hq
              linarith
            have hgeom := sum_inv_pow_two_ge_threshold (gridOrigin_pos D cert hc_ne)
              (by linarith [auxr_pos_of_ne_root D cert hrt_ne]) hgt
            have h1 : 2 * auxR D cert rt * (∑ k ∈ tpWidths rt, 1 / gridVal D cert c k) ≤
                2 * auxR D cert rt * (2 / (auxr D cert rt / 64)) :=
              mul_le_mul_of_nonneg_left hgeom (by linarith [auxR_nonneg D cert rt])
            have hpos_r := auxr_pos_of_ne_root D cert hrt_ne
            have h2 : 2 * auxR D cert rt * (2 / (auxr D cert rt / 64)) =
                256 * (auxR D cert rt / auxr D cert rt) := by field_simp; ring
            have h3 : auxR D cert rt / auxr D cert rt ≤ 17 / 16 := (div_le_iff₀ hpos_r).mpr hrt_R
            linarith
          -- Second sum: swap edge sum and `k` sum!
          have hsum2 : (∑ k ∈ tpWidths rt, 2 * W_P D cert rt (64 * gridVal D cert c k) / gridVal D cert c k) ≤
              256 * ((treePieceEdgesIn D cert rt).card : ℝ) := by
            have hrew : ∀ k ∈ tpWidths rt,
                2 * W_P D cert rt (64 * gridVal D cert c k) / gridVal D cert c k =
                ∑ i ∈ treePieceEdgesIn D cert rt,
                  if (auxGraph D cert).w i < 64 * gridVal D cert c k then
                    2 * (auxGraph D cert).w i * (1 / gridVal D cert c k)
                  else 0 := by
              intro k _
              unfold W_P eligTreeEdges treePieceEdgesIn
              have hfilt : (treePieceEdgeSet D cert).filter (fun i =>
                  (auxGraph D cert).u i ∈ treePieceOf D cert rt ∧
                  (auxGraph D cert).v i ∈ treePieceOf D cert rt ∧
                  (auxGraph D cert).w i < 64 * gridVal D cert c k) =
                ((treePieceEdgeSet D cert).filter fun i =>
                  (auxGraph D cert).u i ∈ treePieceOf D cert rt ∧
                  (auxGraph D cert).v i ∈ treePieceOf D cert rt).filter
                  (fun i => (auxGraph D cert).w i < 64 * gridVal D cert c k) := by
                ext i; simp only [Finset.mem_filter]; tauto
              rw [hfilt, Finset.mul_sum, Finset.sum_div, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
            calc (∑ i ∈ treePieceEdgesIn D cert rt, ∑ k ∈ tpWidths rt,
                    if (auxGraph D cert).w i < 64 * gridVal D cert c k then
                      2 * (auxGraph D cert).w i * (1 / gridVal D cert c k)
                    else 0)
                ≤ ∑ _i ∈ treePieceEdgesIn D cert rt, (256 : ℝ) := by
                  apply Finset.sum_le_sum
                  intro i _
                  rw [← Finset.sum_filter, ← Finset.mul_sum]
                  have hwi_pos := (auxGraph D cert).w_pos i
                  have hgt : ∀ k ∈ (tpWidths rt).filter (fun k => (auxGraph D cert).w i < 64 * gridVal D cert c k),
                      (auxGraph D cert).w i / 64 < (2 : ℝ) ^ k * gridOrigin D cert c := by
                    intro k hk
                    have hlt := (Finset.mem_filter.mp hk).2
                    unfold gridVal at hlt; linarith
                  have hgeom := sum_inv_pow_two_ge_threshold (gridOrigin_pos D cert hc_ne)
                    (by linarith) hgt
                  calc 2 * (auxGraph D cert).w i *
                        (∑ k ∈ (tpWidths rt).filter (fun k => (auxGraph D cert).w i < 64 * gridVal D cert c k),
                          1 / gridVal D cert c k)
                      ≤ 2 * (auxGraph D cert).w i * (2 / ((auxGraph D cert).w i / 64)) :=
                        mul_le_mul_of_nonneg_left hgeom (by linarith)
                    _ = 256 := by field_simp; ring
              _ = 256 * ((treePieceEdgesIn D cert rt).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          linarith
  -- Step 2: Sum over all `c ∈ graphPieceReps` using disjointness of `treePieceRootsIn c` and `treePieceEdgesIn rt`:
  have hroots_disj : Set.PairwiseDisjoint (graphPieceReps D cert : Set (Fin (auxGraph D cert).n))
      (treePieceRootsIn D cert) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro rt h1 h2
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp h2
    have hmem1 : treePieceRoot D cert x₁ ∈ graphPieceOf D cert c₁ := by
      rw [← graphPieceOf_eq_of_mem D cert hx₁]
      exact treePieceOf_subset_graphPieceOf D cert x₁ (treePieceRoot_mem D cert x₁)
    have hmem2 : treePieceRoot D cert x₁ ∈ graphPieceOf D cert c₂ := by
      rw [← heq, ← graphPieceOf_eq_of_mem D cert hx₂]
      exact treePieceOf_subset_graphPieceOf D cert x₂ (treePieceRoot_mem D cert x₂)
    exact Finset.disjoint_left.mp (graphPieceOf_pairwiseDisjoint D cert hc₁ hc₂ hne) hmem1 hmem2
  have hroots_sub : (graphPieceReps D cert).biUnion (treePieceRootsIn D cert) ⊆
      treePieceRoots D cert := by
    intro rt hrt
    obtain ⟨c, hc, hrt_c⟩ := Finset.mem_biUnion.mp hrt
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hrt_c
    have hc_ne := (mem_nonRootVerts_iff D cert c).mp (graphPieceReps_subset_nonRoot D cert hc)
    exact Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert x).mpr
      (mem_graphPieceOf_ne_root D cert hc_ne hxC))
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
  have hedges_card : (∑ rt ∈ treePieceRoots D cert, (treePieceEdgesIn D cert rt).card) ≤ G.n := by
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
  have hsum_all : (∑ c ∈ graphPieceReps D cert, ∑ rt ∈ treePieceRootsIn D cert c,
      (272 + 256 * ((treePieceEdgesIn D cert rt).card : ℝ))) ≤ 528 * (G.n : ℝ) := by
    rw [← Finset.sum_biUnion hroots_disj]
    calc (∑ rt ∈ (graphPieceReps D cert).biUnion (treePieceRootsIn D cert),
            (272 + 256 * ((treePieceEdgesIn D cert rt).card : ℝ)))
        ≤ ∑ rt ∈ treePieceRoots D cert,
            (272 + 256 * ((treePieceEdgesIn D cert rt).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hroots_sub (fun _ _ _ => by positivity)
      _ = 272 * ((treePieceRoots D cert).card : ℝ) +
            256 * ((∑ rt ∈ treePieceRoots D cert, (treePieceEdgesIn D cert rt).card : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Finset.mul_sum,
            Nat.cast_sum]
      _ ≤ 272 * (G.n : ℝ) + 256 * (G.n : ℝ) := by
          have h1 : ((treePieceRoots D cert).card : ℝ) ≤ (G.n : ℝ) := by
            exact_mod_cast treePieceRoots_card_le D cert
          have h2 : ((∑ rt ∈ treePieceRoots D cert, (treePieceEdgesIn D cert rt).card : ℕ) : ℝ) ≤
              (G.n : ℝ) := by exact_mod_cast hedges_card
          linarith
      _ = 528 * (G.n : ℝ) := by ring
  exact (Finset.sum_le_sum hpiece).trans hsum_all

/-! ### Integer Marker Coordinates and Coarse-to-Fine Merging in `Comp` -/

/-- Integer marker coordinates (in units of `gridOrigin c`) for graph piece `C = graphPieceOf c`.
Width index `k` with `count = cellCount c k` contributes `{i * 2^k | 0 ≤ i ≤ count}`. -/
noncomputable def pieceMarkerCoords (c : Fin (auxGraph D cert).n) : Finset ℕ :=
  (occupiedWidths D cert c).biUnion fun k =>
    (Finset.range (cellCount D cert c k + 1)).image fun i => i * 2 ^ k

theorem pieceMarkerCoords_card_le (c : Fin (auxGraph D cert).n) :
    (pieceMarkerCoords D cert c).card ≤
      2 * ∑ k ∈ occupiedWidths D cert c, cellCount D cert c k := by
  calc (pieceMarkerCoords D cert c).card
      ≤ ∑ k ∈ occupiedWidths D cert c,
          ((Finset.range (cellCount D cert c k + 1)).image fun i => i * 2 ^ k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ k ∈ occupiedWidths D cert c, (cellCount D cert c k + 1) := by
        apply Finset.sum_le_sum; intro k _
        exact (Finset.card_image_le).trans (by rw [Finset.card_range])
    _ ≤ ∑ k ∈ occupiedWidths D cert c, 2 * cellCount D cert c k := by
        apply Finset.sum_le_sum; intro k hk
        have := cellCount_pos_of_occupied D cert hk; omega
    _ = 2 * ∑ k ∈ occupiedWidths D cert c, cellCount D cert c k := (Finset.mul_sum _ _ _).symm

theorem total_markers_le :
    (∑ c ∈ graphPieceReps D cert, (pieceMarkerCoords D cert c).card) ≤ 1056 * G.n := by
  calc (∑ c ∈ graphPieceReps D cert, (pieceMarkerCoords D cert c).card)
      ≤ ∑ c ∈ graphPieceReps D cert, 2 * ∑ k ∈ occupiedWidths D cert c, cellCount D cert c k :=
        Finset.sum_le_sum fun c _ => pieceMarkerCoords_card_le D cert c
    _ = 2 * ∑ c ∈ graphPieceReps D cert, ∑ k ∈ occupiedWidths D cert c, cellCount D cert c k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (528 * G.n) := Nat.mul_le_mul_left 2 (total_cells_le D cert)
    _ = 1056 * G.n := by omega

/-- `U_v^+` is always a marker of its graph piece `C` (at integer coordinate `2^(uIdx v)`). -/
theorem uIdx_pow_mem_pieceMarkerCoords {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    2 ^ (uIdx D cert v) ∈ pieceMarkerCoords D cert (graphPieceRep D cert v) := by
  set c := graphPieceRep D cert v
  have hvC := mem_graphPieceOf_rep D cert v
  have hk_occ : qIdx D cert v ∈ occupiedWidths D cert c := Finset.mem_image_of_mem _ hvC
  have hne := (mem_occupiedWidths_iff D cert c (qIdx D cert v)).mp hk_occ
  have hv_pw : v ∈ pieceWidthVerts D cert c (qIdx D cert v) :=
    Finset.mem_filter.mpr ⟨hvC, rfl⟩
  have hle_sup : uIdx D cert v ≤ (pieceWidthVerts D cert c (qIdx D cert v)).sup (uIdx D cert) :=
    Finset.le_sup (f := uIdx D cert) hv_pw
  have hq_le_u : qIdx D cert v ≤ uIdx D cert v := by
    have := qIdx_add_five_lt_uIdx D cert hv; omega
  refine Finset.mem_biUnion.mpr ⟨qIdx D cert v, hk_occ, Finset.mem_image.mpr
    ⟨2 ^ (uIdx D cert v - qIdx D cert v), ?_, ?_⟩⟩
  · rw [Finset.mem_range]
    simp only [cellCount, hne, ↓reduceIte]
    have hpow := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.sub_le_sub_right hle_sup (qIdx D cert v))
    omega
  · rw [← pow_add, Nat.sub_add_cancel hq_le_u]

/-- `16 * q_v` is always a marker of its graph piece `C` (at integer coordinate `16 * 2^(qIdx v)`). -/
theorem sixteen_qIdx_mem_pieceMarkerCoords {v : Fin (auxGraph D cert).n} (hv : v ≠ auxRoot D cert) :
    16 * 2 ^ (qIdx D cert v) ∈ pieceMarkerCoords D cert (graphPieceRep D cert v) := by
  set c := graphPieceRep D cert v
  have hvC := mem_graphPieceOf_rep D cert v
  have hk_occ : qIdx D cert v ∈ occupiedWidths D cert c := Finset.mem_image_of_mem _ hvC
  have hne := (mem_occupiedWidths_iff D cert c (qIdx D cert v)).mp hk_occ
  have hv_pw : v ∈ pieceWidthVerts D cert c (qIdx D cert v) :=
    Finset.mem_filter.mpr ⟨hvC, rfl⟩
  have hle_sup : uIdx D cert v ≤ (pieceWidthVerts D cert c (qIdx D cert v)).sup (uIdx D cert) :=
    Finset.le_sup (f := uIdx D cert) hv_pw
  have hdiff : 6 ≤ (pieceWidthVerts D cert c (qIdx D cert v)).sup (uIdx D cert) - qIdx D cert v := by
    have := qIdx_add_five_lt_uIdx D cert hv; omega
  refine Finset.mem_biUnion.mpr ⟨qIdx D cert v, hk_occ, Finset.mem_image.mpr ⟨16, ?_, rfl⟩⟩
  rw [Finset.mem_range]
  simp only [cellCount, hne, ↓reduceIte]
  have h64 : 64 ≤ 2 ^ ((pieceWidthVerts D cert c (qIdx D cert v)).sup (uIdx D cert) - qIdx D cert v) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hdiff)
  omega

/-- Coarse-to-fine merge step in `Comp`: scan and discard the prefix of `chain` up to `bound`. -/
def dropLeBound (bound : ℕ) : List ℕ → Comp (List ℕ)
  | [] => Comp.pure []
  | m :: ms =>
    Comp.bind (Comp.emit .wordCmp (decide (m ≤ bound))) fun le =>
      if le then dropLeBound bound ms
      else Comp.pure (m :: ms)

theorem dropLeBound_spec (bound : ℕ) (chain : List ℕ) :
    (dropLeBound bound chain).val = chain.dropWhile (fun m => decide (m ≤ bound)) ∧
    (dropLeBound bound chain).cost ≤ (chain.takeWhile (fun m => decide (m ≤ bound))).length + 1 := by
  induction chain with
  | nil => simp [dropLeBound]
  | cons m ms ih =>
    unfold dropLeBound
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
    by_cases hle : m ≤ bound
    · simp only [hle, decide_true, ↓reduceIte, List.dropWhile_cons, List.takeWhile_cons,
        List.length_cons]
      exact ⟨ih.1, by omega⟩
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost,
        List.dropWhile_cons, List.takeWhile_cons]
      exact ⟨trivial, by omega⟩

private theorem takeWhile_mem_and_true (p : ℕ → Bool) (l : List ℕ) :
    ∀ x ∈ l.takeWhile p, x ∈ l ∧ p x = true := by
  induction l with
  | nil => intro _ h; simp at h
  | cons a rest ih =>
    intro x hx
    rw [List.takeWhile_cons] at hx
    cases hpa : p a with
    | false => simp [hpa] at hx
    | true =>
      simp only [hpa, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨List.mem_cons_self, hpa⟩
      · obtain ⟨hm, hp⟩ := ih x hx'
        exact ⟨List.mem_cons_of_mem _ hm, hp⟩

private theorem dropWhile_cons_head_false (p : ℕ → Bool) (l : List ℕ) (a : ℕ) (rest : List ℕ)
    (h : l.dropWhile p = a :: rest) : p a = false := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.dropWhile_cons] at h
    cases hpx : p x with
    | true => simp only [hpx, ↓reduceIte] at h; exact ih h
    | false => simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h; exact h.1 ▸ hpx

/-- Generate the width-`k` grid `[0, 2^k, 2*2^k, ..., count*2^k]` and merge it into a strictly
increasing coarser `chain` in `O(count + 1)` operations (Lemma 7.4). -/
def mergeOneWidth (k count : ℕ) (chain : List ℕ) : Comp (List ℕ) :=
  let newGrid := (List.range (count + 1)).map (fun i => i * 2 ^ k)
  Comp.bind (Comp.emitN .wordAdd (count + 1) newGrid) fun ng =>
    Comp.bind (dropLeBound (count * 2 ^ k) chain) fun suffix =>
      Comp.emitN .arrayWrite (count + 1) (ng ++ suffix)

theorem mergeOneWidth_spec (k count : ℕ) (chain : List ℕ)
    (hsort : chain.Pairwise (· < ·))
    (hdiv : ∀ m ∈ chain, 2 ^ k ∣ m) :
    let res := mergeOneWidth k count chain
    res.val.Pairwise (· < ·) ∧
    (∀ m ∈ res.val, 2 ^ k ∣ m) ∧
    res.val.toFinset = ((Finset.range (count + 1)).image (fun i => i * 2 ^ k)) ∪ chain.toFinset ∧
    res.cost ≤ 3 * (count + 1) + 1 := by
  set ng := (List.range (count + 1)).map (fun i => i * 2 ^ k)
  set pref := chain.takeWhile (fun m => decide (m ≤ count * 2 ^ k))
  set suff := chain.dropWhile (fun m => decide (m ≤ count * 2 ^ k))
  have h2k_pos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hdrop := dropLeBound_spec (count * 2 ^ k) chain
  have hval : (mergeOneWidth k count chain).val = ng ++ suff := by
    unfold mergeOneWidth; simp [ng, suff, hdrop.1]
  have hng_sort : ng.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab => Nat.mul_lt_mul_of_pos_right hab h2k_pos)
      List.pairwise_lt_range
  have hsuff_sub : suff.Sublist chain := List.dropWhile_sublist _
  have hsuff_sort : suff.Pairwise (· < ·) := hsort.sublist hsuff_sub
  have hsuff_gt : ∀ m ∈ suff, count * 2 ^ k < m := by
    cases hs : suff with
    | nil => intro _ h; simp at h
    | cons a rest =>
      have hhead : ¬ a ≤ count * 2 ^ k := by
        have h1 := dropWhile_cons_head_false (fun m => decide (m ≤ count * 2 ^ k)) chain a rest hs
        simpa using h1
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · omega
      · have hlt := (List.pairwise_cons.mp (hs ▸ hsuff_sort)).1 m hm'
        omega
  have hng_le : ∀ x ∈ ng, x ≤ count * 2 ^ k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    exact Nat.mul_le_mul_right _ (by omega)
  have hpref_sub_ng : ∀ m ∈ pref, m ∈ ng := by
    intro m hm
    obtain ⟨hm_c, hm_dec⟩ := takeWhile_mem_and_true (fun m => decide (m ≤ count * 2 ^ k)) chain m hm
    have hm_le : m ≤ count * 2 ^ k := of_decide_eq_true hm_dec
    obtain ⟨q, rfl⟩ := hdiv m hm_c
    have hq_le : q ≤ count := by
      have : q * 2 ^ k ≤ count * 2 ^ k := by simpa [mul_comm] using hm_le
      exact Nat.le_of_mul_le_mul_right this h2k_pos
    exact List.mem_map.mpr ⟨q, List.mem_range.mpr (by omega), by ring⟩
  have hpref_len : pref.length ≤ count + 1 := by
    have hpref_nd : pref.Nodup := (hsort.sublist (List.takeWhile_sublist _)).nodup
    calc pref.length = pref.toFinset.card := (List.toFinset_card_of_nodup hpref_nd).symm
      _ ≤ ng.toFinset.card := Finset.card_le_card fun m hm =>
          List.mem_toFinset.mpr (hpref_sub_ng m (List.mem_toFinset.mp hm))
      _ ≤ ng.length := List.toFinset_card_le ng
      _ = count + 1 := by simp [ng]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hval, List.pairwise_append]
    exact ⟨hng_sort, hsuff_sort, fun a ha b hb => lt_of_le_of_lt (hng_le a ha) (hsuff_gt b hb)⟩
  · rw [hval]; intro m hm
    rcases List.mem_append.mp hm with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; exact dvd_mul_left _ _
    · exact hdiv m (hsuff_sub.subset h2)
  · rw [hval]
    ext m
    simp only [List.mem_toFinset, List.mem_append, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    have hsplit : chain = pref ++ suff :=
      (List.takeWhile_append_dropWhile (p := fun m => decide (m ≤ count * 2 ^ k)) (l := chain)).symm
    constructor
    · rintro (h1 | h2)
      · left
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
        exact ⟨i, List.mem_range.mp hi, rfl⟩
      · right; exact hsuff_sub.subset h2
    · rintro (⟨i, hi, rfl⟩ | hc)
      · left; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      · rw [hsplit, List.mem_append] at hc
        rcases hc with hp | hs
        · left; exact hpref_sub_ng m hp
        · right; exact hs
  · unfold mergeOneWidth
    simp only [Comp.bind_cost', Comp.emitN_cost]
    have hc : (dropLeBound (count * 2 ^ k) chain).cost ≤ pref.length + 1 := hdrop.2
    omega

/-- Coarse-to-fine merge of a list of `(widthIdx, cellCount)` pairs in strictly decreasing
width order into a single strictly increasing marker chain. -/
def mergeCoarseToFine : List (ℕ × ℕ) → List ℕ → Comp (List ℕ)
  | [], chain => Comp.pure chain
  | (k, cnt) :: rest, chain =>
    Comp.bind (mergeOneWidth k cnt chain) fun chain' =>
      mergeCoarseToFine rest chain'

theorem mergeCoarseToFine_spec :
    ∀ (ws : List (ℕ × ℕ)) (chain : List ℕ),
      ws.Pairwise (fun a b => b.1 < a.1) →
      chain.Pairwise (· < ·) →
      (∀ p ∈ ws, ∀ m ∈ chain, 2 ^ p.1 ∣ m) →
      let res := mergeCoarseToFine ws chain
      res.val.Pairwise (· < ·) ∧
      res.val.toFinset =
        (ws.foldr (fun p acc => ((Finset.range (p.2 + 1)).image (fun i => i * 2 ^ p.1)) ∪ acc)
          chain.toFinset) ∧
      res.cost ≤ (ws.map fun p => 3 * (p.2 + 1) + 1).sum := by
  intro ws
  induction ws with
  | nil =>
    intro chain _ hsort _
    exact ⟨hsort, rfl, le_refl 0⟩
  | cons p rest ih =>
    intro chain hdec hsort hdiv
    obtain ⟨hp_gt, hrest_dec⟩ := List.pairwise_cons.mp hdec
    have hstep := mergeOneWidth_spec p.1 p.2 chain hsort (hdiv p List.mem_cons_self)
    set chain' := (mergeOneWidth p.1 p.2 chain).val
    have hdiv' : ∀ q ∈ rest, ∀ m ∈ chain', 2 ^ q.1 ∣ m := by
      intro q hq m hm
      have hlt : q.1 < p.1 := hp_gt q hq
      have hd1 : 2 ^ q.1 ∣ 2 ^ p.1 := Nat.pow_dvd_pow 2 (le_of_lt hlt)
      exact dvd_trans hd1 (hstep.2.1 m hm)
    have hih := ih chain' hrest_dec hstep.1 hdiv'
    unfold mergeCoarseToFine
    simp only [Comp.bind_val', Comp.bind_cost', List.foldr_cons, List.map_cons, List.sum_cons]
    have hc1 : (mergeOneWidth p.1 p.2 chain).cost ≤ 3 * (p.2 + 1) + 1 := hstep.2.2.2
    have hc2 : (mergeCoarseToFine rest (mergeOneWidth p.1 p.2 chain).val).cost ≤
        (rest.map fun p => 3 * (p.2 + 1) + 1).sum := hih.2.2
    refine ⟨hih.1, ?_, by omega⟩
    rw [hih.2.1, hstep.2.2.1]
    -- `foldr (∪) (A ∪ B) = A ∪ foldr (∪) B`
    have hfold : ∀ (l : List (ℕ × ℕ)) (A B : Finset ℕ),
        l.foldr (fun q acc => ((Finset.range (q.2 + 1)).image (fun i => i * 2 ^ q.1)) ∪ acc) (A ∪ B) =
        A ∪ l.foldr (fun q acc => ((Finset.range (q.2 + 1)).image (fun i => i * 2 ^ q.1)) ∪ acc) B := by
      intro l A B
      induction l with
      | nil => rfl
      | cons q qs ihq =>
        simp only [List.foldr_cons, ihq, Finset.union_left_comm]
    exact hfold rest _ _

end LemmaCells

end SSSP.Auxiliary
