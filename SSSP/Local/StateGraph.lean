import SSSP.Local.StateGraphGeodesic

/-! # Local instantiation of the radial state graph and Lemmas 5.5, 5.6, 5.7. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives

/-! ## Section 3: Local Instantiation and Lemmas 5.5, 5.6, 5.7 -/

section LocalStateGraph

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

/-- Local separator size `b = (L N)^4`. -/
def localB (N : ℕ) : ℕ := (L N) ^ 4

theorem localB_pos (N : ℕ) : 1 ≤ localB N := by
  unfold localB
  exact Nat.one_le_pow 4 _ (L_ge_one N)

/-- Local adjacent-shell ratio exponent `logK = Nat.clog 2 (8 * (b + 1))`. -/
def localLogK (b : ℕ) : ℕ := Nat.clog 2 (8 * (b + 1))

theorem localLogK_pos (b : ℕ) : 1 ≤ localLogK b := by
  unfold localLogK
  have : 1 < 8 * (b + 1) := by omega
  exact Nat.clog_pos (by norm_num) this

/-- `K = 2 ^ localLogK b` satisfies `8 * (b + 1) ≤ K < 16 * (b + 1)`. -/
theorem localK_bounds (b : ℕ) :
    8 * (b + 1) ≤ 2 ^ localLogK b ∧ 2 ^ localLogK b < 16 * (b + 1) := by
  unfold localLogK
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_⟩
  have hpos : 0 < Nat.clog 2 (8 * (b + 1)) := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (8 * (b + 1)) - 1) < 8 * (b + 1) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  have h2 : 2 ^ Nat.clog 2 (8 * (b + 1)) = 2 * 2 ^ (Nat.clog 2 (8 * (b + 1)) - 1) := by
    conv_lhs => rw [show Nat.clog 2 (8 * (b + 1)) = (Nat.clog 2 (8 * (b + 1)) - 1) + 1 by omega, pow_succ]
    ring
  omega

/-- Local macro test on the reduced graph: an edge is macro iff it is intercell with
`w e ≤ N^3 * σ(owner u, owner v)`. -/
noncomputable def localIsMacro {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    (e : Fin (reducedGraph G T).m) : Bool := by
  classical
  let G' := reducedGraph G T
  exact decide (D.owner (G'.u e) ≠ D.owner (G'.v e) ∧
    G'.w e ≤ (G.n : ℝ) ^ 3 * D.sigma (D.owner (G'.u e)) (D.owner (G'.v e)))

theorem localIsMacro_iff {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    (e : Fin (reducedGraph G T).m) :
    localIsMacro G T D e = true ↔
      D.owner ((reducedGraph G T).u e) ≠ D.owner ((reducedGraph G T).v e) ∧
      (reducedGraph G T).w e ≤
        (G.n : ℝ) ^ 3 * D.sigma (D.owner ((reducedGraph G T).u e)) (D.owner ((reducedGraph G T).v e)) := by
  classical
  unfold localIsMacro
  simp only [decide_eq_true_eq]

/-- Local `RadialParams` on the reduced graph `reducedGraph G T` for `N > 2 * (L N)^4`. -/
noncomputable def localRadialParams
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    RadialParams (reducedGraph G T) where
  coord := D.r
  coord_nonneg := D.r_nonneg
  pivots := D.A
  coord_eq_zero_iff := D.r_eq_zero_iff
  logK := localLogK (localB G.n)
  logK_pos := localLogK_pos (localB G.n)
  isMacro := localIsMacro G T D
  no_pivot_radial := by
    intro e hrad ⟨huA, hvA⟩
    let G' := reducedGraph G T
    have huv_ne : G'.u e ≠ G'.v e := reducedGraph_no_selfLoop G T e
    have hou : D.owner (G'.u e) = G'.u e := D.owner_self_of_mem_A _ huA
    have hov : D.owner (G'.v e) = G'.v e := D.owner_self_of_mem_A _ hvA
    have hown_ne : D.owner (G'.u e) ≠ D.owner (G'.v e) := by rw [hou, hov]; exact huv_ne
    have hle_DT : G'.w e ≤ D_T (reducedSpanningTree G T) (G'.u e) (G'.v e) := by
      have h1 := reducedGraph_w_le_D_T G T e
      have h2 := reducedSpanningTree_D_T G T (G'.u e) (G'.v e)
      exact h2.symm ▸ h1
    have hup := D.edge_le_of_le_D_T hle_DT
    have hru : D.r (G'.u e) = 0 := (D.r_eq_zero_iff _).mpr huA
    have hrv : D.r (G'.v e) = 0 := (D.r_eq_zero_iff _).mpr hvA
    rw [hru, hrv, add_zero, mul_zero, zero_add] at hup
    have hN1 : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast G.n_pos
    have hsig_nn : 0 ≤ D.sigma (D.owner (G'.u e)) (D.owner (G'.v e)) := D.sigma_nonneg _ _
    have hN_le : (G.n : ℝ) ≤ (G.n : ℝ) ^ 3 := by
      have hN2 : (G.n : ℝ) ≤ (G.n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hmac : localIsMacro G T D e = true :=
      (localIsMacro_iff G T D e).mpr ⟨hown_ne, hup.trans (mul_le_mul_of_nonneg_right hN_le hsig_nn)⟩
    rw [hmac] at hrad; exact Bool.noConfusion hrad

/-- Every deleted corridor cut edge is a local macro edge. -/
theorem local_cutEdge_isMacro
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {e : Fin (reducedGraph G T).m} (he : e ∈ D.cutEdges) :
    localIsMacro G T D e = true := by
  obtain ⟨p, hpA, q, hqA, hpq, _, he_w, hor⟩ := D.corridor_cut_spec e he
  rw [localIsMacro_iff]
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast G.n_pos
  have h13 : (1 : ℝ) ≤ (G.n : ℝ) ^ 3 := one_le_pow₀ hN1
  rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · refine ⟨by rw [hu, hv]; exact hpq, ?_⟩
    rw [hu, hv]; change (reducedGraph G T).w e ≤ (G.n : ℝ) ^ 3 * b_T (reducedSpanningTree G T) p q
    rw [← he_w]; nlinarith [(reducedGraph G T).w_pos e]
  · refine ⟨by rw [hu, hv]; exact hpq.symm, ?_⟩
    rw [hu, hv]; change (reducedGraph G T).w e ≤ (G.n : ℝ) ^ 3 * b_T (reducedSpanningTree G T) q p
    rw [b_T_comm, ← he_w]; nlinarith [(reducedGraph G T).w_pos e]

/-- **Local Radial Edge Bound**: For `N > 2 * (L N)^4`, every local radial edge `e`
connecting `x` and `y` in `reducedGraph G T` obeys `w e ≤ 3 * h * max r_x r_y`. -/
theorem local_radial_edge_le (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {x y : Fin (reducedGraph G T).n} {e : Fin (reducedGraph G T).m}
    (hstep : (reducedGraph G T).toMultigraph.EdgeStep x y e)
    (hrad : localIsMacro G T D e = false) :
    (reducedGraph G T).w e ≤ 3 * (D.h : ℝ) * max (D.r x) (D.r y) := by
  let G' := reducedGraph G T
  have hle_DT : G'.w e ≤ D_T (reducedSpanningTree G T) x y := by
    have h1 := reducedGraph_w_le_D_T G T e
    have h2 := reducedSpanningTree_D_T G T (G'.u e) (G'.v e)
    have h1' : G'.w e ≤ D_T (reducedSpanningTree G T) (G'.u e) (G'.v e) := h2.symm ▸ h1
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1'
    · rw [D_T_comm]; exact h1'
  have hup := D.edge_le_of_le_D_T hle_DT
  have hr_sum : D.r x + D.r y ≤ 2 * max (D.r x) (D.r y) := by
    linarith [le_max_left (D.r x) (D.r y), le_max_right (D.r x) (D.r y)]
  have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hN32R : (32 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hN32
  by_cases hsame : D.owner x = D.owner y
  · rw [hsame, D.sigma_self, mul_zero, add_zero] at hup
    have hnn : 0 ≤ max (D.r x) (D.r y) := le_trans (D.r_nonneg x) (le_max_left _ _)
    nlinarith
  · have hgt : (G.n : ℝ) ^ 3 * D.sigma (D.owner x) (D.owner y) < G'.w e := by
      by_contra hle
      push Not at hle
      have hmac : localIsMacro G T D e = true := by
        rw [localIsMacro_iff]
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hsame, hle⟩
        · exact ⟨Ne.symm hsame, by rwa [D.sigma_comm]⟩
      rw [hmac] at hrad; exact Bool.noConfusion hrad
    have hsig_nn : 0 ≤ D.sigma (D.owner x) (D.owner y) := D.sigma_nonneg _ _
    have h3N : 3 * (G.n : ℝ) ≤ (G.n : ℝ) ^ 3 := by
      have hN2 : 3 ≤ (G.n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hNsig : 3 * ((G.n : ℝ) * D.sigma (D.owner x) (D.owner y)) ≤ G'.w e := by nlinarith
    have h2 : G'.w e ≤ 2 * (D.h : ℝ) * max (D.r x) (D.r y) + G'.w e / 3 := by
      have : (G'.n : ℝ) = (G.n : ℝ) := rfl
      nlinarith
    linarith

/-- Maximum vertex radius and edge weight along a physical walk in `reducedGraph G T`. -/
noncomputable def walkMaxRE {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b) :
    ∀ {x y : Fin (reducedGraph G T).n}, (reducedGraph G T).toMultigraph.Walk x y → ℝ
  | x, _, .nil _ => D.r x
  | x, _, .cons e _ rest => max (D.r x) (max ((reducedGraph G T).w e) (walkMaxRE D rest))

theorem walkMaxRE_ge_r {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    {x y : Fin (reducedGraph G T).n} (w : (reducedGraph G T).toMultigraph.Walk x y)
    {z : Fin (reducedGraph G T).n} (hz : z ∈ w.support) :
    D.r z ≤ walkMaxRE G T D w := by
  induction w with
  | nil a =>
    simp only [Multigraph.Walk.support, List.mem_singleton] at hz
    rw [hz]; exact le_refl _
  | cons e _ rest ih =>
    rename_i a₀ b₀ c₀
    simp only [Multigraph.Walk.support, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact le_max_left _ _
    · exact le_trans (ih hz') (le_trans (le_max_right _ _) (le_max_right _ _))

theorem walkMaxRE_ge_w {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    {x y : Fin (reducedGraph G T).n} (w : (reducedGraph G T).toMultigraph.Walk x y)
    {e : Fin (reducedGraph G T).m} (he : e ∈ w.edgeList) :
    (reducedGraph G T).w e ≤ walkMaxRE G T D w := by
  induction w with
  | nil _ => simp only [Multigraph.Walk.edgeList] at he; cases he
  | cons e' _ rest ih =>
    simp only [Multigraph.Walk.edgeList, List.mem_cons] at he
    rcases he with rfl | he'
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (ih he') (le_trans (le_max_right _ _) (le_max_right _ _))

theorem walkMaxRE_attained {b : ℕ}
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) b)
    {x y : Fin (reducedGraph G T).n} (w : (reducedGraph G T).toMultigraph.Walk x y) :
    (∃ z ∈ w.support, D.r z = walkMaxRE G T D w) ∨
    (∃ e ∈ w.edgeList, (reducedGraph G T).w e = walkMaxRE G T D w) := by
  induction w with
  | nil a => exact Or.inl ⟨a, List.mem_singleton.mpr rfl, rfl⟩
  | cons e hstep rest ih =>
    rename_i a₀ b₀ c₀
    simp only [walkMaxRE]
    rcases le_total (D.r a₀) (max ((reducedGraph G T).w e) (walkMaxRE G T D rest)) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total ((reducedGraph G T).w e) (walkMaxRE G T D rest) with h2 | h2
      · rw [max_eq_right h2]
        rcases ih with ⟨z, hz, heq⟩ | ⟨f, hf, heq⟩
        · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, heq⟩
        · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, heq⟩
      · rw [max_eq_left h2]
        exact Or.inr ⟨e, List.mem_cons_self, rfl⟩
    · rw [max_eq_left h1]
      exact Or.inl ⟨a₀, List.mem_cons_self, rfl⟩

/-- **Lemma 5.5 (`lem:nopeak` — A forbidden excursion)**:
On a contiguous radial segment `w` of a shortest path in `reducedGraph G T` (`N > 2 * (L N)^4`,
MST `T`), let `M = walkMaxRE w > 0`. Its two endpoint radii cannot both be `≤ M / K`. -/
theorem local_nopeak (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {u v : Fin (reducedGraph G T).n} (w : (reducedGraph G T).toMultigraph.Walk u v)
    (hgeo : ∀ q : (reducedGraph G T).toMultigraph.Walk u v, w.len ≤ q.len)
    (hrad : (localRadialParams G T D).WalkIsRadial w)
    (hMpos : 0 < walkMaxRE G T D w) :
    ¬ (D.r u ≤ walkMaxRE G T D w / ((localRadialParams G T D).K : ℝ) ∧
       D.r v ≤ walkMaxRE G T D w / ((localRadialParams G T D).K : ℝ)) := by
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  let P := localRadialParams G T D
  have hmst' : T'.IsMST := reducedSpanningTree_isMST G T hmst
  set M := walkMaxRE G T D w
  rintro ⟨hru, hrv⟩
  have hK8h : (8 * (D.h : ℝ)) ≤ (P.K : ℝ) := by
    have := (localK_bounds (localB G.n)).1
    change 8 * ((localB G.n + 1 : ℕ) : ℝ) ≤ ((2 ^ localLogK (localB G.n) : ℕ) : ℝ)
    exact_mod_cast this
  have hh_ge2 : (2 : ℝ) ≤ (D.h : ℝ) := by
    change (2 : ℝ) ≤ ((localB G.n + 1 : ℕ) : ℝ)
    have := localB_pos G.n; exact_mod_cast (by omega : 2 ≤ localB G.n + 1)
  have hK_ge16 : (16 : ℝ) ≤ (P.K : ℝ) := by linarith
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hN32R : (32 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hN32
  -- Step 1: Lower bound `M ≤ w.len`:
  have hM_le_len : M ≤ w.len := by
    rcases walkMaxRE_attained G T D w with ⟨z, hz, hrz⟩ | ⟨e, he, hwe⟩
    · -- `D.r z = M`, while `D.r u ≤ M / K < M`, so along `w` there is an edge where `D.r` changes to `M`!
      have hru_lt : D.r u < M := by
        have : M / (P.K : ℝ) < M := by rw [div_lt_iff₀ P.K_real_pos]; nlinarith
        linarith
      have hex_step' : ∀ {a c : Fin G'.n} (p : G'.toMultigraph.Walk a c),
          D.r a ≠ M → (∃ z ∈ p.support, D.r z = M) →
          ∃ (x₁ x₂ : Fin G'.n) (e : Fin G'.m),
            G'.toMultigraph.EdgeStep x₁ x₂ e ∧ e ∈ p.edgeList ∧ D.r x₁ ≠ D.r x₂ ∧ D.r x₂ = M := by
        intro a c p
        induction p with
        | nil a =>
          intro ha ⟨z, hz, hrz⟩
          simp only [Multigraph.Walk.support, List.mem_singleton] at hz
          subst hz; exact absurd hrz ha
        | cons e hstep rest ih =>
          rename_i a₀ b₀ c₀
          intro ha0 ⟨z, hz, hrz⟩
          by_cases hb0 : D.r b₀ = M
          · exact ⟨a₀, b₀, e, hstep, List.mem_cons_self, by intro h; exact ha0 (h.trans hb0), hb0⟩
          · have hz' : z ∈ rest.support := by
              simp only [Multigraph.Walk.support, List.mem_cons] at hz
              rcases hz with rfl | h'; exact absurd hrz ha0; exact h'
            obtain ⟨x₁, x₂, f, hsf, hfm, hne, hr2⟩ := ih hb0 ⟨z, hz', hrz⟩
            exact ⟨x₁, x₂, f, hsf, List.mem_cons_of_mem _ hfm, hne, hr2⟩
      obtain ⟨x₁, x₂, e, hstep, hem, hne, hr2⟩ := hex_step' w (ne_of_lt hru_lt) ⟨z, hz, hrz⟩
      have hle_e := (D.diff_r_bounds hmst' hstep hne).2
      rw [hr2] at hle_e
      exact hle_e.trans ((walk_w_le_maxEdge_of_mem_edgeList w hem).trans w.maxEdge_le_len)
    · calc M = G'.w e := hwe.symm
        _ ≤ w.maxEdge := walk_w_le_maxEdge_of_mem_edgeList w he
        _ ≤ w.len := w.maxEdge_le_len
  -- Step 2: Upper bound `D.sigma (D.owner u) (D.owner v) ≤ M / N^3`:
  have hsig_le : D.sigma (D.owner u) (D.owner v) ≤ M / (G.n : ℝ) ^ 3 := by
    have haux : ∀ {a c : Fin G'.n} (p : G'.toMultigraph.Walk a c),
        P.WalkIsRadial p → (∀ e ∈ p.edgeList, G'.w e ≤ M) →
        D.sigma (D.owner a) (D.owner c) ≤ M / (G.n : ℝ) ^ 3 := by
      intro a c p
      induction p with
      | nil a =>
        intro _ _; rw [D.sigma_self]; exact div_nonneg (le_of_lt hMpos) (by positivity)
      | cons e hstep rest ih =>
        rename_i a₀ b₀ c₀
        intro ⟨he_rad, hrest_rad⟩ hwe
        have hrest := ih hrest_rad (fun f hf => hwe f (List.mem_cons_of_mem _ hf))
        have hstep_sig : D.sigma (D.owner a₀) (D.owner b₀) ≤ M / (G.n : ℝ) ^ 3 := by
          by_cases hsame : D.owner a₀ = D.owner b₀
          · rw [hsame, D.sigma_self]; exact div_nonneg (le_of_lt hMpos) (by positivity)
          · have hgt : (G.n : ℝ) ^ 3 * D.sigma (D.owner a₀) (D.owner b₀) < G'.w e := by
              by_contra hle; push Not at hle
              have hmac : localIsMacro G T D e = true := by
                rw [localIsMacro_iff]
                rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hsame, hle⟩
                · exact ⟨Ne.symm hsame, by rwa [D.sigma_comm]⟩
              change localIsMacro G T D e = false at he_rad
              rw [hmac] at he_rad; exact Bool.noConfusion he_rad
            have hleM := hwe e List.mem_cons_self
            rw [le_div_iff₀ (by positivity)]
            nlinarith
        exact (D.sigma_triangle (D.owner a₀) (D.owner b₀) (D.owner c₀)).trans (max_le hstep_sig hrest)
    exact haux w hrad (fun e he => walkMaxRE_ge_w G T D w he)
  -- Step 3: Route through `owner u` and `owner v` in `T'`:
  let route : G'.toMultigraph.Walk u v :=
    ((treePath T' u (D.owner u)).append (treePath T' (D.owner u) (D.owner v))).append
      (treePath T' (D.owner v) v)
  have hroute_len : route.len = D.R u + D_T T' (D.owner u) (D.owner v) + D.R v := by
    simp only [route, Multigraph.Walk.len_append,OwnerDecomp.R_eq]
    change D_T T' u (D.owner u) + D_T T' (D.owner u) (D.owner v) + D_T T' (D.owner v) v =
      D_T T' u (D.owner u) + D_T T' (D.owner u) (D.owner v) + D_T T' v (D.owner v)
    rw [D_T_comm T' (D.owner v) v]
  have hRu : D.R u ≤ (D.h : ℝ) * (M / (P.K : ℝ)) :=
    (D.R_le_h_mul_r u).trans (mul_le_mul_of_nonneg_left hru (Nat.cast_nonneg _))
  have hRv : D.R v ≤ (D.h : ℝ) * (M / (P.K : ℝ)) :=
    (D.R_le_h_mul_r v).trans (mul_le_mul_of_nonneg_left hrv (Nat.cast_nonneg _))
  have hspokes : D.R u + D.R v ≤ M / 4 := by
    have hmul : (D.h : ℝ) * (M / (P.K : ℝ)) ≤ M / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ P.K_real_pos (by norm_num)]
      nlinarith
    linarith
  have hpiv : D_T T' (D.owner u) (D.owner v) ≤ M / 1024 := by
    have h1 := D_T_le_n_mul_b_T T' (D.owner u) (D.owner v)
    have h2 : (G'.n : ℝ) * D.sigma (D.owner u) (D.owner v) ≤ (G.n : ℝ) * (M / (G.n : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hsig_le (Nat.cast_nonneg _)
    have h3 : (G.n : ℝ) * (M / (G.n : ℝ) ^ 3) = M / (G.n : ℝ) ^ 2 := by
      have hNpos : (G.n : ℝ) ≠ 0 := by linarith
      field_simp
    have h4 : M / (G.n : ℝ) ^ 2 ≤ M / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : (1024 : ℝ) ≤ (G.n : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact (h1.trans h2).trans (by rw [h3]; exact h4)
  have hopt := hgeo route
  linarith

/-- Helper: every contiguous subwalk of a geodesic is a geodesic. -/
theorem geodesic_subwalk {G : Multigraph} {s t a b : Fin G.n}
    {p : G.Walk s t} (hgeo : ∀ q : G.Walk s t, p.len ≤ q.len)
    {p₁ : G.Walk s a} {r : G.Walk a b} {p₂ : G.Walk b t}
    (heq : (p₁.append r).append p₂ = p) :
    ∀ q : G.Walk a b, r.len ≤ q.len := by
  intro q
  have h1 := hgeo ((p₁.append q).append p₂)
  rw [← heq] at h1
  simp only [Multigraph.Walk.len_append] at h1
  linarith

/-- Helper: reversing a geodesic gives a geodesic. -/
theorem geodesic_reverse {G : Multigraph} {a b : Fin G.n}
    {p : G.Walk a b} (hgeo : ∀ q : G.Walk a b, p.len ≤ q.len) :
    ∀ q : G.Walk b a, p.reverse.len ≤ q.len := by
  intro q
  rw [p.len_reverse]
  have := hgeo q.reverse
  rwa [q.len_reverse] at this

theorem walkIsRadial_reverse {G : PosGraph} (P : RadialParams G)
    {a b : Fin G.n} (p : G.toMultigraph.Walk a b)
    (hp : P.WalkIsRadial p) : P.WalkIsRadial p.reverse := by
  induction p with
  | nil _ => exact trivial
  | cons e hstep rest ih =>
    rw [Multigraph.Walk.reverse, P.walkIsRadial_append]
    exact ⟨ih hp.2, hp.1, trivial⟩

/-- **Lemma 5.6 (`lem:coarsepeak`)**:
Split any contiguous radial run `r` of a shortest path in `reducedGraph G T` at a vertex `m`
of minimum radius `D.r`. Then the prefix `r₁ : u → m` obeys `InwardOscBound` (`r_b ≤ K * r_a`)
and the suffix `r₂ : m → v` obeys `OutwardOscBound` (`r_a ≤ K * r_b`). -/
theorem local_coarsepeak (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {u v : Fin (reducedGraph G T).n} (r : (reducedGraph G T).toMultigraph.Walk u v)
    (hgeo : ∀ q : (reducedGraph G T).toMultigraph.Walk u v, r.len ≤ q.len)
    (hrad : (localRadialParams G T D).WalkIsRadial r) :
    ∃ (m : Fin (reducedGraph G T).n) (r₁ : (reducedGraph G T).toMultigraph.Walk u m)
      (r₂ : (reducedGraph G T).toMultigraph.Walk m v),
      r₁.append r₂ = r ∧
      (localRadialParams G T D).WalkIsRadial r₁ ∧
      (localRadialParams G T D).WalkIsRadial r₂ ∧
      (localRadialParams G T D).InwardOscBound r₁ ∧
      (localRadialParams G T D).OutwardOscBound r₂ := by
  classical
  let G' := reducedGraph G T
  let P := localRadialParams G T D
  -- Choose `m ∈ r.support` minimizing `D.r`:
  have hne : r.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr r.head_mem_support⟩
  obtain ⟨m, hm_fin, hm_min⟩ := r.support.toFinset.exists_min_image D.r hne
  have hm_sup : m ∈ r.support := List.mem_toFinset.mp hm_fin
  let r₁ := walkPrefixTo r m hm_sup
  let r₂ := r.suffixFrom m hm_sup
  have hsp : r₁.append r₂ = r := walkPrefixTo_append_suffixFrom r m hm_sup
  have ⟨hr₁, hr₂⟩ := (P.walkIsRadial_append r₁ r₂).mp (hsp.symm ▸ hrad)
  have hm_le : ∀ z ∈ r.support, D.r m ≤ D.r z := fun z hz => hm_min z (List.mem_toFinset.mpr hz)
  -- Helper: any radial geodesic `p : a → b` ending at a minimum-radius vertex obeys `InwardOscBound p`!
  have hinward : ∀ {a b : Fin G'.n} (p : G'.toMultigraph.Walk a b),
      (∀ q : G'.toMultigraph.Walk a b, p.len ≤ q.len) →
      P.WalkIsRadial p → (∀ z ∈ p.support, D.r b ≤ D.r z) → P.InwardOscBound p := by
    intro a b p
    induction p with
    | nil _ => intro _ _ _; trivial
    | cons e hstep rest ih =>
      rename_i a₀ b₀ c₀
      intro hpg ⟨he, hrr⟩ hmin
      have hrest_geo : ∀ q : G'.toMultigraph.Walk b₀ c₀, rest.len ≤ q.len := fun q => by
        have := hpg (.cons e hstep q)
        simp only [Multigraph.Walk.len] at this; linarith
      refine ⟨fun z hz => ?_, ih hrest_geo hrr (fun z hz => hmin z (List.mem_cons_of_mem _ hz))⟩
      by_contra hgt
      push Not at hgt
      change (P.K : ℝ) * D.r a₀ < D.r z at hgt
      have hM_ge : D.r z ≤ walkMaxRE G T D (.cons e hstep rest) :=
        walkMaxRE_ge_r G T D (.cons e hstep rest) (List.mem_cons_of_mem _ hz)
      have hMpos : 0 < walkMaxRE G T D (.cons e hstep rest) := by
        have := D.r_nonneg a₀
        have := P.K_real_pos
        nlinarith
      have ha0_le : D.r a₀ ≤ walkMaxRE G T D (.cons e hstep rest) / (P.K : ℝ) := by
        rw [le_div_iff₀ P.K_real_pos]; nlinarith
      have hc0_le : D.r c₀ ≤ walkMaxRE G T D (.cons e hstep rest) / (P.K : ℝ) :=
        (hmin a₀ List.mem_cons_self).trans ha0_le
      exact local_nopeak G T hmst hN D (.cons e hstep rest) hpg ⟨he, hrr⟩ hMpos ⟨ha0_le, hc0_le⟩
  -- Apply `hinward` to `r₁`:
  have hgeo₁ : ∀ q : G'.toMultigraph.Walk u m, r₁.len ≤ q.len :=
    geodesic_subwalk hgeo (show ((@Multigraph.Walk.nil G'.toMultigraph u).append r₁).append r₂ = r from hsp)
  have hmin₁ : ∀ z ∈ r₁.support, D.r m ≤ D.r z := fun z hz =>
    hm_le z (by rw [← hsp, walk_support_append_mem]; exact Or.inl hz)
  have ho₁ : P.InwardOscBound r₁ := hinward r₁ hgeo₁ hr₁ hmin₁
  -- For `r₂`, apply `hinward` to `r₂.reverse : v → m`, then translate back to `OutwardOscBound r₂`!
  have hgeo₂ : ∀ q : G'.toMultigraph.Walk m v, r₂.len ≤ q.len := by
    have hnil : ∀ {x y : Fin G'.n} (q : G'.toMultigraph.Walk x y),
        q.append (@Multigraph.Walk.nil G'.toMultigraph y) = q := by
      intro x y q; induction q with | nil _ => rfl | cons _ _ s ihs => simp [Multigraph.Walk.append, ihs]
    exact geodesic_subwalk hgeo (by rw [hnil, hsp])
  have hgeo₂_rev : ∀ q : G'.toMultigraph.Walk v m, r₂.reverse.len ≤ q.len :=
    geodesic_reverse hgeo₂
  have hmin₂_rev : ∀ z ∈ r₂.reverse.support, D.r m ≤ D.r z := fun z hz => by
    rw [walk_support_reverse_mem] at hz
    exact hm_le z (by rw [← hsp, walk_support_append_mem]; exact Or.inr hz)
  have ho₂_rev : P.InwardOscBound r₂.reverse :=
    hinward r₂.reverse hgeo₂_rev (walkIsRadial_reverse P r₂ hr₂) hmin₂_rev
  -- Translate `InwardOscBound p.reverse → OutwardOscBound p`!
  have hrev_to_out : ∀ {a b : Fin G'.n} (p : G'.toMultigraph.Walk a b),
      P.InwardOscBound p.reverse → P.OutwardOscBound p := by
    have hsplit_inw : ∀ {x y z : Fin G'.n} (p : G'.toMultigraph.Walk x y) (q : G'.toMultigraph.Walk y z),
        P.InwardOscBound (p.append q) →
        P.InwardOscBound p ∧ ∀ a ∈ p.support, ∀ c ∈ q.support, P.coord c ≤ (P.K : ℝ) * P.coord a := by
      intro x y z p q
      induction p with
      | nil x =>
        intro hq
        refine ⟨trivial, fun a ha c hc => ?_⟩
        simp only [Multigraph.Walk.support, List.mem_singleton] at ha; subst ha
        cases q with
        | nil _ =>
          simp only [Multigraph.Walk.support, List.mem_singleton] at hc; subst hc
          nlinarith [P.K_real_ge_two, P.coord_nonneg c]
        | cons _ _ r' =>
          simp only [Multigraph.Walk.support, List.mem_cons] at hc
          rcases hc with rfl | hc'
          · nlinarith [P.K_real_ge_two, P.coord_nonneg c]
          · exact hq.1 c hc'
      | cons e hst rest ih =>
        rename_i x₀ y₀ z₀
        intro hcons
        obtain ⟨hih_inw, hih_cross⟩ := ih q hcons.2
        refine ⟨⟨fun c hc => hcons.1 c ((walk_support_append_mem rest q c).mpr (Or.inl hc)), hih_inw⟩,
          fun a ha c hc => ?_⟩
        simp only [Multigraph.Walk.support, List.mem_cons] at ha
        rcases ha with rfl | har
        · exact hcons.1 c ((walk_support_append_mem rest q c).mpr (Or.inr hc))
        · exact hih_cross a har c hc
    intro a b p
    induction p with
    | nil _ => intro _; trivial
    | cons e hstep rest ih =>
      rename_i a₀ b₀ c₀
      intro hrev
      rw [Multigraph.Walk.reverse] at hrev
      obtain ⟨hrest_rev, hcross⟩ := hsplit_inw rest.reverse (.cons e (G'.toMultigraph.edgeStep_symm hstep) (.nil a₀)) hrev
      refine ⟨fun z hz => ?_, ih hrest_rev⟩
      have hz_rev : z ∈ rest.reverse.support := (walk_support_reverse_mem rest z).mpr hz
      have ha_mem : a₀ ∈ (Multigraph.Walk.cons e (G'.toMultigraph.edgeStep_symm hstep) (.nil a₀)).support :=
        List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
      exact hcross z hz_rev a₀ ha_mem
  exact ⟨m, r₁, r₂, hsp, hr₁, hr₂, ho₁, hrev_to_out r₂ ho₂_rev⟩

/-- **Lemma 5.7 (`lem:lift`)**:
For `N > 2 * (L N)^4`, the local radial state representation on `reducedGraph G T` has:
1. `≤ 4 * N` states and `≤ 8 * m + 2 * N` directed arcs;
2. exact realization of every physical geodesic from its native inward entry copy, with
   no underestimates (so minimum state distance over copies of `t` equals `G.dist s t`);
3. an acyclic macro-free block quotient (`blockQuotient_isDAG`). -/
theorem local_state_graph_lift (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    let P := localRadialParams G T D
    Fintype.card (RadialParams.StateVertex P) ≤ 4 * G.n ∧
    P.blockQuotientDigraph.IsDAG ∧
    (∀ (s t : Fin (reducedGraph G T).n) (p : (reducedGraph G T).toMultigraph.Walk s t),
      (∀ q : (reducedGraph G T).toMultigraph.Walk s t, p.len ≤ q.len) →
      ∃ z : RadialParams.StateVertex P, P.statePhys z = t ∧
        ∃ q : P.StateWalk (P.inNativeState s) z, q.len = p.len) ∧
    (∀ (s t : Fin (reducedGraph G T).n) (z : RadialParams.StateVertex P), P.statePhys z = t →
      ∀ q : P.StateWalk (P.inNativeState s) z,
        G.toMultigraph.dist s t ≤ (q.len : WithTop ℝ)) := by
  let P := localRadialParams G T D
  refine ⟨P.card_stateVertex_le, P.blockQuotient_isDAG, ?_, ?_⟩
  · intro s t p hgeo
    exact P.radial_geodesic_lift p fun r hrad ⟨p₁, p₂, heq⟩ =>
      local_coarsepeak G T hmst hN D r (geodesic_subwalk hgeo heq) hrad
  · intro s t z hpt q
    rw [← reducedGraph_dist_eq G T s t]
    have hp := (reducedGraph G T).toMultigraph.dist_le_walk q.project
    rw [q.project_len] at hp
    change (reducedGraph G T).toMultigraph.dist s (P.statePhys z) ≤ (q.len : WithTop ℝ) at hp
    rw [hpt] at hp
    exact hp

/-- Expressing `localLogK (localB N) = O(log log (N + 4))`:
`1 + localLogK (localB N) ≤ 6 + 4 * Nat.clog 2 (L N + 2)`. -/
theorem localLogK_le_clog_L (N : ℕ) :
    1 + localLogK (localB N) ≤ 6 + 4 * Nat.clog 2 (L N + 2) := by
  unfold localLogK localB
  have hL : 1 ≤ L N := L_ge_one N
  have h1 : 8 * ((L N) ^ 4 + 1) ≤ 16 * (L N + 2) ^ 4 := by
    have : (L N) ^ 4 ≤ (L N + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have : 1 ≤ (L N + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    omega
  have h2 : (L N + 2) ^ 4 ≤ (2 ^ Nat.clog 2 (L N + 2)) ^ 4 :=
    Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) (L N + 2)) 4
  have h3 : 16 * (2 ^ Nat.clog 2 (L N + 2)) ^ 4 = 2 ^ (4 + 4 * Nat.clog 2 (L N + 2)) := by
    rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, mul_comm 4]
  have h4 : 8 * ((L N) ^ 4 + 1) ≤ 2 ^ (4 + 4 * Nat.clog 2 (L N + 2)) := by
    calc 8 * ((L N) ^ 4 + 1) ≤ 16 * (L N + 2) ^ 4 := h1
      _ ≤ 16 * (2 ^ Nat.clog 2 (L N + 2)) ^ 4 := Nat.mul_le_mul_left 16 h2
      _ = 2 ^ (4 + 4 * Nat.clog 2 (L N + 2)) := h3
  have h5 : Nat.clog 2 (8 * ((L N) ^ 4 + 1)) ≤ 4 + 4 * Nat.clog 2 (L N + 2) :=
    Nat.clog_le_of_le_pow h4
  omega

end LocalStateGraph

end SSSP.Local
