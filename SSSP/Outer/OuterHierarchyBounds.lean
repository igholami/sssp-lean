import SSSP.Outer.OuterGridConstructionCost
import SSSP.Outer.OuterPartitionHierarchy

/-! Size bounds used by the Lemma 8.4 cost proof: logarithmic scale factors, the number of
corridor cut edges, and the linear bound on the traced grid construction. -/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-- Every corridor cut edge is the first cut edge on the tree path from its far owner to a
fixed pivot, so `|cutEdges| ≤ |A|`. -/
theorem outer_cutEdges_card_le {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) : D.cutEdges.card ≤ D.A.card := by
  obtain ⟨p0, hp0⟩ := D.A_nonempty
  let side : Fin G.m → Fin G.n := fun e =>
    if p0 ∈ fundamentalCut T e then G.v e else G.u e
  let otherSide : Fin G.m → Fin G.n := fun e =>
    if p0 ∈ fundamentalCut T e then G.u e else G.v e
  have hmaps : ∀ e ∈ D.cutEdges, D.owner (side e) ∈ D.A := fun e _ => D.owner_mem_A _
  -- Prove `e` is the FIRST cut edge along `treePath T (D.owner (side e)) p0`!
  have hfirst_cut : ∀ e ∈ D.cutEdges,
      (treePath T (D.owner (side e)) p0).edgeList.find? (fun f => decide (f ∈ D.cutEdges)) = some e := by
    intro e he
    have heT : e ∈ T.edges := D.cutEdges_sub he
    have hreach_own : ReachableIn G.toMultigraph (T.edges \ D.cutEdges) (D.owner (side e)) (side e) :=
      reachableIn_symm (D.owner_reachable (side e))
    obtain ⟨w1, hw1_use⟩ := hreach_own
    -- `treePath T (D.owner (side e)) (side e)` uses ONLY edges in `T.edges \ D.cutEdges`!
    have hp1_nocut : ∀ f ∈ (treePath T (D.owner (side e)) (side e)).edgeList, f ∉ D.cutEdges := by
      intro f hf hf_cut
      have hfT : f ∈ T.edges := D.cutEdges_sub hf_cut
      have hsep := (mem_treePath_edgeList_iff_separates T hfT (D.owner (side e)) (side e)).mp hf
      have hnot_f : ∀ g ∈ w1.edgeList, g ≠ f := fun g hg => by
        have hg_in := (walkUsesOnly_iff_mem_edgeList (T.edges \ D.cutEdges) w1).mp hw1_use g hg
        exact fun hgf => (Finset.mem_sdiff.mp hg_in).2 (hgf ▸ hf_cut)
      obtain ⟨g, hg_mem, hg_cross⟩ := walk_exists_cut_edge (fundamentalCut T f) w1 hsep
      have hgT : g ∈ T.edges := (Finset.mem_sdiff.mp ((walkUsesOnly_iff_mem_edgeList _ w1).mp hw1_use g hg_mem)).1
      exact not_crossesCut_of_mem_erase T (Finset.mem_erase.mpr ⟨hnot_f g hg_mem, hgT⟩) hg_cross
    -- `e` does NOT lie on `treePath T (otherSide e) p0` (same side of `fundamentalCut T e`!):
    have hp2_noe : e ∉ (treePath T (otherSide e) p0).edgeList := by
      intro hmem
      have hsep := (mem_treePath_edgeList_iff_separates T heT (otherSide e) p0).mp hmem
      dsimp only [otherSide] at hsep
      split_ifs at hsep with hp0_in
      · rcases hsep with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 hp0_in
        · exact h1 (u_mem_fundamentalCut T e)
      · rcases hsep with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact v_notMem_fundamentalCut T heT h1
        · exact hp0_in h2
    -- Build the simple tree path from `D.owner (side e)` to `p0` as `p1 ++ [e] ++ p2`!
    let p1 := treePath T (D.owner (side e)) (side e)
    let p2 := treePath T (otherSide e) p0
    have hstep_e : G.toMultigraph.EdgeStep (side e) (otherSide e) e := by
      dsimp only [side, otherSide]; split_ifs
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    let wfull := p1.append (.cons e hstep_e p2)
    -- Every edge of `wfull` is in `T.edges`, and `wfull.edgeList` has NO duplicates (Wait: `p1` is on `side e`
    -- side of `e`, `p2` is on `otherSide e` side of `e`, so their vertex supports are disjoint!)
    have hwfull_T : WalkUsesOnly T.edges wfull :=
      (walkUsesOnly_append _ _).mpr ⟨treePath_usesOnly T _ _,
        ⟨heT, treePath_usesOnly T _ _⟩⟩
    have hside_eq : ∀ z ∈ p1.support, (z ∈ fundamentalCut T e) ↔ (side e ∈ fundamentalCut T e) := by
      intro z hz
      by_contra hne
      have hsep : (z ∈ fundamentalCut T e ∧ side e ∉ fundamentalCut T e) ∨
          (z ∉ fundamentalCut T e ∧ side e ∈ fundamentalCut T e) := by
        by_cases h1 : z ∈ fundamentalCut T e <;> by_cases h2 : side e ∈ fundamentalCut T e <;> tauto
      obtain ⟨g, hg_mem, hg_cross⟩ := walk_exists_cut_edge (fundamentalCut T e) (p1.suffixFrom z hz) hsep
      have hg_p1 : g ∈ p1.edgeList := by
        have hcat := congrArg (Multigraph.Walk.edgeList G.toMultigraph) (walkPrefixTo_append_suffixFrom p1 z hz)
        rw [walk_edgeList_append] at hcat
        rw [← hcat]; exact List.mem_append_right _ hg_mem
      have hgT : g ∈ T.edges := (walkUsesOnly_iff_mem_edgeList T.edges p1).mp (treePath_usesOnly T _ _) g hg_p1
      have hge : g ≠ e := fun h => hp1_nocut g hg_p1 (h ▸ he)
      exact not_crossesCut_of_mem_erase T (Finset.mem_erase.mpr ⟨hge, hgT⟩) hg_cross
    have hother_eq : ∀ z ∈ p2.support, (z ∈ fundamentalCut T e) ↔ (otherSide e ∈ fundamentalCut T e) := by
      intro z hz
      by_contra hne
      have hsep : (otherSide e ∈ fundamentalCut T e ∧ z ∉ fundamentalCut T e) ∨
          (otherSide e ∉ fundamentalCut T e ∧ z ∈ fundamentalCut T e) := by
        by_cases h1 : z ∈ fundamentalCut T e <;> by_cases h2 : otherSide e ∈ fundamentalCut T e <;> tauto
      obtain ⟨g, hg_mem, hg_cross⟩ := walk_exists_cut_edge (fundamentalCut T e) (walkPrefixTo p2 z hz) hsep
      have hg_p2 : g ∈ p2.edgeList := by
        have hcat := congrArg (Multigraph.Walk.edgeList G.toMultigraph) (walkPrefixTo_append_suffixFrom p2 z hz)
        rw [walk_edgeList_append] at hcat
        rw [← hcat]; exact List.mem_append_left _ hg_mem
      have hgT : g ∈ T.edges := (walkUsesOnly_iff_mem_edgeList T.edges p2).mp (treePath_usesOnly T _ _) g hg_p2
      have hge : g ≠ e := fun h => hp2_noe (by rwa [h] at hg_p2)
      exact not_crossesCut_of_mem_erase T (Finset.mem_erase.mpr ⟨hge, hgT⟩) hg_cross
    have hdiff_side : (side e ∈ fundamentalCut T e) ≠ (otherSide e ∈ fundamentalCut T e) := by
      dsimp only [side, otherSide]; split_ifs
      · simp [u_mem_fundamentalCut T e, v_notMem_fundamentalCut T heT]
      · simp [u_mem_fundamentalCut T e, v_notMem_fundamentalCut T heT]
    have hdisj_supp : ∀ z, z ∈ p1.support → z ∈ p2.support → False := fun z hz1 hz2 => by
      have h1 := hside_eq z hz1; have h2 := hother_eq z hz2
      exact hdiff_side (propext (h1.symm.trans h2))
    have hwfull_nd : wfull.support.Nodup := by
      have h1 : p1.support.Nodup := treePath_nodup T _ _
      have h2 : p2.support.Nodup := treePath_nodup T _ _
      -- `wfull.support = p1.support ++ p2.support`? Actually `append` drops the duplicate junction vertex
      -- Wait: `wfull = p1.append (.cons e hstep_e p2)` has support `p1.support ++ p2.support` because
      -- `p1` ends at `side e` and `.cons e ... p2` starts at `side e` then goes to `p2`!
      have hsupp : ∀ {a b c : Fin G.n} (r : G.toMultigraph.Walk a b) (e0 : Fin G.m)
          (hst : G.toMultigraph.EdgeStep b c e0) (s : G.toMultigraph.Walk c p0),
          (r.append (.cons e0 hst s)).support = r.support ++ s.support := by
        intro a b c r e0 hst s
        induction r with
        | nil _ => rfl
        | cons _ _ r' ih => simp [Multigraph.Walk.append, Multigraph.Walk.support, ih]
      rw [hsupp]
      exact List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hdisj_supp a ha (hab ▸ hb)⟩
    have huniq : wfull = treePath T (D.owner (side e)) p0 :=
      treePath_unique T wfull hwfull_nd hwfull_T
    rw [← huniq]
    have hel : wfull.edgeList = p1.edgeList ++ e :: p2.edgeList := by
      simp [wfull, walk_edgeList_append, Multigraph.Walk.edgeList]
    rw [hel, List.find?_append]
    have hnone : p1.edgeList.find? (fun f => decide (f ∈ D.cutEdges)) = none := by
      rw [List.find?_eq_none]
      intro f hf; simp [hp1_nocut f hf]
    rw [hnone]; simp [he]
  have hinj : Set.InjOn (fun e => D.owner (side e)) (D.cutEdges : Set (Fin G.m)) := by
    intro e1 he1 e2 he2 heq
    dsimp only at heq
    have h1 := hfirst_cut e1 he1
    have h2 := hfirst_cut e2 he2
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  exact Finset.card_le_card_of_injOn (fun e => D.owner (side e)) hmaps hinj

/-- Helper bound: when `b = (L N)^64 < N` and `cert.P ≤ C_P * (L N)^d_P` (`C_P ≥ 1`),
`log₂(outerF) ≤ O(log(L N))` and `log₂(log₂(outerF)) ≤ O(τ(N))`. -/
theorem outer_logF_bounds {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (D : OwnerDecomp G T ((L G.n) ^ 64)) (cert : RouteCertificate (projectedPivotGraph D))
    (C_P d_P : ℕ) (hCP : 1 ≤ C_P) (hdP : 1 ≤ d_P)
    (hP_le : cert.P ≤ (C_P : ℝ) * ((L G.n : ℝ) ^ d_P)) :
    let logF := Nat.clog 2 (outerFNat D cert + 2) + 1
    let logLogF := Nat.clog 2 (logF + 2) + 1
    (logF : ℝ) ≤ (220 + d_P + Nat.clog 2 (C_P + 2) : ℝ) * (L G.n : ℝ) ∧
    (logLogF : ℝ) ≤ (20 + Real.logb 2 ((220 + d_P + Nat.clog 2 (C_P + 2) : ℕ) : ℝ)) * tau G.n := by
  intro logF logLogF
  have hL1 : 1 ≤ L G.n := L_ge_one G.n
  have hL2 : 2 ≤ L G.n := L_ge_two G.n G.n_pos
  set xL : ℝ := (L G.n : ℝ)
  have hL_real : (2 : ℝ) ≤ xL := by dsimp only [xL]; exact_mod_cast hL2
  have hxL_nn : (0 : ℝ) ≤ xL := by linarith
  have hh_eq : D.h = (L G.n) ^ 64 + 1 := rfl
  have hh_le : (D.h : ℝ) ≤ 2 * xL ^ 64 := by
    rw [hh_eq]; push_cast
    have : (1 : ℝ) ≤ xL ^ 64 := one_le_pow₀ (by linarith)
    linarith
  have hF_up := outerF_le_upper D cert
  set Kexp := 220 + d_P + Nat.clog 2 (C_P + 2)
  have hCP_pow : (C_P : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (C_P + 2) := by
    have h1 : C_P + 2 ≤ 2 ^ Nat.clog 2 (C_P + 2) := Nat.le_pow_clog (by norm_num) (C_P + 2)
    have h2 : ((C_P + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (C_P + 2) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hP1_le : cert.P + 1 ≤ 2 * (C_P : ℝ) * xL ^ d_P := by
    have hC1 : (1 : ℝ) ≤ (C_P : ℝ) := by exact_mod_cast hCP
    have hLpow1 : (1 : ℝ) ≤ xL ^ d_P := one_le_pow₀ (by linarith)
    have h1 : (1 : ℝ) ≤ (C_P : ℝ) * xL ^ d_P := one_le_mul_of_one_le_of_one_le hC1 hLpow1
    linarith
  have h2h1 : 2 * (D.h : ℝ) + 1 ≤ 5 * xL ^ 64 := by
    have : (1 : ℝ) ≤ xL ^ 64 := one_le_pow₀ (by linarith)
    linarith
  have h8sq : (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 ≤ (4096 : ℝ) ^ 2 * xL ^ 128 := by
    have h1 : 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) ≤ 4096 * xL ^ 64 := by linarith
    have hnn : 0 ≤ 8 * (16 : ℝ) ^ 2 * (D.h : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have h2 : (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 ≤ (4096 * xL ^ 64) ^ 2 :=
      pow_le_pow_left₀ hnn h1 2
    have h3 : (4096 * xL ^ 64) ^ 2 = (4096 : ℝ) ^ 2 * xL ^ 128 := by
      rw [mul_pow, ← pow_mul]
    linarith
  have hF2_le : (outerFNat D cert + 2 : ℝ) ≤ (2 : ℝ) ^ (35 + Nat.clog 2 (C_P + 2)) * xL ^ (d_P + 192) := by
    have hF' : (outerFNat D cert : ℝ) ≤
        4 * (cert.P + 1) * (2 * (D.h : ℝ) + 1) * (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 + 4 := hF_up
    have hCnn : (0 : ℝ) ≤ (C_P : ℝ) := Nat.cast_nonneg _
    have hprod1 : 4 * (cert.P + 1) * (2 * (D.h : ℝ) + 1) ≤ 40 * (C_P : ℝ) * xL ^ (d_P + 64) := by
      have ha : 0 ≤ 4 * (cert.P + 1) := by linarith [cert.P_ge_one]
      have hb : 0 ≤ 2 * (D.h : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _; linarith
      have h1 : 4 * (cert.P + 1) ≤ 4 * (2 * (C_P : ℝ) * xL ^ d_P) := by linarith
      have h1_nn : 0 ≤ 4 * (2 * (C_P : ℝ) * xL ^ d_P) :=
        mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hCnn) (pow_nonneg hxL_nn _))
      calc 4 * (cert.P + 1) * (2 * (D.h : ℝ) + 1)
          ≤ (4 * (2 * (C_P : ℝ) * xL ^ d_P)) * (5 * xL ^ 64) := mul_le_mul h1 h2h1 hb h1_nn
        _ = 40 * (C_P : ℝ) * (xL ^ d_P * xL ^ 64) := by ring
        _ = 40 * (C_P : ℝ) * xL ^ (d_P + 64) := by rw [← pow_add]
    have hprod2 : 4 * (cert.P + 1) * (2 * (D.h : ℝ) + 1) * (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 ≤
        40 * (4096 : ℝ) ^ 2 * (C_P : ℝ) * xL ^ (d_P + 192) := by
      have hnn_lhs : 0 ≤ (8 * (16 : ℝ) ^ 2 * (D.h : ℝ)) ^ 2 := sq_nonneg _
      have hnn_rhs : 0 ≤ 40 * (C_P : ℝ) * xL ^ (d_P + 64) :=
        mul_nonneg (mul_nonneg (by norm_num) hCnn) (pow_nonneg hxL_nn _)
      calc _ ≤ (40 * (C_P : ℝ) * xL ^ (d_P + 64)) * ((4096 : ℝ) ^ 2 * xL ^ 128) :=
            mul_le_mul hprod1 h8sq hnn_lhs hnn_rhs
        _ = 40 * (4096 : ℝ) ^ 2 * (C_P : ℝ) * (xL ^ (d_P + 64) * xL ^ 128) := by ring
        _ = 40 * (4096 : ℝ) ^ 2 * (C_P : ℝ) * xL ^ (d_P + 192) := by
            rw [← pow_add, show d_P + 64 + 128 = d_P + 192 by omega]
    have hconst : 40 * (4096 : ℝ) ^ 2 + 6 ≤ (2 : ℝ) ^ 35 := by norm_num
    have hge1 : (1 : ℝ) ≤ (C_P : ℝ) * xL ^ (d_P + 192) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hCP) (one_le_pow₀ (by linarith))
    have hterm_nn : 0 ≤ (C_P : ℝ) * xL ^ (d_P + 192) := by linarith
    have h2_35_nn : (0 : ℝ) ≤ (2 : ℝ) ^ 35 := by norm_num
    calc (outerFNat D cert + 2 : ℝ)
        ≤ 40 * (4096 : ℝ) ^ 2 * ((C_P : ℝ) * xL ^ (d_P + 192)) + 6 := by linarith
      _ ≤ (40 * (4096 : ℝ) ^ 2 + 6) * ((C_P : ℝ) * xL ^ (d_P + 192)) := by linarith
      _ ≤ (2 : ℝ) ^ 35 * ((2 : ℝ) ^ Nat.clog 2 (C_P + 2) * xL ^ (d_P + 192)) := by
          have h1 : (C_P : ℝ) * xL ^ (d_P + 192) ≤ (2 : ℝ) ^ Nat.clog 2 (C_P + 2) * xL ^ (d_P + 192) :=
            mul_le_mul_of_nonneg_right hCP_pow (pow_nonneg hxL_nn _)
          exact mul_le_mul hconst h1 hterm_nn h2_35_nn
      _ = ((2 : ℝ) ^ 35 * (2 : ℝ) ^ Nat.clog 2 (C_P + 2)) * xL ^ (d_P + 192) := by ring
      _ = (2 : ℝ) ^ (35 + Nat.clog 2 (C_P + 2)) * xL ^ (d_P + 192) := by rw [← pow_add]
  -- Now bound `clog 2 (outerFNat + 2) + 1 ≤ (36 + clog 2 (C_P + 2)) + (d_P + 192) * clog 2 (L N)`!
  have hlogF_nat : logF ≤ 36 + Nat.clog 2 (C_P + 2) + (d_P + 192) * Nat.clog 2 (L G.n + 2) := by
    have hL_clog : xL ≤ (2 : ℝ) ^ Nat.clog 2 (L G.n + 2) := by
      have h1 : L G.n + 2 ≤ 2 ^ Nat.clog 2 (L G.n + 2) := Nat.le_pow_clog (by norm_num) _
      have h2 : ((L G.n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (L G.n + 2) := by exact_mod_cast h1
      push_cast at h2; linarith
    have hpow_le : (outerFNat D cert + 2 : ℝ) ≤
        (2 : ℝ) ^ (35 + Nat.clog 2 (C_P + 2) + (d_P + 192) * Nat.clog 2 (L G.n + 2)) := by
      calc (outerFNat D cert + 2 : ℝ)
          ≤ (2 : ℝ) ^ (35 + Nat.clog 2 (C_P + 2)) * xL ^ (d_P + 192) := hF2_le
        _ ≤ (2 : ℝ) ^ (35 + Nat.clog 2 (C_P + 2)) * ((2 : ℝ) ^ Nat.clog 2 (L G.n + 2)) ^ (d_P + 192) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxL_nn hL_clog _) (pow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (35 + Nat.clog 2 (C_P + 2) + (d_P + 192) * Nat.clog 2 (L G.n + 2)) := by
            rw [← pow_mul, ← pow_add, mul_comm (Nat.clog 2 (L G.n + 2)) (d_P + 192)]
    have hnat_pow : outerFNat D cert + 2 ≤ 2 ^ (35 + Nat.clog 2 (C_P + 2) + (d_P + 192) * Nat.clog 2 (L G.n + 2)) := by
      exact_mod_cast hpow_le
    have hcl := Nat.clog_le_of_le_pow hnat_pow
    dsimp only [logF]; omega
  -- Part 1: `(logF : ℝ) ≤ Kexp * L N` (using `clog 2 (L N + 2) ≤ L N` for `L N ≥ 2`? Wait: for `L N = 2`, `clog 2 4 = 2 = L N`!).
  have hclog_le_L : Nat.clog 2 (L G.n + 2) ≤ L G.n := by
    apply Nat.clog_le_of_le_pow
    have h2 : ∀ n : ℕ, 2 ≤ n → n + 2 ≤ 2 ^ n := by
      intro n hn; induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
    exact h2 (L G.n) hL2
  have hpart1 : (logF : ℝ) ≤ (Kexp : ℝ) * (L G.n : ℝ) := by
    have h1 : logF ≤ Kexp * L G.n := by
      have hmul : (d_P + 192) * Nat.clog 2 (L G.n + 2) ≤ (d_P + 192) * L G.n :=
        Nat.mul_le_mul_left _ hclog_le_L
      have h2 : 36 + Nat.clog 2 (C_P + 2) ≤ (28 + Nat.clog 2 (C_P + 2)) * L G.n := by
        have h3 : (28 + Nat.clog 2 (C_P + 2)) * 2 ≤ (28 + Nat.clog 2 (C_P + 2)) * L G.n :=
          Nat.mul_le_mul_left _ hL2
        omega
      have h3 : (28 + Nat.clog 2 (C_P + 2)) * L G.n + (d_P + 192) * L G.n = Kexp * L G.n := by
        dsimp only [Kexp]; ring
      omega
    have h1' : (logF : ℝ) ≤ ((Kexp * L G.n : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1' ⊢; exact h1'
  -- Part 2: `logLogF ≤ (20 + logb 2 Kexp) * tau G.n`
  have hpart2 : (logLogF : ℝ) ≤ (20 + Real.logb 2 (Kexp : ℝ)) * tau G.n := by
    have hcl_pos : 1 ≤ Nat.clog 2 (L G.n + 2) := Nat.clog_pos (by norm_num) (by omega)
    have hlogF2 : logF + 2 ≤ Kexp * (Nat.clog 2 (L G.n + 2) + 2) := by
      have h1 : 38 + Nat.clog 2 (C_P + 2) + (d_P + 192) * Nat.clog 2 (L G.n + 2) ≤
          (220 + d_P + Nat.clog 2 (C_P + 2)) * (Nat.clog 2 (L G.n + 2) + 2) := by
        nlinarith only [hcl_pos]
      dsimp only [Kexp]; omega
    have hcl_le := clog_le_logb_two_add_one (logF + 2) (by omega)
    have hK_pos : (0 : ℝ) < (Kexp : ℝ) := by
      have : 1 ≤ Kexp := by omega
      exact_mod_cast this
    have hcl_r_pos : (0 : ℝ) < ((Nat.clog 2 (L G.n + 2) + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Nat.clog 2 (L G.n + 2) + 2)
    have hlog_prod : Real.logb 2 ((logF + 2 : ℕ) : ℝ) ≤
        Real.logb 2 (Kexp : ℝ) + Real.logb 2 ((Nat.clog 2 (L G.n + 2) + 2 : ℕ) : ℝ) := by
      have hlogF2_pos : (0 : ℝ) < ((logF + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < logF + 2)
      calc Real.logb 2 ((logF + 2 : ℕ) : ℝ)
          ≤ Real.logb 2 ((Kexp : ℝ) * ((Nat.clog 2 (L G.n + 2) + 2 : ℕ) : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hlogF2_pos (by exact_mod_cast hlogF2)
        _ = Real.logb 2 (Kexp : ℝ) + Real.logb 2 ((Nat.clog 2 (L G.n + 2) + 2 : ℕ) : ℝ) :=
            Real.logb_mul (ne_of_gt hK_pos) (ne_of_gt hcl_r_pos)
    have hcl_clog : Real.logb 2 ((Nat.clog 2 (L G.n + 2) + 2 : ℕ) : ℝ) ≤
        (Nat.clog 2 (Nat.clog 2 (L G.n + 2) + 2) : ℝ) := by
      have hpow : ((Nat.clog 2 (L G.n + 2) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.clog 2 (L G.n + 2) + 2) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) _
      calc Real.logb 2 ((Nat.clog 2 (L G.n + 2) + 2 : ℕ) : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 (Nat.clog 2 (L G.n + 2) + 2)) :=
            Real.logb_le_logb_of_le (by norm_num) hcl_r_pos hpow
        _ = (Nat.clog 2 (Nat.clog 2 (L G.n + 2) + 2) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have htau_cl := clog_clog_L_le_tau G.n
    have htau2 := tau_ge_two G.n
    have hlogK_nn : 0 ≤ Real.logb 2 (Kexp : ℝ) := Real.logb_nonneg (by norm_num) (by
      have : 200 ≤ Kexp := by omega
      exact_mod_cast (by omega : 1 ≤ Kexp))
    dsimp only [logLogF]; push_cast
    nlinarith only [hcl_le, hlog_prod, hcl_clog, htau_cl, htau2, hlogK_nn]
  exact ⟨by push_cast [Kexp] at hpart1; exact hpart1, hpart2⟩

/-- Absolute constant of the traced Lemma 8.4 grid construction. -/
noncomputable def outerGridConstant (C_dict K : ℕ) : ℝ :=
  100 * (7000 + 400 * ((C_dict + 1 : ℕ) : ℝ) * ((1 + K + Nat.clog 2 (4 * (C_dict + 2)) : ℕ) : ℝ) +
    20 * (20 + Real.logb 2 (K : ℝ)))

theorem outerFExp_lt_logF {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) :
    outerFExp D cert < Nat.clog 2 (outerFNat D cert + 2) := by
  have h1 : outerFNat D cert + 2 ≤ 2 ^ Nat.clog 2 (outerFNat D cert + 2) := Nat.le_pow_clog (by norm_num) _
  have h2 : outerFNat D cert = 2 ^ outerFExp D cert := rfl
  have h3 : 2 ^ outerFExp D cert < 2 ^ Nat.clog 2 (outerFNat D cert + 2) := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3

theorem clog_mul_pow_le (a y : ℕ) (j : ℕ) (h : a ≤ 2 ^ j) :
    Nat.clog 2 (a * y) ≤ j + Nat.clog 2 y := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul h (Nat.le_pow_clog (by norm_num) y)

set_option maxHeartbeats 1600000 in
/-- Natural-number work bound of the traced grid construction. -/
theorem outerGridWork_nat {n m k nb Nst cut c K Cd L logF : ℕ} (hL : 1 ≤ L)
    (u : ℕ) (hpiv : u * L ^ 10 ≤ 2 * n) (hk : k ≤ Cd * (2 * u) * L ^ 2) (hcut : cut ≤ 2 * u)
    (hc : c + 1 ≤ logF) (hlogF : logF ≤ K * L) (hnb : nb ≤ 4 * n) (hNst : Nst ≤ 6 * n)
    (hlog : Nat.log 2 nb + 1 ≤ L + 3) (hn2 : n + 2 ≤ 2 ^ L) (hn : 1 ≤ n) :
    let len := cut + k
    1100 * m + 1200 * n + 1200 * nb + 3 + 2 * k + 46 * Nst +
        k * ((Nat.log 2 nb + 1) * (2 * c + 1) + 9) +
        (6 + 3 * c) * k + (3 * Nat.clog 2 (len + 2) * len + (15 + 25 * c) * len) +
        k * (3 * c + 10 * (Nat.clog 2 ((5 * c + 1) * len + 2) + 1) + 7) +
        nb * (5 * Nat.clog 2 (5 * c + 3) + 13) ≤
      1100 * m + (7000 + 400 * (Cd + 1) * (1 + K + Nat.clog 2 (4 * (Cd + 2)))) * n +
        20 * n * (Nat.clog 2 (logF + 2) + 1) := by
  intro len
  set Cc := Nat.clog 2 (4 * (Cd + 2))
  have hL2 : L ^ 2 ≤ L ^ 10 := Nat.pow_le_pow_right hL (by norm_num)
  have hL3 : L ^ 3 ≤ L ^ 10 := Nat.pow_le_pow_right hL (by norm_num)
  have hL4 : L ^ 4 ≤ L ^ 10 := Nat.pow_le_pow_right hL (by norm_num)
  have huL2 : u * L ^ 2 ≤ 2 * n := (Nat.mul_le_mul_left u hL2).trans hpiv
  have huL3 : u * L ^ 3 ≤ 2 * n := (Nat.mul_le_mul_left u hL3).trans hpiv
  have huL4 : u * L ^ 4 ≤ 2 * n := (Nat.mul_le_mul_left u hL4).trans hpiv
  have hcKL : c ≤ K * L := by omega
  -- sizes
  have hk' : k ≤ 2 * Cd * (u * L ^ 2) := by nlinarith
  have hkn : k ≤ 4 * Cd * n := by nlinarith
  have hlen : len ≤ 2 * (Cd + 1) * (u * L ^ 2) := by
    have : cut ≤ 2 * (u * L ^ 2) := by
      have : u ≤ u * L ^ 2 := Nat.le_mul_of_pos_right u (Nat.one_le_pow _ _ hL)
      omega
    change cut + k ≤ _; nlinarith
  have hlenn : len ≤ 4 * (Cd + 1) * n := by nlinarith
  -- logarithms
  have hclen : Nat.clog 2 (len + 2) ≤ Cc + L := by
    have h1 : len + 2 ≤ 4 * (Cd + 2) * (n + 2) := by nlinarith
    have h2 : Nat.clog 2 (len + 2) ≤ Nat.clog 2 (4 * (Cd + 2) * (n + 2)) := Nat.clog_mono_right 2 h1
    have h3 := clog_mul_pow_le (4 * (Cd + 2)) (n + 2) Cc (Nat.le_pow_clog (by norm_num) _)
    have h4 : Nat.clog 2 (n + 2) ≤ L := Nat.clog_le_of_le_pow hn2
    omega
  have hclen2 : Nat.clog 2 ((5 * c + 1) * len + 2) ≤ 5 * c + 1 + (Cc + L) := by
    have h1 : (5 * c + 1) * len + 2 ≤ (5 * c + 1) * (len + 2) := by nlinarith
    have h2 := clog_mul_pow_le (5 * c + 1) (len + 2) (5 * c + 1) (le_of_lt Nat.lt_two_pow_self)
    have h3 := Nat.clog_mono_right 2 h1
    omega
  have hclog5 : Nat.clog 2 (5 * c + 3) ≤ Nat.clog 2 (logF + 2) + 3 := by
    have h1 : 5 * c + 3 ≤ 2 ^ 3 * (logF + 2) := by omega
    have h2 := clog_mul_pow_le (2 ^ 3) (logF + 2) 3 (le_refl _)
    have h3 := Nat.clog_mono_right 2 h1
    omega
  -- term bounds
  have t1 : k * ((Nat.log 2 nb + 1) * (2 * c + 1) + 9) ≤ 4 * Cd * (12 * K + 9) * n := by
    have h1 : (Nat.log 2 nb + 1) * (2 * c + 1) + 9 ≤ (12 * K + 9) * L ^ 2 := by
      have hK : 1 ≤ K := by
        rcases Nat.eq_zero_or_pos K with h | h
        · subst h; simp at hlogF; omega
        · exact h
      have e1 : (Nat.log 2 nb + 1) * (2 * c + 1) ≤ (L + 3) * (2 * K * L + 1) :=
        Nat.mul_le_mul hlog (Nat.add_le_add_right (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hcKL) 1)
      nlinarith
    calc k * ((Nat.log 2 nb + 1) * (2 * c + 1) + 9) ≤ (2 * Cd * (u * L ^ 2)) * ((12 * K + 9) * L ^ 2) :=
          Nat.mul_le_mul hk' h1
      _ = 2 * Cd * (12 * K + 9) * (u * L ^ 4) := by ring
      _ ≤ 2 * Cd * (12 * K + 9) * (2 * n) := Nat.mul_le_mul_left _ huL4
      _ = 4 * Cd * (12 * K + 9) * n := by ring
  have t2 : (6 + 3 * c) * k ≤ 4 * Cd * (6 + 3 * K) * n := by
    have h1 : 6 + 3 * c ≤ (6 + 3 * K) * L := by nlinarith
    calc (6 + 3 * c) * k ≤ ((6 + 3 * K) * L) * (2 * Cd * (u * L ^ 2)) := Nat.mul_le_mul h1 hk'
      _ = 2 * Cd * (6 + 3 * K) * (u * L ^ 3) := by ring
      _ ≤ 2 * Cd * (6 + 3 * K) * (2 * n) := Nat.mul_le_mul_left _ huL3
      _ = 4 * Cd * (6 + 3 * K) * n := by ring
  have t3 : 3 * Nat.clog 2 (len + 2) * len ≤ 12 * (Cc + 1) * (Cd + 1) * n := by
    have h1 : 3 * Nat.clog 2 (len + 2) ≤ 3 * (Cc + 1) * L := by nlinarith
    calc 3 * Nat.clog 2 (len + 2) * len ≤ (3 * (Cc + 1) * L) * (2 * (Cd + 1) * (u * L ^ 2)) :=
          Nat.mul_le_mul h1 hlen
      _ = 6 * (Cc + 1) * (Cd + 1) * (u * L ^ 3) := by ring
      _ ≤ 6 * (Cc + 1) * (Cd + 1) * (2 * n) := Nat.mul_le_mul_left _ huL3
      _ = 12 * (Cc + 1) * (Cd + 1) * n := by ring
  have t4 : (15 + 25 * c) * len ≤ 4 * (15 + 25 * K) * (Cd + 1) * n := by
    have h1 : 15 + 25 * c ≤ (15 + 25 * K) * L := by nlinarith
    calc (15 + 25 * c) * len ≤ ((15 + 25 * K) * L) * (2 * (Cd + 1) * (u * L ^ 2)) := Nat.mul_le_mul h1 hlen
      _ = 2 * (15 + 25 * K) * (Cd + 1) * (u * L ^ 3) := by ring
      _ ≤ 2 * (15 + 25 * K) * (Cd + 1) * (2 * n) := Nat.mul_le_mul_left _ huL3
      _ = 4 * (15 + 25 * K) * (Cd + 1) * n := by ring
  have t5 : k * (3 * c + 10 * (Nat.clog 2 ((5 * c + 1) * len + 2) + 1) + 7) ≤
      4 * Cd * (53 * K + 37 + 10 * Cc) * n := by
    have h1 : 3 * c + 10 * (Nat.clog 2 ((5 * c + 1) * len + 2) + 1) + 7 ≤ (53 * K + 37 + 10 * Cc) * L := by
      nlinarith
    calc k * (3 * c + 10 * (Nat.clog 2 ((5 * c + 1) * len + 2) + 1) + 7) ≤
          (2 * Cd * (u * L ^ 2)) * ((53 * K + 37 + 10 * Cc) * L) := Nat.mul_le_mul hk' h1
      _ = 2 * Cd * (53 * K + 37 + 10 * Cc) * (u * L ^ 3) := by ring
      _ ≤ 2 * Cd * (53 * K + 37 + 10 * Cc) * (2 * n) := Nat.mul_le_mul_left _ huL3
      _ = 4 * Cd * (53 * K + 37 + 10 * Cc) * n := by ring
  have t6 : nb * (5 * Nat.clog 2 (5 * c + 3) + 13) ≤ 20 * n * (Nat.clog 2 (logF + 2) + 1) + 92 * n := by
    have h1 : 5 * Nat.clog 2 (5 * c + 3) + 13 ≤ 5 * (Nat.clog 2 (logF + 2) + 1) + 23 := by omega
    calc nb * (5 * Nat.clog 2 (5 * c + 3) + 13) ≤ (4 * n) * (5 * (Nat.clog 2 (logF + 2) + 1) + 23) :=
          Nat.mul_le_mul hnb h1
      _ = 20 * n * (Nat.clog 2 (logF + 2) + 1) + 92 * n := by ring
  have hconst : 1200 + 4800 + 2 * (4 * Cd) + 276 + 3 + 4 * Cd * (12 * K + 9) + 4 * Cd * (6 + 3 * K) +
      12 * (Cc + 1) * (Cd + 1) + 4 * (15 + 25 * K) * (Cd + 1) + 4 * Cd * (53 * K + 37 + 10 * Cc) + 92 ≤
      7000 + 400 * (Cd + 1) * (1 + K + Cc) := by nlinarith
  have hn1 : 3 ≤ 3 * n := by omega
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Lemma 8.4 (grid part) cost**: under the dictionary-size and stretch bounds of the route
certificate, the traced grid construction runs in `O(m + N τ(N))` operations. -/
theorem buildOuterGridInputs_cost_le {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (hN : (L G.n) ^ 64 < G.n)
    (D : OwnerDecomp G T ((L G.n) ^ 64))
    (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (C_dict C_P d_P : ℕ) (hCP : 1 ≤ C_P) (hdP : 1 ≤ d_P)
    (hdict : cert.dict.length ≤ C_dict * D.A.card * (L G.n) ^ 2)
    (hP_le : cert.P ≤ (C_P : ℝ) * ((L G.n : ℝ) ^ d_P))
    (th : AugState D cert hmst → WithTop ℝ) (hth : th = augTheta D cert hmst) :
    ((buildOuterGridInputs D cert hmst th hth).cost : ℝ) ≤
      outerGridConstant C_dict (220 + d_P + Nat.clog 2 (C_P + 2)) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  set K := 220 + d_P + Nat.clog 2 (C_P + 2) with hK
  set logF := Nat.clog 2 (outerFNat D cert + 2) + 1 with hlogF_def
  have hraw := buildOuterGridInputs_cost D cert hmst th hth
  have hbnds := outer_logF_bounds D cert C_P d_P hCP hdP hP_le
  have hL := L_ge_one G.n
  have hn := G.n_pos
  have hn2 : G.n + 2 ≤ 2 ^ L G.n := Nat.le_pow_clog (by norm_num) _
  have hlogF_nat : logF ≤ K * L G.n := by
    have h := hbnds.1
    have : ((Nat.clog 2 (outerFNat D cert + 2) + 1 : ℕ) : ℝ) ≤ ((K * L G.n : ℕ) : ℝ) := by
      rw [hK]; push_cast at h ⊢; linarith
    exact_mod_cast this
  have hc : outerFExp D cert + 1 ≤ logF := by
    have := outerFExp_lt_logF D cert; omega
  have hnb := outer_numBlocks_le D cert hmst
  have hNst := card_augState_le D cert hmst
  have hlog : Nat.log 2 (outerRadialParams D cert hmst).numBlocks + 1 ≤ L G.n + 3 := by
    rcases Nat.eq_zero_or_pos (outerRadialParams D cert hmst).numBlocks with h0 | hpos
    · rw [h0]; simp
    · have hlt : (outerRadialParams D cert hmst).numBlocks < 2 ^ (L G.n + 2) := by
        rw [pow_add]; omega
      have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
  have hA := D.A_card_le
  have hcut := outer_cutEdges_card_le D
  have hk : cert.dict.length ≤ C_dict * (2 * (1 + G.n / (L G.n) ^ 64)) * (L G.n) ^ 2 :=
    hdict.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA))
  have hw := outerGridWork_nat (m := G.m) (Nst := Fintype.card (AugState D cert hmst))
    (c := outerFExp D cert) (K := K) (Cd := C_dict) hL (1 + G.n / (L G.n) ^ 64)
    (pivot_polylog_le_linear G.n hN) hk (hcut.trans hA) hc hlogF_nat hnb hNst hlog hn2 hn
  have hnat := hraw.trans (Nat.mul_le_mul_left 100 hw)
  have hreal : ((buildOuterGridInputs D cert hmst th hth).cost : ℝ) ≤
      100 * (1100 * (G.m : ℝ) + ((7000 + 400 * (C_dict + 1) * (1 + K + Nat.clog 2 (4 * (C_dict + 2))) : ℕ) : ℝ) * G.n +
        20 * (G.n : ℝ) * ((Nat.clog 2 (logF + 2) + 1 : ℕ) : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at this ⊢
    linarith
  have hll := hbnds.2
  have htau := tau_ge_two G.n
  have hnR : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hmR : (0 : ℝ) ≤ G.m := Nat.cast_nonneg _
  have hKpos : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hlogK : 0 ≤ Real.logb 2 (K : ℝ) := Real.logb_nonneg (by norm_num) hKpos
  have hll' : ((Nat.clog 2 (logF + 2) + 1 : ℕ) : ℝ) ≤ (20 + Real.logb 2 (K : ℝ)) * tau G.n := by
    have : ((Nat.clog 2 (logF + 2) + 1 : ℕ) : ℝ) = ((Nat.clog 2 (Nat.clog 2 (outerFNat D cert + 2) + 1 + 2) + 1 : ℕ) : ℝ) := rfl
    rw [this]
    simpa [hK] using hll
  set A : ℝ := ((7000 + 400 * (C_dict + 1) * (1 + K + Nat.clog 2 (4 * (C_dict + 2))) : ℕ) : ℝ) with hA_def
  have hA_ge : (7000 : ℝ) ≤ A := by rw [hA_def]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) C_dict]
  have hconst : outerGridConstant C_dict K = 100 * (A + 20 * (20 + Real.logb 2 (K : ℝ))) := by
    unfold outerGridConstant; rw [hA_def]; push_cast; ring
  rw [hconst]
  have hnt : (G.n : ℝ) ≤ (G.n : ℝ) * tau G.n := by nlinarith
  have h1 : 20 * (G.n : ℝ) * ((Nat.clog 2 (logF + 2) + 1 : ℕ) : ℝ) ≤
      20 * (20 + Real.logb 2 (K : ℝ)) * ((G.n : ℝ) * tau G.n) := by
    have := mul_le_mul_of_nonneg_left hll' (show (0 : ℝ) ≤ 20 * G.n by positivity)
    linarith
  have hnt_nn : 0 ≤ (G.n : ℝ) * tau G.n := by nlinarith
  have h2 : A * (G.n : ℝ) ≤ A * ((G.n : ℝ) * tau G.n) := mul_le_mul_of_nonneg_left hnt (by linarith)
  have h3 : 1100 * (G.m : ℝ) ≤ A * (G.m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hmR
  have h4 : 0 ≤ 20 * (20 + Real.logb 2 (K : ℝ)) * (G.m : ℝ) := by positivity
  nlinarith

end SSSP.Outer
