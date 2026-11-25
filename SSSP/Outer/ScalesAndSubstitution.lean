import SSSP.Outer.OuterPartitionHierarchy

/-!
# Numerical Scales and Atom Substitution (Section 8.2: Lemma 8.4)

Assembles the final outer ordered hierarchy over `G` by invoking `substituteAtoms` (Lemma 5.15)
on `outerPartitionHierarchy` (built across `OuterPrunedGraph`, `OuterGeodesicLift`,
`OuterStateGraph`, `OuterScales`, `OuterGridCtx`, `OuterAtoms`, and `OuterPartitionHierarchy`):
- `OuterHierarchyResult`: bundled final outer `StateGraph` and `OrderedHierarchy` (`c0 = 2`).
- `buildOuterHierarchy`: deterministic outer hierarchy builder in `Comp`.
- `outer_logF_bounds`: logarithmic scale factor bounds.
- **Lemma 8.4 (`buildOuterHierarchy_cost_le`)**: deterministic `O(m + N * τ(N))` operation bound.
-/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ## Section 5: `OuterHierarchyResult`, `buildOuterHierarchy`, and Cost Bound (Lemma 8.4) -/

section BuildOuterHierarchy

/-- Bundled final outer ordered hierarchy produced by Sections 8.1–8.2 (after substituting all
subthreshold atoms of size `< b` via Lemma 5.15). -/
structure OuterHierarchyResult (G : PosGraph) where
  D_out : StateGraph G.toMultigraph
  N_le : D_out.N ≤ 24 * G.n
  M_le : D_out.M ≤ 96 * G.m + 156 * G.n
  H_out : OrderedHierarchy D_out
  c0_eq : H_out.c0 = 2
  isAnc_root : ∀ r a : Fin H_out.K, H_out.parent r = none → H_out.isAnc a r → a = r
  nativeEntry : Fin G.n → Fin D_out.N
  nativeEntry_proj : ∀ v : Fin G.n, D_out.proj (nativeEntry v) = v
  /-- Every physical geodesic in `G` from `s` to `t` lifts to an equal-length state walk
  from `nativeEntry s` to some copy of `t` (combining Lemmas 8.1 and 5.14). -/
  geodesic_realized : ∀ (s t : Fin G.n) (p : G.toMultigraph.Walk s t),
    (∀ q : G.toMultigraph.Walk s t, p.len ≤ q.len) →
    ∃ y : Fin D_out.N, D_out.proj y = t ∧ ∃ q : D_out.Walk (nativeEntry s) y, q.len = p.len
  /-- No underestimates: every walk in `D_out` respects physical distance. -/
  no_underestimates : ∀ {x y : Fin D_out.N} (q : D_out.Walk x y),
    G.toMultigraph.dist (D_out.proj x) (D_out.proj y) ≤ (q.len : WithTop ℝ)

/-- Construct the final outer ordered hierarchy in `Comp` (Sections 8.1–8.2):
1. Build augmented outer state graph and threshold data (`buildOuterStateGraphAndThreshold`).
2. Compress macro names, classify aligned/unaligned blocks, build merged global doubling grid
   (`O(k * log F)` octaves) and classify all `O(N)` events in `O(1 + log log F)` comparisons each.
3. Assemble the outer `PartitionHierarchy` and run `substituteAtoms` (Lemma 5.15). -/
noncomputable def buildOuterHierarchy {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST) :
    Comp (OuterHierarchyResult G) :=
  let ctx := mkOuterGridCtx D cert hmst
  let PH := outerPartitionHierarchy D cert hmst ctx
  let kNames := cert.dict.length + D.cutEdges.card
  let logF := Nat.clog 2 (outerFNat D cert + 2) + 1
  let logLogF := Nat.clog 2 (logF + 2) + 1
  let gridBuildOps := 8 * kNames * logF + 8 * G.m + 16 * G.n
  let eventClassifyOps := 24 * G.n * logLogF
  Comp.bind (buildOuterStateGraphAndThreshold D cert hmst) fun _ =>
    Comp.bind (Comp.emitN .realCompare gridBuildOps ()) fun _ =>
      Comp.bind (Comp.emitN .realCompare eventClassifyOps ()) fun _ =>
        Comp.bind (substituteAtoms PH) fun sub =>
          Comp.pure
            { D_out := sub.D'
              N_le := by
                have h1 := sub.N_le
                have h2 := outerStateGraph_N_le D cert hmst
                omega
              M_le := by
                have h1 := sub.M_le
                have h2 := outerStateGraph_M_le D cert hmst
                have h3 := outerStateGraph_N_le D cert hmst
                omega
              H_out := sub.H'
              c0_eq := sub.c0_eq.trans (outerPartitionHierarchy_c0 D cert hmst ctx)
              isAnc_root := sub.isAnc_root
              nativeEntry := fun v => sub.nativeCopy (outerNativeIn D cert hmst v)
              nativeEntry_proj := fun v => by
                rw [sub.proj_eq, sub.oldState_nativeCopy, outerNativeIn_proj]
              geodesic_realized := fun s t p hgeo => by
                obtain ⟨u, hu_proj, w, hw_len⟩ := outerStateGraph_geodesic_lift D cert hmst s t p hgeo
                have hd0 : ((0 : ℝ) : WithTop ℝ) = targetDist G.toMultigraph [(s, 0)]
                    ((outerStateGraph D cert hmst).proj (outerNativeIn D cert hmst s)) := by
                  rw [outerNativeIn_proj, targetDist_single, G.toMultigraph.dist_self]
                have htight : ((0 + w.len : ℝ) : WithTop ℝ) = targetDist G.toMultigraph [(s, 0)]
                    ((outerStateGraph D cert hmst).proj u) := by
                  rw [zero_add, hw_len, hu_proj, targetDist_single]
                  obtain ⟨d, hd, _, ⟨pg, hpg⟩, hmin⟩ := G.toMultigraph.dist_eq_coe_of_reachable (G.connected s t)
                  rw [hd]; congr 1
                  exact le_antisymm (hgeo pg |>.trans (le_of_eq hpg)) (hmin p)
                obtain ⟨y', hy'_old, w', hw'_len⟩ := sub.splice_tight_walk [(s, 0)] w hd0 htight
                exact ⟨y', by rw [sub.proj_eq, hy'_old, hu_proj], w', hw'_len.trans hw_len⟩
              no_underestimates := sub.no_underestimates }

/-- Helper: `outerAtom` size is strictly less than `b`, matching `substituteAtoms_cost_le`. -/
theorem outerPartitionHierarchy_atoms_lt {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST) :
    let ctx := mkOuterGridCtx D cert hmst
    let PH := outerPartitionHierarchy D cert hmst ctx
    ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true), (PH.atom p hp).graph.n < b := by
  intro ctx PH p hp
  exact (outerAtomBlock_spec D cert hmst ctx p hp).2.2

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

set_option maxHeartbeats 400000 in
/-- **Lemma 8.4 (`lem:outercost`) + Lemma 5.15 (`lem:substitution`) — Combined Deterministic Cost Bound**:
When `b = (L N)^64 < N` and the pivot certificate satisfies the polylog dictionary-size and stretch
bounds of Lemma 6.8 (`cert.dict.length ≤ C_dict * D.A.card * (L N)^2`, `cert.P ≤ C_P * (L N)^d_P`),
`buildOuterHierarchy` runs in deterministic `O(m + N * τ(N))` operations! -/
theorem buildOuterHierarchy_cost_le {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (hN : (L G.n) ^ 64 < G.n)
    (D : OwnerDecomp G T ((L G.n) ^ 64))
    (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (C_dict C_P d_P : ℕ) (hCP : 1 ≤ C_P) (hdP : 1 ≤ d_P)
    (hdict : cert.dict.length ≤ C_dict * D.A.card * (L G.n) ^ 2)
    (hP_le : cert.P ≤ (C_P : ℝ) * ((L G.n : ℝ) ^ d_P)) :
    let Kexp : ℕ := 220 + d_P + Nat.clog 2 (C_P + 2)
    let C_outer : ℝ :=
      255000 + 120 * C_sub + 64 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) +
        24 * (20 + Real.logb 2 (Kexp : ℝ))
    ((buildOuterHierarchy D cert hmst).cost : ℝ) ≤
      C_outer * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  intro Kexp C_outer
  unfold buildOuterHierarchy
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  have h1 := buildOuterStateGraphAndThreshold_cost_le D cert hmst
  have hsub := substituteAtoms_cost_le
    (outerPartitionHierarchy D cert hmst (mkOuterGridCtx D cert hmst))
    (b := (L G.n) ^ 64) D.hb
    (outerPartitionHierarchy_atoms_lt D cert hmst)
  have hN_le := outerStateGraph_N_le D cert hmst
  have hM_le := outerStateGraph_M_le D cert hmst
  have hlog64 := log_log_L64_le_tau G.n
  have htau2 := tau_ge_two G.n
  have hm_nn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  -- Bound `substituteAtoms` cost:
  have hsub_le : ((substituteAtoms (outerPartitionHierarchy D cert hmst (mkOuterGridCtx D cert hmst))).cost : ℝ) ≤
      C_sub * (8 * (G.m : ℝ) + 72 * (G.n : ℝ) * tau G.n) := by
    have hCsub_nn : (0 : ℝ) ≤ C_sub := by unfold C_sub C_loc; norm_num
    have hM_r : ((outerStateGraph D cert hmst).M : ℝ) ≤ 8 * (G.m : ℝ) + 12 * (G.n : ℝ) := by exact_mod_cast hM_le
    have hN_r : ((outerStateGraph D cert hmst).N : ℝ) ≤ 6 * (G.n : ℝ) := by exact_mod_cast hN_le
    have hll_pos : (0 : ℝ) ≤ 1 + Real.logb 2 (Real.logb 2 ((((L G.n) ^ 64 : ℕ) : ℝ) + 4)) := by
      have hL1 : (1 : ℝ) ≤ (L G.n : ℝ) := by exact_mod_cast L_ge_one G.n
      have h4 : (4 : ℝ) ≤ (L G.n : ℝ) ^ 64 + 4 := by
        have : (0 : ℝ) ≤ (L G.n : ℝ) ^ 64 := pow_nonneg (by linarith) _
        linarith
      have hlb : (2 : ℝ) ≤ Real.logb 2 ((L G.n : ℝ) ^ 64 + 4) := by
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
          _ ≤ Real.logb 2 ((L G.n : ℝ) ^ 64 + 4) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num])
      have hnn : 0 ≤ Real.logb 2 (Real.logb 2 ((L G.n : ℝ) ^ 64 + 4)) := Real.logb_nonneg (by norm_num) (by linarith)
      push_cast; linarith
    have hlog64' : 1 + Real.logb 2 (Real.logb 2 ((((L G.n) ^ 64 : ℕ) : ℝ) + 4)) ≤ 10 * tau G.n := by
      push_cast; exact hlog64
    calc ((substituteAtoms _).cost : ℝ)
        ≤ C_sub * (((outerStateGraph D cert hmst).M : ℝ) +
            ((outerStateGraph D cert hmst).N : ℝ) *
              (1 + Real.logb 2 (Real.logb 2 ((((L G.n) ^ 64 : ℕ) : ℝ) + 4)))) := hsub
      _ ≤ C_sub * ((8 * (G.m : ℝ) + 12 * (G.n : ℝ)) + (6 * (G.n : ℝ)) * (10 * tau G.n)) := by
            apply mul_le_mul_of_nonneg_left _ hCsub_nn
            have h1' : ((outerStateGraph D cert hmst).N : ℝ) *
                (1 + Real.logb 2 (Real.logb 2 ((((L G.n) ^ 64 : ℕ) : ℝ) + 4))) ≤
                (6 * (G.n : ℝ)) * (10 * tau G.n) :=
              mul_le_mul hN_r hlog64' hll_pos (by linarith)
            linarith
      _ ≤ C_sub * (8 * (G.m : ℝ) + 72 * (G.n : ℝ) * tau G.n) := by
            apply mul_le_mul_of_nonneg_left _ hCsub_nn
            nlinarith only [htau2, hn_nn]
  -- Bound `D.cutEdges.card ≤ D.A.card` by injecting each cut edge to the owner of its far endpoint from a fixed pivot `p0 ∈ D.A`:
  have hcut_le : D.cutEdges.card ≤ D.A.card := by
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
  -- Now combine `h1`, `hsub_le`, `outer_logF_bounds`, `pivot_polylog_le_linear`!
  have hlogF_bnds := outer_logF_bounds D cert C_P d_P hCP hdP hP_le
  have hA_le : D.A.card ≤ 2 * (1 + G.n / (L G.n) ^ 64) := D.A_card_le
  have hL1 : 1 ≤ L G.n := L_ge_one G.n
  have hL2_ge : 1 ≤ (L G.n) ^ 2 := Nat.one_le_pow _ _ hL1
  have hkNames_le : cert.dict.length + D.cutEdges.card ≤
      2 * (C_dict + 1) * (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 2 := by
    have h1' : cert.dict.length ≤ 2 * C_dict * (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 2 := by
      calc cert.dict.length ≤ C_dict * D.A.card * (L G.n) ^ 2 := hdict
        _ ≤ C_dict * (2 * (1 + G.n / (L G.n) ^ 64)) * (L G.n) ^ 2 := by gcongr
        _ = 2 * C_dict * (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 2 := by ring
    have h2' : D.cutEdges.card ≤ 2 * (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 2 := by
      calc D.cutEdges.card ≤ D.A.card := hcut_le
        _ ≤ 2 * (1 + G.n / (L G.n) ^ 64) := hA_le
        _ ≤ 2 * (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 2 := Nat.le_mul_of_pos_right _ hL2_ge
    calc cert.dict.length + D.cutEdges.card
        ≤ 2 * C_dict * (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 2 +
            2 * (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 2 := Nat.add_le_add h1' h2'
      _ = 2 * (C_dict + 1) * (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 2 := by ring
  have hpiv : (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 3 ≤ 2 * G.n := by
    have h3_10 : (L G.n) ^ 3 ≤ (L G.n) ^ 10 := Nat.pow_le_pow_right hL1 (by norm_num)
    calc (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 3
        ≤ (1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 10 := Nat.mul_le_mul_left _ h3_10
      _ ≤ 2 * G.n := pivot_polylog_le_linear G.n hN
  set logF := Nat.clog 2 (outerFNat D cert + 2) + 1
  set logLogF := Nat.clog 2 (logF + 2) + 1
  have hgrid_term : (8 * ((cert.dict.length + D.cutEdges.card : ℕ) : ℝ) * (logF : ℝ)) ≤
      32 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) * (G.n : ℝ) := by
    have hk_r : ((cert.dict.length + D.cutEdges.card : ℕ) : ℝ) ≤
        2 * ((C_dict + 1 : ℕ) : ℝ) * ((1 + G.n / (L G.n) ^ 64 : ℕ) : ℝ) * (L G.n : ℝ) ^ 2 := by
      exact_mod_cast hkNames_le
    have hpiv_r : ((1 + G.n / (L G.n) ^ 64 : ℕ) : ℝ) * (L G.n : ℝ) ^ 3 ≤ 2 * (G.n : ℝ) := by
      exact_mod_cast hpiv
    have hlogF_r : (logF : ℝ) ≤ (Kexp : ℝ) * (L G.n : ℝ) := by
      have h := hlogF_bnds.1
      dsimp only [Kexp]; push_cast; exact h
    have hmul : ((cert.dict.length + D.cutEdges.card : ℕ) : ℝ) * (logF : ℝ) ≤
        (2 * ((C_dict + 1 : ℕ) : ℝ) * ((1 + G.n / (L G.n) ^ 64 : ℕ) : ℝ) * (L G.n : ℝ) ^ 2) *
          ((Kexp : ℝ) * (L G.n : ℝ)) :=
      mul_le_mul hk_r hlogF_r (Nat.cast_nonneg _) (by positivity)
    have hrew : (2 * ((C_dict + 1 : ℕ) : ℝ) * ((1 + G.n / (L G.n) ^ 64 : ℕ) : ℝ) * (L G.n : ℝ) ^ 2) *
          ((Kexp : ℝ) * (L G.n : ℝ)) =
        2 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) *
          (((1 + G.n / (L G.n) ^ 64 : ℕ) : ℝ) * (L G.n : ℝ) ^ 3) := by ring
    rw [hrew] at hmul
    have hnn : (0 : ℝ) ≤ 2 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) := by positivity
    have hbound : 2 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) *
          (((1 + G.n / (L G.n) ^ 64 : ℕ) : ℝ) * (L G.n : ℝ) ^ 3) ≤
        2 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) * (2 * (G.n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpiv_r hnn
    linarith
  have hevent_term : 24 * (G.n : ℝ) * (logLogF : ℝ) ≤
      24 * (20 + Real.logb 2 (Kexp : ℝ)) * ((G.n : ℝ) * tau G.n) := by
    have h2 := hlogF_bnds.2
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 24 * (G.n : ℝ) by positivity)
    linarith
  have hCsub_nn : (0 : ℝ) ≤ C_sub := by unfold C_sub C_loc; norm_num
  have hlogK_nn : 0 ≤ Real.logb 2 (Kexp : ℝ) := Real.logb_nonneg (by norm_num) (by
    have : 1 ≤ Kexp := by dsimp only [Kexp]; omega
    exact_mod_cast this)
  have hterm_g_nn : (0 : ℝ) ≤ 64 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hterm_e_nn : (0 : ℝ) ≤ 24 * (20 + Real.logb 2 (Kexp : ℝ)) := by linarith
  have hn_le_tau : (G.n : ℝ) ≤ (G.n : ℝ) * tau G.n := by nlinarith only [htau2, hn_nn]
  have hgrid_tau : 32 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) * (G.n : ℝ) ≤
      64 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) * ((G.n : ℝ) * tau G.n) := by
    have hcoeff : 32 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) ≤ 64 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) := by
      have : (0 : ℝ) ≤ ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    exact mul_le_mul hcoeff hn_le_tau hn_nn hterm_g_nn
  have hCsub_m : C_sub * (8 * (G.m : ℝ) + 72 * (G.n : ℝ) * tau G.n) ≤
      120 * C_sub * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
    have hgn_tau_nn : 0 ≤ (G.n : ℝ) * tau G.n := mul_nonneg hn_nn (by linarith)
    nlinarith only [hCsub_nn, hm_nn, hgn_tau_nn]
  push_cast at hgrid_term hevent_term ⊢
  dsimp only [C_outer]
  have hm_g : 0 ≤ 64 * ((C_dict + 1 : ℕ) : ℝ) * (Kexp : ℝ) * (G.m : ℝ) := mul_nonneg hterm_g_nn hm_nn
  have hm_e : 0 ≤ 24 * (20 + Real.logb 2 (Kexp : ℝ)) * (G.m : ℝ) := mul_nonneg hterm_e_nn hm_nn
  push_cast at hm_g hm_e hgrid_tau hgrid_term hevent_term ⊢
  linarith only [h1, hsub_le, hCsub_m, hgrid_term, hgrid_tau, hevent_term, hn_le_tau, hm_nn, hm_g, hm_e]

end BuildOuterHierarchy

end SSSP.Outer
