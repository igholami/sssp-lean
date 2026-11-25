import SSSP.Outer.ShortestPaths
import SSSP.Local.ThresholdComponents
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Cost bounds for the outer algorithm

Stage bounds, whole-input expected-work bound, and finiteness of expected work
for the assembled computation in the project cost model.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SSSP.Outer

open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation

/-! ## Section 1: Stage-by-Stage Cost Helpers -/

section StageCostHelpers

theorem tau_24_mul_le (N : ℕ) : tau (24 * N) ≤ 8 * tau N := by
  have hle : 24 * N ≤ 4 * (4 * (4 * N)) := by omega
  calc tau (24 * N) ≤ tau (4 * (4 * (4 * N))) := tau_mono hle
    _ ≤ 2 * tau (4 * (4 * N)) := tau_four_mul_le (4 * (4 * N))
    _ ≤ 2 * (2 * tau (4 * N)) := by linarith [tau_four_mul_le (4 * N)]
    _ ≤ 2 * (2 * (2 * tau N)) := by linarith [tau_four_mul_le N]
    _ = 8 * tau N := by ring

theorem projectedPivotGraph_M_le {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) : (projectedPivotGraph D).M ≤ G.m := by
  change (interownerEdgeList D).length ≤ G.m
  calc (interownerEdgeList D).length ≤ (List.finRange G.m).length := List.length_filter_le _ _
    _ = G.m := List.length_finRange

theorem uParam_pivot_le_L {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) : uParam D.A.card ≤ L G.n := by
  unfold uParam L
  have hcard : D.A.card ≤ G.n := by
    calc D.A.card ≤ (Finset.univ : Finset (Fin G.n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G.n := by simp
  exact Nat.clog_mono_right 2 (by omega)

theorem ownerDecomp_cost_linear {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (hN : (L G.n) ^ 64 < G.n) :
    (buildOwnerDecomp G T ((L G.n) ^ 64) (one_le_pow₀ (L_ge_one G.n))).cost ≤
      4 * G.m + 832 * G.n := by
  have hcost := buildOwnerDecomp_cost_le G T ((L G.n) ^ 64) (one_le_pow₀ (L_ge_one G.n))
  set D := (buildOwnerDecomp G T ((L G.n) ^ 64) (one_le_pow₀ (L_ge_one G.n))).val
  have hcard_le_N : D.A.card ≤ G.n := by
    calc D.A.card ≤ (Finset.univ : Finset (Fin G.n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G.n := by simp
  have hL1 : 1 ≤ L G.n := L_ge_one G.n
  have hclog : Nat.clog 2 (D.A.card + 1) ≤ L G.n :=
    Nat.clog_mono_right 2 (by omega)
  have h1clog : 1 + Nat.clog 2 (D.A.card + 1) ≤ 2 * (L G.n) ^ 10 := by
    have hpow : L G.n ≤ (L G.n) ^ 10 := by
      calc L G.n = (L G.n) ^ 1 := (pow_one _).symm
        _ ≤ (L G.n) ^ 10 := Nat.pow_le_pow_right hL1 (by norm_num)
    omega
  have hpiv := pivot_polylog_le_linear G.n hN
  have hterm : D.A.card * (1 + Nat.clog 2 (D.A.card + 1)) ≤ 8 * G.n := by
    calc D.A.card * (1 + Nat.clog 2 (D.A.card + 1))
        ≤ (2 * (1 + G.n / (L G.n) ^ 64)) * (2 * (L G.n) ^ 10) :=
          Nat.mul_le_mul D.A_card_le h1clog
      _ = 4 * ((1 + G.n / (L G.n) ^ 64) * (L G.n) ^ 10) := by ring
      _ ≤ 4 * (2 * G.n) := Nat.mul_le_mul_left 4 hpiv
      _ = 8 * G.n := by ring
  have hmul : 4 * D.A.card * (1 + Nat.clog 2 (D.A.card + 1)) =
      4 * (D.A.card * (1 + Nat.clog 2 (D.A.card + 1))) := by ring
  omega

theorem cert_polylog_bounds {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (D : OwnerDecomp G T ((L G.n) ^ 64))
    (cert : RouteCertificate (projectedPivotGraph D))
    (hdict0 : cert.dict.length ≤ 3500 * D.A.card * (uParam D.A.card) ^ 2)
    (hP0 : cert.P ≤ 16 * 256 * (4 * (uParam D.A.card : ℝ) + 3) * (uParam D.A.card : ℝ) ^ 2) :
    cert.dict.length ≤ 3500 * D.A.card * (L G.n) ^ 2 ∧
    cert.P ≤ (28672 : ℕ) * ((L G.n : ℝ) ^ 3) := by
  have hu : uParam D.A.card ≤ L G.n := uParam_pivot_le_L D
  have hL1 : (1 : ℝ) ≤ (L G.n : ℝ) := by exact_mod_cast L_ge_one G.n
  have huR : (uParam D.A.card : ℝ) ≤ (L G.n : ℝ) := by exact_mod_cast hu
  have huR_nn : (0 : ℝ) ≤ (uParam D.A.card : ℝ) := Nat.cast_nonneg _
  constructor
  · exact hdict0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2))
  · have hsq : (uParam D.A.card : ℝ) ^ 2 ≤ (L G.n : ℝ) ^ 2 := pow_le_pow_left₀ huR_nn huR 2
    have h43 : 4 * (uParam D.A.card : ℝ) + 3 ≤ 7 * (L G.n : ℝ) := by linarith
    have hmul : (4 * (uParam D.A.card : ℝ) + 3) * (uParam D.A.card : ℝ) ^ 2 ≤
        (7 * (L G.n : ℝ)) * (L G.n : ℝ) ^ 2 :=
      mul_le_mul h43 hsq (by positivity) (by linarith)
    calc cert.P ≤ 16 * 256 * (4 * (uParam D.A.card : ℝ) + 3) * (uParam D.A.card : ℝ) ^ 2 := hP0
      _ = 16 * 256 * ((4 * (uParam D.A.card : ℝ) + 3) * (uParam D.A.card : ℝ) ^ 2) := by ring
      _ ≤ 16 * 256 * ((7 * (L G.n : ℝ)) * (L G.n : ℝ) ^ 2) := by linarith
      _ = (28672 : ℕ) * ((L G.n : ℝ) ^ 3) := by push_cast; ring

theorem singletonBranch_cost_le (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) :
    (singletonBranch G s zc).cost ≤ 12 * G.n + 20 * G.m + 4 :=
  restoreSSSPOutput_cost_le G s zc (fun _ => 0)

theorem boundedBranch_cost_le_aux (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (K : ℕ) (hN_bdd : zc.Gc.n ≤ K) :
    ((boundedBranch G s zc).cost : ℝ) ≤
      (10 * (K : ℝ) + 50) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  unfold boundedBranch
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.emitN_val]
  have hd := dijkstraDense_cost zc.Gc.toMultigraph zc.sc
  have hr := restoreSSSPOutput_cost_le G s zc
    (fun c => ((dijkstraDense zc.Gc.toMultigraph zc.sc).val.distOut c).untopD 0)
  have hsq : zc.Gc.n ^ 2 ≤ K * G.n := by
    calc zc.Gc.n ^ 2 = zc.Gc.n * zc.Gc.n := sq _
      _ ≤ K * G.n := Nat.mul_le_mul hN_bdd zc.n_le
  have hGn_pos : 1 ≤ G.n := by have := s.isLt; omega
  have hmn := zc.m_le
  have hnn := zc.n_le
  have hnat : (dijkstraDense zc.Gc.toMultigraph zc.sc).cost +
      (zc.Gc.n + (restoreSSSPOutput G s zc
        (fun c => ((dijkstraDense zc.Gc.toMultigraph zc.sc).val.distOut c).untopD 0)).cost) ≤
      30 * G.m + (10 * K + 27) * G.n := by
    have h1 : 10 * (zc.Gc.n ^ 2 + zc.Gc.m + zc.Gc.n) ≤ 10 * (K * G.n + G.m + G.n) := by omega
    have h2 : 10 * (K * G.n + G.m + G.n) = 10 * G.m + (10 * K + 10) * G.n := by ring
    have h3 : (10 * K + 10) * G.n + G.n + 12 * G.n + 4 ≤ (10 * K + 27) * G.n := by
      have : (10 * K + 27) * G.n = (10 * K + 10) * G.n + 17 * G.n := by ring
      omega
    omega
  have hR : (((dijkstraDense zc.Gc.toMultigraph zc.sc).cost +
      (zc.Gc.n + (restoreSSSPOutput G s zc
        (fun c => ((dijkstraDense zc.Gc.toMultigraph zc.sc).val.distOut c).untopD 0)).cost) : ℕ) : ℝ) ≤
      30 * (G.m : ℝ) + (10 * (K : ℝ) + 27) * (G.n : ℝ) := by
    exact_mod_cast hnat
  have htau2 : (2 : ℝ) ≤ tau G.n := tau_ge_two G.n
  have hm_nn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  push_cast at hR ⊢
  have hnt : 2 * (G.n : ℝ) ≤ (G.n : ℝ) * tau G.n := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hnt (show (0 : ℝ) ≤ 10 * (K : ℝ) + 50 by positivity)
  have hkm : (0 : ℝ) ≤ (K : ℝ) * (G.m : ℝ) := mul_nonneg hK_nn hm_nn
  have hkn : (0 : ℝ) ≤ (K : ℝ) * (G.n : ℝ) := mul_nonneg hK_nn hn_nn
  nlinarith

theorem boundedBranch_cost_le (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (hN : zc.Gc.n ≤ (L zc.Gc.n) ^ 64) :
    ((boundedBranch G s zc).cost : ℝ) ≤
      (10 * ((2 ^ 1024 : ℕ) : ℝ) + 50) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) :=
  boundedBranch_cost_le_aux G s zc (2^1024) (bounded_L64_le zc.Gc.n hN)

/-- The final scan over outer copies is linear in the contracted graph size. -/
theorem outer_extractRealDist_cost_le {G : PosGraph}
    (outerRes : OuterHierarchyResult G)
    (emitted : Fin outerRes.D_out.N → WithTop ℝ) :
    (extractRealDist outerRes.D_out emitted).cost ≤ 122 * G.n := by
  have hc := extractRealDist_cost_le outerRes.D_out emitted
  have hn := outerRes.N_le
  omega

/-- The outer representation preserves the paper's evaluation-size bound. -/
theorem outer_evaluation_size_le {G : PosGraph}
    (outerRes : OuterHierarchyResult G) :
    (outerRes.D_out.M : ℝ) + (outerRes.D_out.N : ℝ) * tau outerRes.D_out.N ≤
      348 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  have hn : (outerRes.D_out.N : ℝ) ≤ 24 * (G.n : ℝ) := by
    exact_mod_cast outerRes.N_le
  have hm : (outerRes.D_out.M : ℝ) ≤ 96 * (G.m : ℝ) + 156 * (G.n : ℝ) := by
    exact_mod_cast outerRes.M_le
  have ht : tau outerRes.D_out.N ≤ 8 * tau G.n :=
    (tau_mono outerRes.N_le).trans (tau_24_mul_le G.n)
  have hprod : (outerRes.D_out.N : ℝ) * tau outerRes.D_out.N ≤
      (24 * (G.n : ℝ)) * (8 * tau G.n) :=
    mul_le_mul hn ht (by linarith [tau_ge_two outerRes.D_out.N]) (by positivity)
  have hg := tau_ge_two G.n
  have hmn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have hnn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Routing on the projected interowner multigraph has linear expected cost. -/
theorem outer_nameRoutes_expectedCost_le {G : PosGraph}
    {T : SpanningTree G.toMultigraph}
    (hN : (L G.n) ^ 64 < G.n)
    (D : OwnerDecomp G T ((L G.n) ^ 64)) :
    LVComp.expectedCost (nameRoutes (projectedPivotGraph D)) ≤
      400000000 * ((G.m : ENNReal) + (G.n : ENNReal)) := by
  have hc := nameRoutes_expectedCost_linear (projectedPivotGraph D) G.n hN D.A_card_le
  have hm : ((projectedPivotGraph D).M : ENNReal) ≤ (G.m : ENNReal) := by
    exact_mod_cast projectedPivotGraph_M_le D
  exact hc.trans (mul_le_mul_right (add_le_add_left hm (G.n : ENNReal)) 400000000)

/-- The hierarchy evaluator and final copy scan have an absolute linear-size bound. -/
theorem evaluateOuter_cost_le {G : PosGraph} (s : Fin G.n)
    (R : OuterHierarchyResult G) :
    ((evaluateOuter s R).cost : ℝ) ≤
      (34080000 * 349 + 122) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  have hl := pruneHierarchyLinks_links_length_le R.H_out
  have hlR : ((pruneHierarchyLinks R.H_out).links.length : ℝ) ≤
      2 * ((R.D_out.M : ℝ) + (R.D_out.N : ℝ)) := by
    have h : ((pruneHierarchyLinks R.H_out).links.length : ℝ) ≤ 2 * (R.D_out.N : ℝ) := by
      exact_mod_cast hl
    linarith [show (0 : ℝ) ≤ (R.D_out.M : ℝ) from Nat.cast_nonneg _]
  have hc0 : (mkOuterSeeded s R).c0 ≤ 2 := by
    change R.H_out.c0 ≤ 2
    exact le_of_eq R.c0_eq
  have he := evalHierarchy_cost_const (mkOuterSeeded s R)
    (pruneHierarchyLinks_isExactAnc R.H_out R.isAnc_root)
    [(R.nativeEntry s, 0)] hc0 hlR
  have hx := outer_extractRealDist_cost_le R
    (evaluateHierarchy (mkOuterSeeded s R)
      (pruneHierarchyLinks_isExactAnc R.H_out R.isAnc_root)
      [(R.nativeEntry s, 0)]).val.emitted
  have hxR : ((extractRealDist R.D_out
    (evaluateHierarchy (mkOuterSeeded s R)
      (pruneHierarchyLinks_isExactAnc R.H_out R.isAnc_root)
      [(R.nativeEntry s, 0)]).val.emitted).cost : ℝ) ≤ 122 * (G.n : ℝ) := by
    exact_mod_cast hx
  have hs := outer_evaluation_size_le R
  have hn : (1 : ℝ) ≤ G.n := by exact_mod_cast G.n_pos
  have ht := tau_ge_two G.n
  have hm : (0 : ℝ) ≤ G.m := Nat.cast_nonneg _
  have hbase : (G.n : ℝ) ≤ (G.m : ℝ) + (G.n : ℝ) * tau G.n := by nlinarith
  have hone : (1 : ℝ) ≤ (G.m : ℝ) + (G.n : ℝ) * tau G.n := by linarith
  simp only [List.length_cons, List.length_nil, Nat.cast_one, Nat.cast_add,
    Nat.cast_zero, zero_add] at he
  unfold evaluateOuter
  simp only [Comp.bind_cost', Nat.cast_add]
  nlinarith

/-- The absolute construction constant obtained by specializing Lemma 8.4. -/
noncomputable def outerConstructionConstant : ℝ :=
  let k : ℕ := 220 + 3 + Nat.clog 2 (28672 + 2)
  255000 + 120 * C_sub + 64 * ((3500 + 1 : ℕ) : ℝ) * (k : ℝ) +
    24 * (20 + Real.logb 2 (k : ℝ))

/-- Uniform cost of the deterministic continuation for every accepted route certificate. -/
theorem outerContinuation_cost_le {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (s : Fin G.n) (hN : (L G.n)^64 < G.n)
    (D : OwnerDecomp G T ((L G.n)^64))
    (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (hdict : cert.dict.length ≤ 3500 * D.A.card * (uParam D.A.card)^2)
    (hP : cert.P ≤ 16 * 256 * (4 * (uParam D.A.card : ℝ) + 3) *
      (uParam D.A.card : ℝ)^2) :
    ((Comp.bind (buildOuterHierarchy D cert hmst) (evaluateOuter s)).cost : ℝ) ≤
      (outerConstructionConstant + (34080000 * 349 + 122)) *
        ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  obtain ⟨hd, hp⟩ := cert_polylog_bounds D cert hdict hP
  have hb := buildOuterHierarchy_cost_le hN D cert hmst 3500 28672 3
    (by norm_num) (by norm_num) hd hp
  have he := evaluateOuter_cost_le s (buildOuterHierarchy D cert hmst).val
  change ((buildOuterHierarchy D cert hmst).cost : ℝ) ≤
    outerConstructionConstant * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) at hb
  simp only [Comp.bind_cost', Nat.cast_add]
  nlinarith

/-- Expected work for the positive branch, including all deterministic prefix stages. -/
theorem positiveShortestPaths_expectedCost_le (G : PosGraph) (s : Fin G.n)
    (hN : (L G.n)^64 < G.n) :
    LVComp.expectedCost (positiveShortestPaths G s) ≤
      ((buildMST G.toMultigraph G.connected G.n_pos).cost : ENNReal) +
      (((buildOwnerDecomp G (buildMST G.toMultigraph G.connected G.n_pos).val
        ((L G.n)^64) (one_le_pow₀ (L_ge_one G.n))).cost : ENNReal) +
      (400000000 * ((G.m : ENNReal) + (G.n : ENNReal)) +
      ENNReal.ofReal ((outerConstructionConstant + (34080000 * 349 + 122)) *
        ((G.m : ℝ) + (G.n : ℝ) * tau G.n)))) := by
  unfold positiveShortestPaths
  apply LVComp.seq_expectedCost_le _ _ (fun _ => True) _ _
    (LVComp.ofComp_alwaysCorrect _ _ trivial)
    (le_of_eq (LVComp.ofComp_expectedCost _))
  intro _ _
  apply LVComp.seq_expectedCost_le _ _ (fun _ => True) _ _
    (LVComp.ofComp_alwaysCorrect _ _ trivial)
    (le_of_eq (LVComp.ofComp_expectedCost _))
  intro _ _
  apply LVComp.seq_expectedCost_le _ _ _ _ _ (nameRoutes_spec _).1
    (outer_nameRoutes_expectedCost_le hN _)
  intro cert hc
  rw [LVComp.ofComp_expectedCost]
  have h := outerContinuation_cost_le s hN _ cert
    (buildMST_isMST G.toMultigraph G.connected G.n_pos) hc.2.1 hc.2.2
  have hh := ENNReal.ofReal_le_ofReal h
  simpa only [ENNReal.ofReal_natCast] using hh

/-- A single absolute coefficient for the positive branch's expected work. -/
noncomputable def positiveWorkConstant : ENNReal :=
  2000 + 836 + 400000000 +
    ENNReal.ofReal (outerConstructionConstant + (34080000 * 349 + 122))

theorem positiveShortestPaths_expectedCost_linear (G : PosGraph) (s : Fin G.n)
    (hN : (L G.n)^64 < G.n) :
    LVComp.expectedCost (positiveShortestPaths G s) ≤
      positiveWorkConstant *
        ((G.m : ENNReal) + (G.n : ENNReal) * ENNReal.ofReal (tau G.n)) := by
  let B : ℝ := (G.m : ℝ) + (G.n : ℝ) * tau G.n
  have ht : 0 ≤ tau G.n := le_trans (by norm_num) (tau_ge_two G.n)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBconv : ENNReal.ofReal B =
      (G.m : ENNReal) + (G.n : ENNReal) * ENNReal.ofReal (tau G.n) := by
    dsimp [B]
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ht),
      ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  have hmst := ENNReal.ofReal_le_ofReal
    (buildMST_cost G.toMultigraph G.connected G.n_pos)
  have hdec0 := ownerDecomp_cost_linear
    (T := (buildMST G.toMultigraph G.connected G.n_pos).val) hN
  have hdecR :
      ((buildOwnerDecomp G (buildMST G.toMultigraph G.connected G.n_pos).val
        ((L G.n)^64) (one_le_pow₀ (L_ge_one G.n))).cost : ℝ) ≤ 836 * B := by
    have hc : ((buildOwnerDecomp G (buildMST G.toMultigraph G.connected G.n_pos).val
        ((L G.n)^64) (one_le_pow₀ (L_ge_one G.n))).cost : ℝ) ≤
      4 * (G.m : ℝ) + 832 * (G.n : ℝ) := by exact_mod_cast hdec0
    have ht2 := tau_ge_two G.n
    dsimp [B]
    nlinarith [show (0 : ℝ) ≤ (G.m : ℝ) from Nat.cast_nonneg _, show (0 : ℝ) ≤ (G.n : ℝ) from Nat.cast_nonneg _]
  have hdec := ENNReal.ofReal_le_ofReal hdecR
  have hrouteR : (G.m : ℝ) + (G.n : ℝ) ≤ B := by
    have ht2 := tau_ge_two G.n
    dsimp [B]
    nlinarith [show (0 : ℝ) ≤ (G.n : ℝ) from Nat.cast_nonneg _]
  have hroute := ENNReal.ofReal_le_ofReal hrouteR
  have hc := positiveShortestPaths_expectedCost_le G s hN
  simp only [ENNReal.ofReal_natCast] at hmst hdec
  have hroute' : 400000000 * ((G.m : ENNReal) + (G.n : ENNReal)) ≤
      400000000 * ENNReal.ofReal B := by
    apply mul_le_mul_right
    simpa only [ENNReal.ofReal_add, Nat.cast_nonneg, ENNReal.ofReal_natCast] using hroute
  calc
    LVComp.expectedCost (positiveShortestPaths G s) ≤ _ := hc
    _ ≤ ENNReal.ofReal (2000 * B) +
        (ENNReal.ofReal (836 * B) + (400000000 * ENNReal.ofReal B +
          ENNReal.ofReal ((outerConstructionConstant + (34080000 * 349 + 122)) * B))) :=
      add_le_add hmst (add_le_add hdec (add_le_add hroute' (le_refl _)))
    _ = positiveWorkConstant *
        ((G.m : ENNReal) + (G.n : ENNReal) * ENNReal.ofReal (tau G.n)) := by
      rw [← hBconv]
      rw [mul_comm (outerConstructionConstant + (34080000 * 349 + 122)) B,
        ENNReal.ofReal_mul hB]
      simp [positiveWorkConstant, ENNReal.ofReal_mul, add_mul]
      ring


/-- Work scale used in the paper's comparison-addition bound. -/
noncomputable def ssspWork (G : Multigraph) : ENNReal :=
  (G.m : ENNReal) + (G.n : ENNReal) * ENNReal.ofReal (tau G.n)

private theorem work_ofReal (G : Multigraph) :
    ENNReal.ofReal ((G.m : ℝ) + (G.n : ℝ) * tau G.n) = ssspWork G := by
  have ht : 0 ≤ tau G.n := by linarith [tau_ge_two G.n]
  rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ht),
    ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp [ssspWork]

private theorem linear_cost_work (G : Multigraph) (s : Fin G.n) (c : ℕ)
    (hc : c ≤ 40 * G.n + 40 * G.m + 10) :
    (c : ENNReal) ≤ 100 * ssspWork G := by
  have hn : 1 ≤ G.n := by have := s.isLt; omega
  have ht := tau_ge_two G.n
  have hr : (c : ℝ) ≤ 100 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
    have hcr : (c : ℝ) ≤ 40 * (G.n : ℝ) + 40 * (G.m : ℝ) + 10 := by exact_mod_cast hc
    have hnr : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hn
    nlinarith [show (0 : ℝ) ≤ (G.m : ℝ) from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ (G.n : ℝ) from Nat.cast_nonneg _]
  have h := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_mul (by norm_num), work_ofReal G] at h
  simpa using h

private theorem contracted_work_le (G : Multigraph) (s : Fin G.n)
    (z : ZeroContracted G s) : ssspWork z.Gc.toMultigraph ≤ ssspWork G := by
  unfold ssspWork
  apply add_le_add
  · exact_mod_cast z.m_le
  · apply mul_le_mul
    · exact_mod_cast z.n_le
    · exact ENNReal.ofReal_le_ofReal (tau_mono z.n_le)
    · exact zero_le
    · exact zero_le

/-- An absolute coefficient, independent of graph sizes and edge lengths. -/
noncomputable def shortestPathsWorkConstant : ENNReal :=
  200 + ENNReal.ofReal (10 * (2 : ℝ)^1024 + 50) + positiveWorkConstant

/-- Expected work of Algorithm 7 on every finite nonnegative multigraph. -/
private theorem nat_cost_ofReal {c : ℕ} {A : ℝ} (hc : (c : ℝ) ≤ A) :
    (c : ENNReal) ≤ ENNReal.ofReal A := by
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hc

private theorem cost_conversion (c K : ℕ) (W : ℝ)
    (hc : (c : ℝ) ≤ (10 * (K : ℝ) + 50) * W) :
    (c : ENNReal) ≤ ENNReal.ofReal (10 * (K : ℝ) + 50) * ENNReal.ofReal W := by
  have h := ENNReal.ofReal_le_ofReal hc
  rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 10 * (K : ℝ) + 50 by positivity)] at h
  simpa only [ENNReal.ofReal_natCast] using h

private theorem branch_cost {α β : Type} (c1 c2 : Prop) [Decidable c1] [Decidable c2]
    (a b : Comp α) (p : LVComp β) (f : β → LVComp α) (W C P : ENNReal)
    (ha : (a.cost : ENNReal) ≤ 100 * W)
    (hb : c2 → (b.cost : ENNReal) ≤ C * W)
    (hp : ¬ c2 → LVComp.expectedCost p ≤ P * W)
    (hf : ∀ d, LVComp.expectedCost (f d) ≤ 100 * W) :
    LVComp.expectedCost (if c1 then LVComp.ofComp a else
      if c2 then LVComp.ofComp b else LVComp.seq p f) ≤ (100 + C + P) * W := by
  by_cases h1 : c1
  · rw [if_pos h1, LVComp.ofComp_expectedCost]
    have hcoef : (100 : ENNReal) ≤ 100 + C + P :=
      le_trans (show (100 : ENNReal) ≤ 100 + C from le_self_add) le_self_add
    exact ha.trans (mul_le_mul_left hcoef W)
  · rw [if_neg h1]
    by_cases h2 : c2
    · rw [if_pos h2, LVComp.ofComp_expectedCost]
      have hcoef : C ≤ 100 + C + P :=
        le_trans (show C ≤ 100 + C from le_add_self) le_self_add
      exact (hb h2).trans (mul_le_mul_left hcoef W)
    · rw [if_neg h2]
      have hc := LVComp.seq_expectedCost_le p f (fun _ => True)
        (P * W) (100 * W) (fun _ _ => trivial) (hp h2) (fun d _ => hf d)
      calc
        _ ≤ P * W + 100 * W := hc
        _ ≤ (100 + C + P) * W := by
          rw [add_mul, add_mul]
          calc
            P * W + 100 * W ≤ P * W + (100 * W + C * W) :=
              add_le_add_right le_self_add _
            _ = 100 * W + C * W + P * W := by ac_rfl

set_option maxHeartbeats 0 in
private theorem shortestPaths_branch_cost (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (K : ℕ) (hK : ∀ N, N ≤ (L N)^64 → N ≤ K) :
    LVComp.expectedCost
      (if zc.Gc.n = 1 then LVComp.ofComp (singletonBranch G s zc)
       else if zc.Gc.n ≤ (L zc.Gc.n)^64 then LVComp.ofComp (boundedBranch G s zc)
       else LVComp.seq (positiveShortestPaths zc.Gc zc.sc)
          (fun d => LVComp.ofComp (restoreSSSPOutput G s zc d))) ≤
      (100 + ENNReal.ofReal (10 * (K : ℝ) + 50) + positiveWorkConstant) * ssspWork G := by
  let W := ssspWork G
  let C := ENNReal.ofReal (10 * (K : ℝ) + 50)
  have hrest : ∀ d, ((restoreSSSPOutput G s zc d).cost : ENNReal) ≤ 100 * W := by
    intro d
    exact linear_cost_work G s (restoreSSSPOutput G s zc d).cost (by
      have := restoreSSSPOutput_cost_le G s zc d
      omega)
  have hW := contracted_work_le G s zc
  apply branch_cost (zc.Gc.n = 1) (zc.Gc.n ≤ (L zc.Gc.n)^64)
    (singletonBranch G s zc) (boundedBranch G s zc)
    (positiveShortestPaths zc.Gc zc.sc)
    (fun d => LVComp.ofComp (restoreSSSPOutput G s zc d)) W C positiveWorkConstant
  · exact linear_cost_work G s (singletonBranch G s zc).cost (by
      have := singletonBranch_cost_le G s zc
      omega)
  · intro hb
    have hc := cost_conversion (boundedBranch G s zc).cost K
      ((G.m : ℝ) + (G.n : ℝ) * tau G.n)
      (boundedBranch_cost_le_aux G s zc K (hK _ hb))
    exact hc.trans (mul_le_mul_right (le_of_eq (work_ofReal G)) C)
  · intro hb
    exact (positiveShortestPaths_expectedCost_linear zc.Gc zc.sc (by omega)).trans
      (mul_le_mul_right hW _)
  · intro d
    rw [LVComp.ofComp_expectedCost]
    exact hrest d

set_option maxHeartbeats 0 in
private theorem shortestPaths_expectedCost_aux (G : Multigraph) (s : Fin G.n)
    (K : ℕ) (hK : ∀ N, N ≤ (L N)^64 → N ≤ K) :
    LVComp.expectedCost (shortestPaths G s) ≤ (200 + ENNReal.ofReal (10 * (K : ℝ) + 50) + positiveWorkConstant) * ssspWork G := by
  unfold shortestPaths
  generalize hz : contractZeroComponents G s = z
  let zc := z.val
  let W := ssspWork G
  let C := ENNReal.ofReal (10 * (K : ℝ) + 50)
  have hzero : (z.cost : ENNReal) ≤ 100 * W :=
    linear_cost_work G s _ (by
      have hc := contractZeroComponents_cost_le G s
      rw [hz] at hc
      omega)
  have hbranch := shortestPaths_branch_cost G s zc K hK
  have hc := LVComp.seq_expectedCost_le (LVComp.ofComp z)
    (fun _ => if zc.Gc.n = 1 then LVComp.ofComp (singletonBranch G s zc)
       else if zc.Gc.n ≤ (L zc.Gc.n)^64 then LVComp.ofComp (boundedBranch G s zc)
       else LVComp.seq (positiveShortestPaths zc.Gc zc.sc)
          (fun d => LVComp.ofComp (restoreSSSPOutput G s zc d)))
    (fun _ => True) (100 * W) ((100 + C + positiveWorkConstant) * W)
    (fun _ _ => trivial) (by rw [LVComp.ofComp_expectedCost]; exact hzero)
    (fun _ _ => hbranch)
  change LVComp.expectedCost (LVComp.seq (LVComp.ofComp z) _) ≤ _
  calc
    _ ≤ 100 * W + (100 + C + positiveWorkConstant) * W := hc
    _ = (200 + ENNReal.ofReal (10 * (K : ℝ) + 50) + positiveWorkConstant) * ssspWork G := by
      dsimp [C, W]
      ring

/-- Expected work of Algorithm 7, with an absolute finite coefficient. -/
theorem shortestPaths_expectedCost_le (G : Multigraph) (s : Fin G.n) :
    LVComp.expectedCost (shortestPaths G s) ≤ shortestPathsWorkConstant * ssspWork G :=
  by
    have h := shortestPaths_expectedCost_aux G s (2^1024) bounded_L64_le
    simpa only [shortestPathsWorkConstant, Nat.cast_pow, Nat.cast_ofNat] using h

theorem shortestPathsWorkConstant_ne_top : shortestPathsWorkConstant ≠ ⊤ := by
  unfold shortestPathsWorkConstant positiveWorkConstant
  finiteness

theorem shortestPaths_expectedCost_ne_top (G : Multigraph) (s : Fin G.n) :
    LVComp.expectedCost (shortestPaths G s) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (shortestPaths_expectedCost_le G s)
  exact ENNReal.mul_ne_top shortestPathsWorkConstant_ne_top (by unfold ssspWork; finiteness)

end StageCostHelpers

end SSSP.Outer
