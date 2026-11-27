import SSSP.Routing.SampleAndPrune
import SSSP.Model.Asymptotics
import Mathlib.Tactic

/-!
# Certificate Assignment via Sample Estimation — Algorithm 4 and Lemma 6.8 (Section 6.3)

Implements **Algorithm 4 (`nameRoutes`)** and proves **Lemma 6.8 (`nameRoutes_spec`)**,
together with the linear-time corollary `nameRoutes_expectedCost_linear` for
`t ≤ 2 * (1 + N / (L N)^64)`.
-/

set_option autoImplicit false

namespace SSSP.Routing

open SSSP.Model SSSP.Primitives
open scoped Classical

/-- Post-processing step of Algorithm 4 (`nameRoutes`): given `bestEdge` and `loopOut`, builds the
sorted dictionary `dict` and assigns every edge `e : Fin G.M` its dictionary index in `O(|recW| log |recW| + M)`. -/
private noncomputable def nameRoutesPost (G : PivotGraph) (bestEdge : Fin G.M → Fin G.M)
    (loopOut : (Fin G.M → ℕ) × List ℝ) : LVComp (RouteCertificate G) :=
  let dictComp := buildDictionary loopOut.2
  let dict := dictComp.val.1
  let oldToDict := dictComp.val.2
  have hdict := buildDictionary_spec loopOut.2
  if hvalid : ∀ e : Fin G.M,
      ∃ (hlt1 : loopOut.1 (bestEdge e) < loopOut.2.length)
        (hlt2 : oldToDict ⟨loopOut.1 (bestEdge e), hlt1⟩ < dict.length),
        let lam := dict[oldToDict ⟨loopOut.1 (bestEdge e), hlt1⟩]'hlt2
        lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam then
    LVComp.ofComp (
      Comp.bind dictComp fun _ =>
      Comp.emitN .arrayRead (2 * G.M)
        { pCeil := 2 ^ certPExp G
          P_ge_one := by simpa only [Nat.cast_pow, Nat.cast_ofNat, certP] using certP_ge_one G
          dict := dict
          dict_sorted := hdict.1
          certIdx := fun e =>
            let h1 := (hvalid e).choose
            ⟨oldToDict ⟨loopOut.1 (bestEdge e), h1⟩, (hvalid e).choose_spec.choose⟩
          mem_range := fun e => (hvalid e).choose_spec.choose_spec.1
          le_weight := fun e => (hvalid e).choose_spec.choose_spec.2.1
          exists_walk := fun e => by simpa only [Nat.cast_pow, Nat.cast_ofNat, certP] using (hvalid e).choose_spec.choose_spec.2.2 })
  else
    let drComp := buildDictionary ((List.finRange G.M).map G.a)
    let dr := drComp.val
    have hdr := buildDictionary_spec ((List.finRange G.M).map G.a)
    LVComp.ofComp (
      Comp.bind drComp fun _ =>
        Comp.pure
          { pCeil := 2 ^ certPExp G
            P_ge_one := by simpa only [Nat.cast_pow, Nat.cast_ofNat, certP] using certP_ge_one G
            dict := dr.1
            dict_sorted := hdr.1
            certIdx := fun e =>
              have he : e.val < ((List.finRange G.M).map G.a).length := by simp [e.isLt]
              ⟨dr.2 ⟨e.val, he⟩, (hdr.2.2.1 ⟨e.val, he⟩).choose⟩
            mem_range := fun e => by
              have he : e.val < ((List.finRange G.M).map G.a).length := by simp [e.isLt]
              have hget := (hdr.2.2.1 ⟨e.val, he⟩).choose_spec
              have hga : ((List.finRange G.M).map G.a)[e.val]'he = G.a e := by simp
              dsimp only; rw [hget, hga]; exact ⟨e, rfl⟩
            le_weight := fun e => by
              have he : e.val < ((List.finRange G.M).map G.a).length := by simp [e.isLt]
              have hget := (hdr.2.2.1 ⟨e.val, he⟩).choose_spec
              have hga : ((List.finRange G.M).map G.a)[e.val]'he = G.a e := by simp
              dsimp only; rw [hget, hga]
            exists_walk := fun e => by
              have he : e.val < ((List.finRange G.M).map G.a).length := by simp [e.isLt]
              have hget := (hdr.2.2.1 ⟨e.val, he⟩).choose_spec
              have hga : ((List.finRange G.M).map G.a)[e.val]'he = G.a e := by simp
              dsimp only; rw [hget, hga]
              refine ⟨.cons e (Or.inl ⟨rfl, rfl⟩) (.nil _), ?_⟩
              simp only [PivotGraph.Walk.len, add_zero]
              have hP1 := certP_ge_one G; have ha := G.a_pos e
              simp only [Nat.cast_pow, Nat.cast_ofNat]
              unfold certP at hP1
              nlinarith })

/-- Reference formulation of **Algorithm 4 (`nameRoutes`)**.
The default shortest-path implementation uses `nameConstructedRoutes` through
the retained-graph routing adapter.
Given a pivot-routing instance `G : PivotGraph`, computes a certified `RouteCertificate G`
with common stretch factor `P = certP G = 2 ^ ⌈log₂(8 * 256 * g(t) * u^2)⌉` and dictionary
size `O(t * log^2(t + 2))` in expected `O(M + t * log^4(t + 2))` operations. -/
noncomputable def nameRoutes (G : PivotGraph) : LVComp (RouteCertificate G) :=
  if hM : G.M = 0 then
    LVComp.ofComp (Comp.pure
      { pCeil := 2 ^ certPExp G
        P_ge_one := by simpa only [Nat.cast_pow, Nat.cast_ofNat, certP] using certP_ge_one G
        dict := []
        dict_sorted := List.Pairwise.nil
        certIdx := fun e => absurd e.isLt (by omega)
        mem_range := fun e => absurd e.isLt (by omega)
        le_weight := fun e => absurd e.isLt (by omega)
        exists_walk := fun e => absurd e.isLt (by omega) })
  else
    let dedupComp := dedupPivotEdges G
    let reps := dedupComp.val.1
    let bestEdge := dedupComp.val.2
    have hdedup := dedupPivotEdges_spec G
    LVComp.seq (LVComp.ofComp dedupComp) fun _ =>
    LVComp.seq (certLoopAux G reps.length reps hdedup.1) fun loopOut =>
      nameRoutesPost G bestEdge loopOut

/-- Helper: every valid `loopOut` satisfies the `hvalid` predicate in `nameRoutes`. -/
private theorem nameRoutes_hvalid_of_loopOut (G : PivotGraph)
    (loopOut : (Fin G.M → ℕ) × List ℝ)
    (hloop : ∀ e ∈ (dedupPivotEdges G).val.1, ∃ hlt : loopOut.1 e < loopOut.2.length,
      let lam := loopOut.2[loopOut.1 e]'hlt
      lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam) :
    let bestEdge := (dedupPivotEdges G).val.2
    let dict := (buildDictionary loopOut.2).val.1
    let oldToDict := (buildDictionary loopOut.2).val.2
    ∀ e : Fin G.M,
      ∃ (hlt1 : loopOut.1 (bestEdge e) < loopOut.2.length)
        (hlt2 : oldToDict ⟨loopOut.1 (bestEdge e), hlt1⟩ < dict.length),
        let lam := dict[oldToDict ⟨loopOut.1 (bestEdge e), hlt1⟩]'hlt2
        lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam := by
  dsimp only
  have hdedup := dedupPivotEdges_spec G
  have hdict := buildDictionary_spec loopOut.2
  have hcast_len : ∀ {x1 y1 x2 y2 : Fin G.t} (hx : x1 = x2) (hy : y1 = y2) (q : G.Walk x1 y1),
      (q.cast hx hy).len = q.len := by rintro _ _ _ _ rfl rfl q; rfl
  intro e
  obtain ⟨hmem_r, hsym_eq, hle_a⟩ := hdedup.2.2.2.1 e
  obtain ⟨hlt1, hrg, hle_rep, ⟨p, hp_len⟩⟩ := hloop ((dedupPivotEdges G).val.2 e) hmem_r
  obtain ⟨hlt2, hdict_eq⟩ := hdict.2.2.1 ⟨loopOut.1 ((dedupPivotEdges G).val.2 e), hlt1⟩
  refine ⟨hlt1, hlt2, ?_⟩
  rw [hdict_eq]
  refine ⟨hrg, hle_rep.trans hle_a, ?_⟩
  rw [Sym2.eq_iff] at hsym_eq
  rcases hsym_eq with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨p.cast hu hv, by rw [hcast_len]; exact hp_len⟩
  · exact ⟨p.reverse.cast hv hu, by rw [hcast_len, PivotGraph.Walk.len_reverse]; exact hp_len⟩

/-- **Lemma 6.8 (`lem:names`)**:
Algorithm 4 (`nameRoutes G`) is a Las Vegas computation (`LVComp (RouteCertificate G)`)
that terminates almost surely and:
1. **AlwaysCorrect**: every terminating outcome `cert` in support is a valid `RouteCertificate G`
   with `cert.P = certP G`, dictionary size `cert.dict.length ≤ 3500 * G.t * (uParam G.t)^2`,
   and `cert.P ≤ 16 * 256 * (4 * uParam G.t + 3) * (uParam G.t)^2`.
2. **Expected cost**:
   `expectedCost (nameRoutes G) ≤ (100000000 * (treeQueryOverhead : ENNReal)) * (G.M + G.t * (uParam G.t)^4)`. -/
private theorem routeQueryOverhead_ge (x : ENNReal) : x ≤ (treeQueryOverhead : ENNReal) * x := by
  have hk : (1 : ENNReal) ≤ (treeQueryOverhead : ENNReal) := by exact_mod_cast treeQueryOverhead_pos
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hk zero_le

theorem nameRoutes_spec (G : PivotGraph) :
    let p := nameRoutes G
    LVComp.AlwaysCorrect p (fun cert =>
      cert.P = certP G ∧
      cert.dict.length ≤ 3500 * G.t * (uParam G.t) ^ 2 ∧
      cert.P ≤ 16 * 256 * (4 * (uParam G.t : ℝ) + 3) * (uParam G.t : ℝ) ^ 2) ∧
    LVComp.expectedCost p ≤
      (100000000 * (treeQueryOverhead : ENNReal)) * ((G.M : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4) := by
  dsimp only
  by_cases hM : G.M = 0
  · unfold nameRoutes
    rw [dif_pos hM]
    refine ⟨LVComp.ofComp_alwaysCorrect _ _ ⟨by simp only [Comp.pure_val,RouteCertificate.P,Nat.cast_pow,Nat.cast_ofNat,certP], by simp, by simpa only [Comp.pure_val,RouteCertificate.P,Nat.cast_pow,Nat.cast_ofNat,certP] using certP_le_bound G⟩, ?_⟩
    rw [LVComp.ofComp_expectedCost]; simp
  · have hM_pos : 0 < G.M := Nat.pos_of_ne_zero hM
    set dedupComp := dedupPivotEdges G
    set reps := dedupComp.val.1
    have hdedup := dedupPivotEdges_spec G
    have hreps_pos : 0 < reps.length := by
      have hmem := (hdedup.2.2.2.1 ⟨0, hM_pos⟩).1
      exact List.length_pos_of_mem hmem
    have ht2 : 2 ≤ G.t := hdedup.1.two_le_t_of_pos hreps_pos
    have hu2 : 2 ≤ uParam G.t := uParam_ge_two ht2
    have hlog_reps : Nat.log 2 reps.length + 1 ≤ 2 * uParam G.t := by
      have hsq : reps.length ≤ G.t * G.t := hdedup.2.2.1
      have hpow : G.t + 2 ≤ 2 ^ uParam G.t := Nat.le_pow_clog (by norm_num) (G.t + 2)
      have hlt : reps.length < 2 ^ (2 * uParam G.t) := by
        have h1 : (G.t + 2) ^ 2 ≤ (2 ^ uParam G.t) ^ 2 := Nat.pow_le_pow_left hpow 2
        rw [← pow_mul, mul_comm (uParam G.t) 2] at h1
        nlinarith
      have hlog_lt := (Nat.log_lt_iff_lt_pow (by norm_num) (ne_of_gt hreps_pos)).mpr hlt
      omega
    have hrec_bound : (Nat.log 2 reps.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t ≤
        3500 * G.t * (uParam G.t) ^ 2 := by
      have h1 : (Nat.log 2 reps.length + 1) * 1120 * G.t * uParam G.t ≤
          (2 * uParam G.t) * 1120 * G.t * uParam G.t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlog_reps))
      have h2 : (2 * uParam G.t) * 1120 * G.t * uParam G.t = 2240 * (G.t * (uParam G.t) ^ 2) := by ring
      have h3 : 32 * G.t ≤ 32 * (G.t * (uParam G.t) ^ 2) :=
        Nat.mul_le_mul_left 32 (Nat.le_mul_of_pos_right G.t (by positivity))
      have h4 : 3500 * G.t * (uParam G.t) ^ 2 = 3500 * (G.t * (uParam G.t) ^ 2) := by ring
      omega
    have hloop := certLoopAux_spec G reps.length reps hdedup.1 (le_refl _)
    let Ploop : ((Fin G.M → ℕ) × List ℝ) → Prop := fun loopOut =>
      loopOut.2.length ≤ (Nat.log 2 reps.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t ∧
      ∀ e ∈ reps, ∃ hlt : loopOut.1 e < loopOut.2.length,
        let lam := loopOut.2[loopOut.1 e]'hlt
        lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam
    refine ⟨?_, ?_⟩
    · -- AlwaysCorrect
      unfold nameRoutes
      rw [dif_neg hM]
      refine LVComp.seq_alwaysCorrect _ _ (fun _ => True) _ (fun _ _ => trivial) (fun _ _ => ?_)
      refine LVComp.seq_alwaysCorrect _ _ Ploop _ hloop.1 (fun loopOut hlo => ?_)
      unfold nameRoutesPost
      have hvalid := nameRoutes_hvalid_of_loopOut G loopOut hlo.2
      rw [dif_pos hvalid]
      refine LVComp.ofComp_alwaysCorrect _ _ ?_
      simp only [Comp.bind_val', Comp.emitN_val]
      refine ⟨by simp only [Comp.pure_val,RouteCertificate.P,Nat.cast_pow,Nat.cast_ofNat,certP], ?_, by simpa only [Comp.pure_val,RouteCertificate.P,Nat.cast_pow,Nat.cast_ofNat,certP] using certP_le_bound G⟩
      exact (buildDictionary_spec loopOut.2).2.1.trans (hlo.1.trans hrec_bound)
    · -- Expected cost
      unfold nameRoutes
      rw [dif_neg hM]
      have hc_dedup : LVComp.expectedCost (LVComp.ofComp dedupComp) ≤
          (18 * (treeQueryOverhead : ENNReal)) * (G.M : ENNReal) + (14 * (treeQueryOverhead : ENNReal)) * (G.t : ENNReal) := by
        rw [LVComp.ofComp_expectedCost]
        apply le_trans (show _ ≤ 18 * (G.M : ENNReal) + 14 * (G.t : ENNReal) by exact_mod_cast hdedup.2.2.2.2)
        convert routeQueryOverhead_ge (18 * (G.M : ENNReal) + 14 * (G.t : ENNReal)) using 1 <;> ring
      have hc_loop : LVComp.expectedCost (certLoopAux G reps.length reps hdedup.1) ≤
          (28000010 * (treeQueryOverhead : ENNReal)) * (G.M : ENNReal) + (28010000 * (treeQueryOverhead : ENNReal)) * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4) := by
        have h1 : (reps.length : ENNReal) ≤ (G.M : ENNReal) := by exact_mod_cast hdedup.2.1
        have h2 : ((Nat.log 2 reps.length + 1 : ℕ) : ENNReal) ≤ 2 * (uParam G.t : ENNReal) := by
          exact_mod_cast hlog_reps
        calc LVComp.expectedCost (certLoopAux G reps.length reps hdedup.1)
            ≤ (28000010 * (treeQueryOverhead : ENNReal)) * (reps.length : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 reps.length + 1 : ℕ) : ENNReal) *
                  (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := hloop.2
          _ ≤ (28000010 * (treeQueryOverhead : ENNReal)) * (G.M : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * ((2 * (uParam G.t : ENNReal)) *
                  (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 zero_le)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2 zero_le) zero_le) zero_le)
          _ = (28000010 * (treeQueryOverhead : ENNReal)) * (G.M : ENNReal) + (28010000 * (treeQueryOverhead : ENNReal)) * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4) := by ring
      have hc_post : ∀ loopOut, Ploop loopOut →
          LVComp.expectedCost (nameRoutesPost G dedupComp.val.2 loopOut) ≤
          (2 * (treeQueryOverhead : ENNReal)) * (G.M : ENNReal) + (200000 * (treeQueryOverhead : ENNReal)) * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4) := by
        intro loopOut hlo
        unfold nameRoutesPost
        have hvalid := nameRoutes_hvalid_of_loopOut G loopOut hlo.2
        rw [dif_pos hvalid, LVComp.ofComp_expectedCost]
        simp only [Comp.bind_cost', Comp.emitN_cost]
        have hdict_c := (buildDictionary_spec loopOut.2).2.2.2
        have hlen_le : loopOut.2.length ≤ 3500 * G.t * (uParam G.t) ^ 2 := hlo.1.trans hrec_bound
        have hclog_le : Nat.clog 2 (loopOut.2.length + 2) ≤ 16 * uParam G.t := by
          have hu_pow : uParam G.t ≤ 2 ^ uParam G.t := Nat.le_of_lt Nat.lt_two_pow_self
          have ht_pow : G.t + 2 ≤ 2 ^ uParam G.t := Nat.le_pow_clog (by norm_num) (G.t + 2)
          have h1 : loopOut.2.length + 2 ≤ 2 ^ (16 * uParam G.t) := by
            have h3502 : 3500 * G.t * (uParam G.t) ^ 2 + 2 ≤ 2 ^ 12 * (G.t * (uParam G.t) ^ 2) := by
              have : 1 ≤ G.t * (uParam G.t) ^ 2 := Nat.mul_pos (by omega) (by positivity)
              have : 2 ^ 12 = 4096 := by norm_num
              have : 3500 * G.t * (uParam G.t) ^ 2 = 3500 * (G.t * (uParam G.t) ^ 2) := by ring
              omega
            have h2 : G.t * (uParam G.t) ^ 2 ≤ 2 ^ (3 * uParam G.t) := by
              calc G.t * (uParam G.t) ^ 2
                  ≤ (2 ^ uParam G.t) * (2 ^ uParam G.t) ^ 2 :=
                    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hu_pow 2)
                _ = 2 ^ (3 * uParam G.t) := by rw [← pow_mul, ← pow_add]; ring_nf
            have h3 : 2 ^ 12 * 2 ^ (3 * uParam G.t) = 2 ^ (12 + 3 * uParam G.t) := (pow_add 2 _ _).symm
            have h4 : 2 ^ (12 + 3 * uParam G.t) ≤ 2 ^ (16 * uParam G.t) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            calc loopOut.2.length + 2
                ≤ 3500 * G.t * (uParam G.t) ^ 2 + 2 := Nat.add_le_add_right hlen_le 2
              _ ≤ 2 ^ 12 * (G.t * (uParam G.t) ^ 2) := h3502
              _ ≤ 2 ^ 12 * 2 ^ (3 * uParam G.t) := Nat.mul_le_mul_left _ h2
              _ = 2 ^ (12 + 3 * uParam G.t) := h3
              _ ≤ 2 ^ (16 * uParam G.t) := h4
          exact Nat.clog_le_of_le_pow h1
        have hnat : (buildDictionary loopOut.2).cost + 2 * G.M ≤
            2 * G.M + 200000 * (G.t * (uParam G.t) ^ 4) := by
          have h1 : (3 * Nat.clog 2 (loopOut.2.length + 2) + 4) * loopOut.2.length ≤
              (52 * uParam G.t) * (3500 * G.t * (uParam G.t) ^ 2) :=
            Nat.mul_le_mul (by omega) hlen_le
          have h2 : (52 * uParam G.t) * (3500 * G.t * (uParam G.t) ^ 2) =
              182000 * (G.t * (uParam G.t) ^ 3) := by ring
          have h3 : G.t * (uParam G.t) ^ 3 ≤ G.t * (uParam G.t) ^ 4 :=
            Nat.mul_le_mul_left G.t (Nat.pow_le_pow_right (by omega) (by norm_num))
          omega
        apply le_trans (show _ ≤ 2 * (G.M : ENNReal) + 200000 * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4) by exact_mod_cast hnat)
        convert routeQueryOverhead_ge (2 * (G.M : ENNReal) + 200000 * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4)) using 1 <;> ring
      refine LVComp.seq_expectedCost_le _ _ (fun _ => True)
        ((18 * (treeQueryOverhead : ENNReal)) * (G.M : ENNReal) + (14 * (treeQueryOverhead : ENNReal)) * (G.t : ENNReal))
        ((28000012 * (treeQueryOverhead : ENNReal)) * (G.M : ENNReal) + (28210000 * (treeQueryOverhead : ENNReal)) * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4))
        (fun _ _ => trivial) hc_dedup (fun _ _ =>
          LVComp.seq_expectedCost_le _ _ Ploop _ _ hloop.1 hc_loop hc_post |>.trans (by ring_nf; exact le_rfl))
        |>.trans ?_
      have ht_le : (G.t : ENNReal) ≤ (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4 := by
        have h1 : (1 : ENNReal) ≤ (uParam G.t : ENNReal) ^ 4 := by
          have : 1 ≤ (uParam G.t) ^ 4 := one_le_pow₀ (by omega)
          exact_mod_cast this
        calc (G.t : ENNReal) = (G.t : ENNReal) * 1 := (mul_one _).symm
          _ ≤ (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4 := mul_le_mul_of_nonneg_left h1 zero_le
      set A := (G.M : ENNReal)
      set B := (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4
      calc ((18 * (treeQueryOverhead : ENNReal)) * A + (14 * (treeQueryOverhead : ENNReal)) * (G.t : ENNReal)) + ((28000012 * (treeQueryOverhead : ENNReal)) * A + (28210000 * (treeQueryOverhead : ENNReal)) * B)
          ≤ ((18 * (treeQueryOverhead : ENNReal)) * A + (14 * (treeQueryOverhead : ENNReal)) * B) + ((28000012 * (treeQueryOverhead : ENNReal)) * A + (28210000 * (treeQueryOverhead : ENNReal)) * B) :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht_le zero_le)) le_rfl
        _ = (28000030 * (treeQueryOverhead : ENNReal)) * A + (28210014 * (treeQueryOverhead : ENNReal)) * B := by ring
        _ ≤ (100000000 * (treeQueryOverhead : ENNReal)) * A + (100000000 * (treeQueryOverhead : ENNReal)) * B :=
            add_le_add (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
              (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
        _ = (100000000 * (treeQueryOverhead : ENNReal)) * (A + B) := by ring

/-- **Linear-time Corollary of Lemma 6.8 (`lem:names`)**:
Whenever the pivot count satisfies `G.t ≤ 2 * (1 + N / (L N)^64)` in the nontrivial regime
`(L N)^64 < N`, `nameRoutes G` runs in `O(G.M + N)` expected operations (`≤ (400000000 * (treeQueryOverhead : ENNReal)) * (G.M + N)`). -/
theorem nameRoutes_expectedCost_linear (G : PivotGraph) (N : ℕ)
    (hN : (L N) ^ 64 < N) (ht : G.t ≤ 2 * (1 + N / (L N) ^ 64)) :
    LVComp.expectedCost (nameRoutes G) ≤ (400000000 * (treeQueryOverhead : ENNReal)) * ((G.M : ENNReal) + (N : ENNReal)) := by
  have hspec := (nameRoutes_spec G).2
  have hLpos : 1 ≤ L N := L_ge_one N
  have ht_le_N : G.t ≤ 4 * N := by
    have hdiv : N / (L N) ^ 64 ≤ N := Nat.div_le_self N _
    have hNpos : 1 ≤ N := by
      have : 1 ≤ (L N) ^ 64 := one_le_pow₀ hLpos
      omega
    omega
  have hu_le : uParam G.t ≤ 3 * L N := by
    unfold uParam L
    have hpow : N + 2 ≤ 2 ^ Nat.clog 2 (N + 2) := Nat.le_pow_clog (by norm_num) (N + 2)
    have h1 : G.t + 2 ≤ 2 ^ (3 * Nat.clog 2 (N + 2)) := by
      have h4 : 4 * (N + 2) ≤ 4 * 2 ^ Nat.clog 2 (N + 2) := Nat.mul_le_mul_left 4 hpow
      have h2_2 : 4 * 2 ^ Nat.clog 2 (N + 2) = 2 ^ (Nat.clog 2 (N + 2) + 2) := by
        rw [pow_add]; norm_num; ring
      have hc1 : 1 ≤ Nat.clog 2 (N + 2) := L_ge_one N
      have hle : 2 ^ (Nat.clog 2 (N + 2) + 2) ≤ 2 ^ (3 * Nat.clog 2 (N + 2)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.clog_le_of_le_pow h1
  have hpoly : G.t * (uParam G.t) ^ 4 ≤ 4 * N := by
    have hL4 : (uParam G.t) ^ 4 ≤ 81 * (L N) ^ 4 := by
      calc (uParam G.t) ^ 4 ≤ (3 * L N) ^ 4 := Nat.pow_le_pow_left hu_le 4
        _ = 81 * (L N) ^ 4 := by ring
    have h81_le : 81 * (L N) ^ 4 ≤ (L N) ^ 10 := by
      have hN_ge2 : 2 ≤ N := by
        by_contra hlt; push Not at hlt
        have : N ≤ 1 := by omega
        have h1 : 1 ≤ (L N) ^ 64 := one_le_pow₀ hLpos
        omega
      have hL_ge2 : 2 ≤ L N := L_ge_two N (by omega)
      have hN_gt : 2 ^ 64 < N := lt_of_le_of_lt (Nat.pow_le_pow_left hL_ge2 64) hN
      have hL_ge64 : 64 ≤ L N := by
        unfold L
        have hlt : 2 ^ 63 < N + 2 := by
          have : 2 ^ 63 < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
          omega
        have := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlt
        omega
      calc 81 * (L N) ^ 4 ≤ (L N) ^ 2 * (L N) ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (L N) ^ 6 := by ring
        _ ≤ (L N) ^ 10 := Nat.pow_le_pow_right hLpos (by norm_num)
    have hpiv := pivot_polylog_le_linear N hN
    calc G.t * (uParam G.t) ^ 4
        ≤ (2 * (1 + N / (L N) ^ 64)) * (L N) ^ 10 := Nat.mul_le_mul ht (hL4.trans h81_le)
      _ = 2 * ((1 + N / (L N) ^ 64) * (L N) ^ 10) := by ring
      _ ≤ 2 * (2 * N) := Nat.mul_le_mul_left 2 hpiv
      _ = 4 * N := by ring
  have hpoly_enn : (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4 ≤ 4 * (N : ENNReal) := by
    exact_mod_cast hpoly
  calc LVComp.expectedCost (nameRoutes G)
      ≤ (100000000 * (treeQueryOverhead : ENNReal)) * ((G.M : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4) := hspec
    _ ≤ (100000000 * (treeQueryOverhead : ENNReal)) * ((G.M : ENNReal) + 4 * (N : ENNReal)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hpoly_enn) zero_le
    _ = (100000000 * (treeQueryOverhead : ENNReal)) * (G.M : ENNReal) + (400000000 * (treeQueryOverhead : ENNReal)) * (N : ENNReal) := by ring
    _ ≤ (400000000 * (treeQueryOverhead : ENNReal)) * (G.M : ENNReal) + (400000000 * (treeQueryOverhead : ENNReal)) * (N : ENNReal) :=
        add_le_add (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le) le_rfl
    _ = (400000000 * (treeQueryOverhead : ENNReal)) * ((G.M : ENNReal) + (N : ENNReal)) := by ring

theorem finalRoutingAssignment_spec (G : PivotGraph)
    (loopOut : (Fin G.M → ℕ) × List ℝ)
    (hloop : ∀ e ∈ (dedupPivotEdges G).val.1, ∃ hlt : loopOut.1 e < loopOut.2.length,
      let lam := loopOut.2[loopOut.1 e]'hlt
      lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam) :
    let bestEdge := (dedupPivotEdges G).val.2
    let dict := (buildDictionary loopOut.2).val.1
    let oldToDict := (buildDictionary loopOut.2).val.2
    ∀ e : Fin G.M,
      ∃ (hlt1 : loopOut.1 (bestEdge e) < loopOut.2.length)
        (hlt2 : oldToDict ⟨loopOut.1 (bestEdge e), hlt1⟩ < dict.length),
        let lam := dict[oldToDict ⟨loopOut.1 (bestEdge e), hlt1⟩]'hlt2
        lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam :=
  nameRoutes_hvalid_of_loopOut G loopOut hloop

end SSSP.Routing
