import SSSP.Routing.StoredAcceptedCertificateRound
import SSSP.Model.CertifiedComposition

/-! The accepted-round halving loop consumes the actual sampled-record backend.
Its proof reference uses this same backend; no equality with the former
estimator's random values is asserted. Simplicity is an erased support fact. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

/- The conditional simplicity test occurs only in this proof reference. -/
private noncomputable def storedCertificateLoopReference (G : PivotGraph) :
    ℕ → (U : List (Fin G.M)) → SimpleEdgeList G U →
    LVComp ((Fin G.M → ℕ) × List ℝ)
  | 0, U, _ => LVComp.ofComp (storedLoopBaseAux G U (fun _ => 0) [])
  | fuel + 1, U, hSimple =>
    if hU : 32 * G.t < U.length then
      LVComp.seq (storedCertRound G U hSimple hU) fun r =>
        if hrem : SimpleEdgeList G r.2.1 then
          LVComp.seq (storedCertificateLoopReference G fuel r.2.1 hrem) fun recOut =>
            LVComp.ofComp (
              Comp.bind (storedLoopMergeAux r.2.2.length r.1 recOut.1 r.2.1 r.1) fun merged =>
              Comp.bind (Comp.emitN .arrayWrite recOut.2.length (r.2.2 ++ recOut.2)) fun allRec =>
                Comp.pure (merged, allRec))
        else
          LVComp.ofComp (storedLoopBaseAux G U (fun _ => 0) [])
    else
      LVComp.ofComp (storedLoopBaseAux G U (fun _ => 0) [])

private theorem storedCertificateLoopReference_spec (G : PivotGraph) :
    ∀ (fuel : ℕ) (U : List (Fin G.M)) (hSimple : SimpleEdgeList G U),
      U.length ≤ fuel →
      LVComp.AlwaysCorrect (storedCertificateLoopReference G fuel U hSimple) (fun out =>
        out.2.length ≤ (Nat.log 2 U.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t ∧
        ∀ e ∈ U, ∃ hlt : out.1 e < out.2.length,
          let lam := out.2[out.1 e]'hlt
          lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧
          ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam) ∧
      LVComp.expectedCost (storedCertificateLoopReference G fuel U hSimple) ≤
        (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
        (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length + 1 : ℕ) : ENNReal) *
          (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
  intro fuel
  induction fuel with
  | zero =>
    intro U hSimple hlen
    have hnil : U = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    unfold storedCertificateLoopReference
    refine ⟨LVComp.ofComp_alwaysCorrect _ _ ⟨by change 0≤_;exact Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩, ?_⟩
    rw [LVComp.ofComp_expectedCost]
    simp [storedLoopBaseAux]
  | succ fuel ih =>
    intro U hSimple hfuel
    unfold storedCertificateLoopReference
    by_cases hU : 32 * G.t < U.length
    · rw [dif_pos hU]
      have hround := storedCertRound_spec G U hSimple hU
      have hU_ge2 : 2 ≤ U.length := by
        have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
        omega
      have ht2 : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
      have hu2 : 2 ≤ uParam G.t := uParam_ge_two ht2
      -- Helper for any valid round output `r`
      let P_round : ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ) → Prop := fun r =>
        SimpleEdgeList G r.2.1 ∧
        (∀ e ∈ r.2.1, e ∈ U) ∧
        2 * r.2.1.length ≤ U.length ∧
        r.2.2.length ≤ 1120 * G.t * uParam G.t ∧
        (∀ e ∈ U, e ∈ r.2.1 ∨
          ∃ hlt : r.1 e < r.2.2.length,
            let lam := r.2.2[r.1 e]'hlt
            lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧
            ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam)
      -- Key logarithmic halving lemma for `r.2.1.length ≤ U.length / 2`
      have hlog_drop : ∀ m : ℕ, 2 * m ≤ U.length →
          (Nat.log 2 m + 1) + 1 ≤ Nat.log 2 U.length + 1 ∨ m = 0 := by
        intro m hm
        by_cases hm0 : m = 0
        · exact Or.inr hm0
        · left
          have h1 : Nat.log 2 m ≤ Nat.log 2 (U.length / 2) := Nat.log_mono_right (by omega)
          have h2 : Nat.log 2 (U.length / 2) + 1 = Nat.log 2 U.length :=
            (Nat.log_of_one_lt_of_le (by norm_num) hU_ge2).symm
          omega
      refine ⟨?_, ?_⟩
      · -- AlwaysCorrect
        refine LVComp.seq_alwaysCorrect _ _ P_round _ hround.1 (fun r hr => ?_)
        rw [dif_pos hr.1]
        have hrem_le : r.2.1.length ≤ fuel := by omega
        have hih := ih r.2.1 hr.1 hrem_le
        refine LVComp.seq_alwaysCorrect _ _ _ _ hih.1 (fun recOut hrec => ?_)
        refine LVComp.ofComp_alwaysCorrect _ _ ?_
        change (r.2.2 ++ recOut.2).length ≤ (Nat.log 2 U.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t ∧
          ∀ e ∈ U, ∃ hlt : (storedLoopMergeAux r.2.2.length r.1 recOut.1 r.2.1 r.1).val e < (r.2.2 ++ recOut.2).length,
            let lam := (r.2.2 ++ recOut.2)[(storedLoopMergeAux r.2.2.length r.1 recOut.1 r.2.1 r.1).val e]'hlt
            lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧ ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam
        have hmrg := storedLoopMergeAux_spec r.2.2.length r.1 recOut.1 r.2.1 r.1
        refine ⟨?_, fun e heU => ?_⟩
        · rw [List.length_append]
          rcases hlog_drop r.2.1.length hr.2.2.1 with hdrop | hm0
          · have h1 : (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t + 1120 * G.t * uParam G.t =
                ((Nat.log 2 r.2.1.length + 1) + 1) * 1120 * G.t * uParam G.t := by ring
            have h2 : ((Nat.log 2 r.2.1.length + 1) + 1) * 1120 * G.t * uParam G.t ≤
                (Nat.log 2 U.length + 1) * 1120 * G.t * uParam G.t :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdrop))
            have := hr.2.2.2.1; have := hrec.1
            omega
          · have hlog1 : 1 ≤ Nat.log 2 U.length := Nat.log_pos (by norm_num) hU_ge2
            have hrec0 : recOut.2.length ≤ 1120 * G.t * uParam G.t + 32 * G.t := by
              have := hrec.1; rw [hm0, Nat.log_zero_right] at this; simpa using this
            have h2 : 2 * 1120 * G.t * uParam G.t ≤ (Nat.log 2 U.length + 1) * 1120 * G.t * uParam G.t :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
            have := hr.2.2.2.1
            have h2eq : 2 * 1120 * G.t * uParam G.t = 1120 * G.t * uParam G.t + 1120 * G.t * uParam G.t := by ring
            omega
        · by_cases her : e ∈ r.2.1
          · obtain ⟨hlt_rec, hrg, hle, hwalk⟩ := hrec.2 e her
            have hm_eq := hmrg.1 e her
            have hlt : (storedLoopMergeAux r.2.2.length r.1 recOut.1 r.2.1 r.1).val e < (r.2.2 ++ recOut.2).length := by
              rw [hm_eq, List.length_append]; omega
            refine ⟨hlt, ?_⟩
            have hget : (r.2.2 ++ recOut.2)[(storedLoopMergeAux r.2.2.length r.1 recOut.1 r.2.1 r.1).val e]'hlt =
                recOut.2[recOut.1 e]'hlt_rec := by
              simpa [hm_eq, List.getElem_append_right] using
                (List.getElem_append_right (l₁ := r.2.2) (l₂ := recOut.2) (i := r.2.2.length + recOut.1 e)
                  (Nat.le_add_right _ _))
            dsimp only; rw [hget]; exact ⟨hrg, hle, hwalk⟩
          · rcases hr.2.2.2.2 e heU with hrem' | ⟨hlt_r, hrg, hle, hwalk⟩
            · exact absurd hrem' her
            · have hm_eq := hmrg.2.1 e her
              have hlt : (storedLoopMergeAux r.2.2.length r.1 recOut.1 r.2.1 r.1).val e < (r.2.2 ++ recOut.2).length := by
                rw [hm_eq, List.length_append]; omega
              refine ⟨hlt, ?_⟩
              have hget : (r.2.2 ++ recOut.2)[(storedLoopMergeAux r.2.2.length r.1 recOut.1 r.2.1 r.1).val e]'hlt =
                  r.2.2[r.1 e]'hlt_r := by
                simpa [hm_eq] using List.getElem_append_left (bs := recOut.2) hlt_r
              dsimp only; rw [hget]; exact ⟨hrg, hle, hwalk⟩
      · -- Expected cost
        let X : ENNReal := (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3
        refine LVComp.seq_expectedCost_le _ _ P_round
          ((14000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + X))
          ((14000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
            (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (3500 * (treeQueryOverhead : ENNReal)) * X)
          hround.1 hround.2 (fun r hr => ?_) |>.trans ?_
        · rw [dif_pos hr.1]
          have hrem_le : r.2.1.length ≤ fuel := by omega
          have hih := ih r.2.1 hr.1 hrem_le
          have hrem_half : 2 * r.2.1.length ≤ U.length := hr.2.2.1
          by_cases hm0 : r.2.1.length = 0
          · have hrem_nil : r.2.1 = [] := List.eq_nil_of_length_eq_zero hm0
            have hnil_spec : ∀ (L : List (Fin G.M)) (hL : SimpleEdgeList G L), L = [] →
                LVComp.expectedCost (storedCertificateLoopReference G fuel L hL) = 0 ∧
                LVComp.AlwaysCorrect (storedCertificateLoopReference G fuel L hL) (fun recOut => recOut.2.length = 0) := by
              rintro L hL rfl
              cases fuel with
              | zero =>
                exact ⟨by simp [storedCertificateLoopReference, LVComp.ofComp_expectedCost, storedLoopBaseAux],
                  LVComp.ofComp_alwaysCorrect _ _ (by rfl)⟩
              | succ f' =>
                unfold storedCertificateLoopReference
                have hnot : ¬ 32 * G.t < ([] : List (Fin G.M)).length := by simp
                rw [dif_neg hnot]
                exact ⟨by simp [LVComp.ofComp_expectedCost, storedLoopBaseAux],
                  LVComp.ofComp_alwaysCorrect _ _ (by rfl)⟩
            obtain ⟨hih_c, hih_0⟩ := hnil_spec r.2.1 hr.1 hrem_nil
            refine LVComp.seq_expectedCost_le _ _ (fun recOut => recOut.2.length = 0) 0 0 hih_0 (by rw [hih_c])
              (fun recOut h0 => ?_) |>.trans (by simp)
            rw [LVComp.ofComp_expectedCost]
            simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
            rw [(storedLoopMergeAux_spec r.2.2.length r.1 recOut.1 r.2.1 r.1).2.2, hm0, h0]
            simp
          · have hdrop : Nat.log 2 r.2.1.length + 1 ≤ Nat.log 2 U.length := by
              rcases hlog_drop r.2.1.length hrem_half with h | h
              · omega
              · exact absurd h hm0
            have hrec_len_bd : ∀ recOut : (Fin G.M → ℕ) × List ℝ,
                recOut.2.length ≤ (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t →
                recOut.2.length ≤ 3500 * (G.t * (uParam G.t) ^ 3) := by
              intro recOut hrl
              have hU_sq : U.length ≤ G.t * G.t := hSimple.length_le_sq
              have hpow : G.t + 2 ≤ 2 ^ uParam G.t := Nat.le_pow_clog (by norm_num) (G.t + 2)
              have hU_lt : U.length < 2 ^ (2 * uParam G.t) := by
                have h1 : (G.t + 2) ^ 2 ≤ (2 ^ uParam G.t) ^ 2 := Nat.pow_le_pow_left hpow 2
                rw [← pow_mul, mul_comm (uParam G.t) 2] at h1
                nlinarith
              have hlogU_le : Nat.log 2 U.length ≤ 2 * uParam G.t := by
                have hlt := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hU_lt
                omega
              have h1 : (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t ≤
                  2240 * (G.t * (uParam G.t) ^ 2) := by
                calc (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t
                    ≤ (2 * uParam G.t) * 1120 * G.t * uParam G.t :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
                  _ = 2240 * (G.t * (uParam G.t) ^ 2) := by ring
              have h2 : G.t * (uParam G.t) ^ 2 ≤ G.t * (uParam G.t) ^ 3 :=
                Nat.mul_le_mul_left G.t (Nat.pow_le_pow_right (by omega) (by norm_num))
              have h3 : G.t ≤ G.t * (uParam G.t) ^ 3 :=
                Nat.le_mul_of_pos_right G.t (by positivity)
              omega
            refine LVComp.seq_expectedCost_le _ _
              (fun recOut => recOut.2.length ≤ (Nat.log 2 r.2.1.length + 1) * 1120 * G.t * uParam G.t + 32 * G.t)
              ((28000010 * (treeQueryOverhead : ENNReal)) * (r.2.1.length : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 r.2.1.length + 1 : ℕ) : ENNReal) * X))
              ((treeQueryOverhead : ENNReal) * (U.length : ENNReal) + (3500 * (treeQueryOverhead : ENNReal)) * X)
              (fun c hc => (hih.1 c hc).1) (by simpa only [X, mul_assoc] using hih.2) (fun recOut hrl => ?_) |>.trans ?_
            · rw [LVComp.ofComp_expectedCost]
              simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
              have hmrg_c := (storedLoopMergeAux_spec r.2.2.length r.1 recOut.1 r.2.1 r.1).2.2
              change (storedLoopMergeAux r.2.2.length r.1 recOut.1 r.2.1 r.1).cost=2*r.2.1.length at hmrg_c
              have hrl' := hrec_len_bd recOut hrl
              have hnat : (storedLoopMergeAux r.2.2.length r.1 recOut.1 r.2.1 r.1).cost + recOut.2.length ≤
                  U.length + 3500 * (G.t * (uParam G.t) ^ 3) := by omega
              dsimp only [X]
              apply le_trans (show _ ≤ (U.length : ENNReal) + 3500 * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) by exact_mod_cast hnat)
              convert storedRoundQueryOverhead ((U.length : ENNReal) + 3500 * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3)) using 1 <;> ring
            · have h2r : (28000010 * (treeQueryOverhead : ENNReal)) * (r.2.1.length : ENNReal) ≤ (14000005 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) := by
                have hnat : 28000010 * r.2.1.length ≤ 14000005 * U.length := by omega
                have hb : (28000010 : ENNReal) * (r.2.1.length : ENNReal) ≤ 14000005 * (U.length : ENNReal) := by exact_mod_cast hnat
                simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hb zero_le
              have hlog_enn : ((Nat.log 2 r.2.1.length + 1 : ℕ) : ENNReal) ≤ ((Nat.log 2 U.length : ℕ) : ENNReal) := by
                exact_mod_cast hdrop
              calc ((28000010 * (treeQueryOverhead : ENNReal)) * (r.2.1.length : ENNReal) +
                      (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 r.2.1.length + 1 : ℕ) : ENNReal) * X)) +
                    ((treeQueryOverhead : ENNReal) * (U.length : ENNReal) + (3500 * (treeQueryOverhead : ENNReal)) * X)
                  ≤ ((14000005 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) + (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X)) +
                    ((treeQueryOverhead : ENNReal) * (U.length : ENNReal) + (3500 * (treeQueryOverhead : ENNReal)) * X) :=
                    add_le_add (add_le_add h2r (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hlog_enn zero_le) zero_le)) le_rfl
                _ = (14000006 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                      (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (3500 * (treeQueryOverhead : ENNReal)) * X := by ring
                _ ≤ (14000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                      (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (3500 * (treeQueryOverhead : ENNReal)) * X :=
                    add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le) le_rfl) le_rfl
        · calc (14000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + X) +
                ((14000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                  (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (3500 * (treeQueryOverhead : ENNReal)) * X)
              = (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (14003500 * (treeQueryOverhead : ENNReal)) * X := by ring
            _ ≤ (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length : ℕ) : ENNReal) * X) + (14005000 * (treeQueryOverhead : ENNReal)) * X :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
            _ = (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) +
                (14005000 * (treeQueryOverhead : ENNReal)) * (((Nat.log 2 U.length + 1 : ℕ) : ENNReal) * (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
                dsimp only [X]; push_cast; ring
    · -- Base case: `U.length ≤ 32 * G.t`
      rw [dif_neg hU]
      have hU_le : U.length ≤ 32 * G.t := Nat.le_of_not_lt hU
      have hba := storedLoopBaseAux_spec G U (fun _ => 0) [] hSimple.nodup
      refine ⟨LVComp.ofComp_alwaysCorrect _ _ ⟨?_, fun e heU => ?_⟩, ?_⟩
      · rw [hba.1]; simp; omega
      · obtain ⟨hlt, hget⟩ := hba.2.2.2.1 e heU
        refine ⟨hlt, ?_⟩
        dsimp only
        rw [hget]
        refine ⟨⟨e, rfl⟩, le_refl _, ⟨.cons e (Or.inl ⟨rfl, rfl⟩) (.nil _), ?_⟩⟩
        simp only [PivotGraph.Walk.len, add_zero]
        have hP1 := certP_ge_one G
        have ha := G.a_pos e
        nlinarith
      · rw [LVComp.ofComp_expectedCost, hba.2.2.2.2]
        calc ((2 * U.length : ℕ) : ENNReal) = 2 * (U.length : ENNReal) := by push_cast; ring
          _ ≤ (28000010 * (treeQueryOverhead : ENNReal)) * (U.length : ENNReal) := mul_le_mul_of_nonneg_right (calc (2 : ENNReal) ≤ 28000010 := by norm_num
            _ ≤ _ := storedRoundQueryOverhead 28000010 |>.trans_eq (mul_comm _ _)) zero_le
          _ ≤ _ := le_self_add


/-- Each actual accepted round supplies its remaining-list invariant without a runtime test. -/
noncomputable def runStoredCertificateLoop (G : PivotGraph) :
    ℕ → (U : List (Fin G.M)) → SimpleEdgeList G U → LVComp ((Fin G.M→ℕ)×List ℝ)
  | 0,U,_ => LVComp.ofComp (storedLoopBaseAux G U (fun _=>0) [])
  | fuel+1,U,simple =>
    if large : 32*G.t<U.length then
      LVComp.seqWith (storedCertRound G U simple large) fun outcome supported =>
        let round := outcome.val
        have remainingSimple : SimpleEdgeList G round.2.1 :=
          ((storedCertRound_spec G U simple large).1 outcome supported).1
        LVComp.seq (runStoredCertificateLoop G fuel round.2.1 remainingSimple) fun recursive =>
          LVComp.ofComp (
            Comp.bind (storedLoopMergeAux round.2.2.length round.1 recursive.1 round.2.1 round.1) fun merged =>
            Comp.bind (Comp.emitN .arrayWrite recursive.2.length (round.2.2++recursive.2)) fun records =>
              Comp.pure (merged,records))
    else LVComp.ofComp (storedLoopBaseAux G U (fun _=>0) [])

private theorem runStoredCertificateLoop_eq_proofReference (G : PivotGraph) :
    ∀fuel U simple,runStoredCertificateLoop G fuel U simple=storedCertificateLoopReference G fuel U simple := by
  intro fuel
  induction fuel with
  | zero => intro U simple;rfl
  | succ fuel ih =>
    intro U simple
    rw [runStoredCertificateLoop,storedCertificateLoopReference]
    by_cases large : 32*G.t<U.length
    · rw [dif_pos large,dif_pos large]
      apply LVComp.seqWith_eq_seq
      intro outcome supported
      have remainingSimple : SimpleEdgeList G outcome.val.2.1 :=
        ((storedCertRound_spec G U simple large).1 outcome supported).1
      rw [dif_pos remainingSimple]
      dsimp only
      rw [ih]
      all_goals rfl
    · rw [dif_neg large,dif_neg large]
      all_goals rfl

/-- Correctness and expected work follow from accepted-round soundness,
halving, and the proved round cost, irrespective of estimator MST ties. -/
theorem runStoredCertificateLoop_spec (G : PivotGraph) :
    ∀ (fuel : ℕ) (U : List (Fin G.M)) (simple : SimpleEdgeList G U),
      U.length≤fuel →
      LVComp.AlwaysCorrect (runStoredCertificateLoop G fuel U simple) (fun out =>
        out.2.length≤(Nat.log 2 U.length+1)*1120*G.t*uParam G.t+32*G.t ∧
        ∀e∈U,∃hlt : out.1 e<out.2.length,
          let lam :=out.2[out.1 e]'hlt
          lam∈Set.range G.a ∧lam≤G.a e ∧
            ∃p : G.Walk (G.u e) (G.v e),p.len≤certP G*lam) ∧
      LVComp.expectedCost (runStoredCertificateLoop G fuel U simple)≤
        (28000010*(treeQueryOverhead : ENNReal))*(U.length : ENNReal)+
        (14005000*(treeQueryOverhead : ENNReal))*(((Nat.log 2 U.length+1 : ℕ) : ENNReal)*
          (G.t : ENNReal)*(uParam G.t : ENNReal)^3) := by
  intro fuel U simple bound
  rw [runStoredCertificateLoop_eq_proofReference]
  exact storedCertificateLoopReference_spec G fuel U simple bound

end SSSP.Routing
