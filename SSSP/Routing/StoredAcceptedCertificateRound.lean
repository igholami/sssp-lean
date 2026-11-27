import SSSP.Routing.StoredRoundSampleFacts
import SSSP.Routing.SampleEstimator

/-! Actual sampled-record certificate trials and accepted rounds. The proof is
the paper's bad-edge expectation, estimator Markov inequality and Wald bound;
no equality of random estimator outputs is required. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

/-- Helper: raw trial of one round of Algorithm 4 returning `Option ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ)`.
Accepts iff `2 * remaining.length ≤ U.length`. -/
noncomputable def storedCertRoundRaw (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    LVComp (Option ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ)) :=
  have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
  let Q : List (Fin G.t × Fin G.t) := U.map fun e => (G.u e, G.v e)
  have hQ : ∀ p ∈ Q, p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    exact G.loopless e
  LVComp.seq (sampleStoredRecords G U (16 * G.t) (by omega)) fun S =>
  LVComp.seq (estimateStoredSample ht S hSimple Q hQ) fun out =>
    let out' : EstimateOutput U.length :=
      { table := out.table
        ans := fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩ }
    LVComp.ofComp (
      Comp.bind (storedRoundQualify G U out') fun res =>
      Comp.bind (Comp.emit .wordCmp (decide (2 * res.2.1.length ≤ U.length))) fun ok =>
        if ok then Comp.pure (some res) else Comp.pure none)

/-- Soundness of every accepted outcome of `storedCertRoundRaw`: lifts `SubWalk`s in `S` to `PivotGraph.Walk G`. -/
theorem storedCertRoundRaw_sound (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    ∀ c ∈ (storedCertRoundRaw G U hSimple hU).support,
      ∀ res, c.val = some res →
        SimpleEdgeList G res.2.1 ∧
        (∀ e ∈ res.2.1, e ∈ U) ∧
        2 * res.2.1.length ≤ U.length ∧
        res.2.2.length ≤ 1120 * G.t * uParam G.t ∧
        (∀ e ∈ U, e ∈ res.2.1 ∨
          ∃ hlt : res.1 e < res.2.2.length,
            let lam := res.2.2[res.1 e]'hlt
            lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧
            ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam) := by
  have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
  let Q : List (Fin G.t × Fin G.t) := U.map fun e => (G.u e, G.v e)
  have hQ : ∀ p ∈ Q, p.1 ≠ p.2 := by
    intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact G.loopless e
  intro c hc res hval
  unfold storedCertRoundRaw at hc
  rw [storedRoundMemSupportSeq] at hc
  obtain ⟨cS, hcS, c1, hc1, rfl⟩ := hc
  rw [storedRoundMemSupportSeq] at hc1
  obtain ⟨cOut, hcOut, c2, hc2, rfl⟩ := hc1
  rw [storedRoundMemSupportOfComp] at hc2; subst hc2
  have hS := (storedRoundSampleRecords_spec G U hSimple (16 * G.t) (by omega) (by omega)).1 cS hcS
  have hEst := (estimateStoredSample_spec_linear ht cS.val hSimple (by omega) Q hQ).1 cOut hcOut
  let out' : EstimateOutput U.length :=
    { table := cOut.val.table
      ans := fun i => cOut.val.ans ⟨i.val, by simpa [Q] using i.isLt⟩ }
  have hqual := storedRoundQualify_spec G U hSimple out' hEst.1
  simp only [Comp.bind_val', Comp.emit_val] at hval
  change (if decide (2 * (storedRoundQualify G U out').val.2.1.length ≤ U.length) = true
      then Comp.pure (some (storedRoundQualify G U out').val) else Comp.pure none).val = some res at hval
  by_cases hok : 2 * (storedRoundQualify G U out').val.2.1.length ≤ U.length
  · simp only [decide_eq_true hok, ↓reduceIte, Comp.pure_val, Option.some.injEq] at hval
    subst hval
    refine ⟨hSimple.of_nodup_subset hqual.1 hqual.2.1, hqual.2.1, hok, hqual.2.2.1.trans hEst.1, ?_⟩
    intro e heU
    obtain ⟨idxU, hidxU, rfl⟩ := List.getElem_of_mem heU
    rcases hqual.2.2.2.1 ⟨idxU, hidxU⟩ with hrem | ⟨idx, hans_eq, hlt, hrange, hle, hfeas⟩
    · exact Or.inl hrem
    · right
      refine ⟨hlt, hrange, hle, ?_⟩
      have hiQ : idxU < Q.length := by simpa [Q] using hidxU
      have hEst_i := hEst.2 ⟨idxU, hiQ⟩
      have hQget : Q[idxU]'hiQ = (G.u (U[idxU]'hidxU), G.v (U[idxU]'hidxU)) := by simp [Q]
      have hans_cOut : cOut.val.ans ⟨idxU, hiQ⟩ = some idx := hans_eq
      have hreach : SubReachable (cS.val.paperGraph hSimple).E (G.u (U[idxU]'hidxU)) (G.v (U[idxU]'hidxU)) := by
        by_contra hnr
        have hnone : cOut.val.ans ⟨idxU, hiQ⟩ = none := by
          rw [hEst_i.1, hQget]; exact hnr
        rw [hnone] at hans_cOut; cases hans_cOut
      have hdist_le : dSub (cS.val.paperGraph hSimple).E (cS.val.paperGraph hSimple).w (G.u (U[idxU]'hidxU)) (G.v (U[idxU]'hidxU)) ≤
          ((cOut.val.table[idx.val]'idx.isLt : ℝ) : WithTop ℝ) := by
        have h2 := (hEst_i.2 idx hans_cOut).2
        simpa [hQget] using h2
      have hw_nn : ∀ e' ∈ (cS.val.paperGraph hSimple).E, 0 ≤ (cS.val.paperGraph hSimple).w e' := fun e' he' => ((cS.val.paperGraph hSimple).w_pos e' he').le
      obtain ⟨d, hd_eq, _, ⟨sw, hsw_len⟩, _⟩ := dSub_eq_coe_of_reachable hw_nn hreach
      rw [hd_eq, WithTop.coe_le_coe] at hdist_le
      obtain ⟨pw, hpw_len⟩ := storedRoundSubWalkToPivotWalk hSimple hS.1 sw
      refine ⟨pw, ?_⟩
      have actualLen : pw.len=d :=
        hpw_len.trans ((congrArg (fun w =>sw.len w) hS.2.2.symm).trans hsw_len)
      rw [actualLen]
      exact hdist_le.trans hfeas
  · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte, Comp.pure_val] at hval
    cases hval

/-- Key probability lower bound: `successProb (storedCertRoundRaw G U hSimple hU) ≥ 1 / 2`!
Follows from Lemma 6.3 (`lem:bad`) and Markov's inequality on Lemma 6.7 (`lem:estimate`). -/
theorem storedCertRoundRaw_successProb_ge_half (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    (1 : ENNReal) / 2 ≤ LVComp.successProb (storedCertRoundRaw G U hSimple hU) := by
  have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
  let U_E : Finset (Sym2 (Fin G.t)) := (U.map fun e => s(G.u e, G.v e)).toFinset
  have hU_card : U_E.card = U.length := by
    rw [List.toFinset_card_of_nodup hSimple, List.length_map]
  have hU_loopless : ∀ e ∈ U_E, ¬ e.IsDiag := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    simpa [Sym2.mk_isDiag_iff] using G.loopless e
  let wU := storedRoundSimpleEdgeWeight G U
  have hwU_nn : ∀ e ∈ U_E, 0 ≤ wU e := fun e _ => (storedRoundSimpleEdgeWeight_pos G U e).le
  let Q : List (Fin G.t × Fin G.t) := U.map fun e => (G.u e, G.v e)
  have hQ : ∀ p ∈ Q, p.1 ≠ p.2 := by
    intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact G.loopless e
  -- Helper: expected value of a function on `valPMF (seq ...)`
  have hbind_sum : ∀ {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ENNReal),
      (∑' b : β, (p.bind q) b * f b) = ∑' a : α, p a * ∑' b : β, q a b * f b := by
    intro α β p q f
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    congr 1; funext a
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  -- Conditional on any valid sample `S` (`(S.paperGraph hSimple).E ⊆ U_E`, `(S.paperGraph hSimple).E.card = 16 * G.t`, `(S.paperGraph hSimple).w = wU`),
  -- bound `Pr[storedCertRoundRaw fails | S]` via Markov on `rem.length ≤ badCount + overCount`!
  let failInd : Option ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ) → ENNReal :=
    fun o => if o.isNone then 1 else 0
  have hfail_eq : LVComp.failProb (storedCertRoundRaw G U hSimple hU) =
      ∑' c, storedCertRoundRaw G U hSimple hU c * failInd c.val := by
    unfold LVComp.failProb failInd
    refine tsum_congr fun c => by cases c.val <;> simp
  -- For any valid sample `S` and output `out` in support of `estimateSample`, count bad + overestimated edges
  have hcond_rem : ∀ (S : StoredSampleRecords G U (16 * G.t)),
      (S.paperGraph hSimple).E ⊆ U_E → (S.paperGraph hSimple).E.card = 16 * G.t → (S.paperGraph hSimple).w = wU →
      (∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut *
        (if 2 * (storedRoundQualify G U ⟨cOut.val.table, fun i => cOut.val.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩).val.2.1.length ≤ U.length
         then (0 : ENNReal) else (U.length : ENNReal))) ≤
      2 * ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal) + (U.length : ENNReal) / 4 := by
    intro S hSE hScard hSw
    have hEst := estimateStoredSample_spec_linear ht S hSimple (by omega) Q hQ
    -- For each `i : Fin U.length`, indicator of `i` being good and overestimated
    let overI : Fin U.length → EstimateOutput Q.length → ENNReal := fun i out =>
      if s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU (S.paperGraph hSimple).E ∧
         certP G * G.a (U[i.val]'i.isLt) < out.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩
      then 1 else 0
    -- Pointwise bound on support: `if 2 * rem.length > U.length then U.length ≤ 2 * rem.length ≤ 2 * (bad + over)`
    have hpt : ∀ cOut ∈ (estimateStoredSample ht S hSimple Q hQ).support,
        (if 2 * (storedRoundQualify G U ⟨cOut.val.table, fun i => cOut.val.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩).val.2.1.length ≤ U.length
         then (0 : ENNReal) else (U.length : ENNReal)) ≤
        2 * (((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal) + ∑ i : Fin U.length, overI i cOut.val) := by
      intro cOut hcOut
      let out' : EstimateOutput U.length :=
        ⟨cOut.val.table, fun i => cOut.val.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩
      set rem := (storedRoundQualify G U out').val.2.1
      by_cases hok : 2 * rem.length ≤ U.length
      · rw [if_pos hok]; exact zero_le
      · rw [if_neg hok]
        have hEst_c := hEst.1 cOut hcOut
        have hqual := storedRoundQualify_spec G U hSimple out' hEst_c.1
        have hrem_card : rem.length ≤ (badEdges U_E wU (S.paperGraph hSimple).E).card +
            (Finset.univ.filter fun i : Fin U.length =>
              s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU (S.paperGraph hSimple).E ∧
              certP G * G.a (U[i.val]'i.isLt) < cOut.val.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩).card := by
          -- Map each `e ∈ rem` to its unique index `i : Fin U.length`, which is either in `badEdges` or `over`!
          let idxRem : Finset (Fin U.length) := Finset.univ.filter fun i => U[i.val]'i.isLt ∈ rem
          have hlen_eq : rem.length = idxRem.card := by
            rw [← List.toFinset_card_of_nodup hqual.1]
            symm
            refine Finset.card_bij (fun i _ => U[i.val]'i.isLt) ?_ ?_ ?_
            · intro i hi; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
            · intro i1 _ i2 _ heq
              have hnd := hSimple.nodup
              rw [List.nodup_iff_injective_getElem] at hnd
              exact hnd heq
            · intro e he
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hqual.2.1 e (List.mem_toFinset.mp he))
              exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp he⟩, rfl⟩
          let badIdx : Finset (Fin U.length) :=
            Finset.univ.filter fun i => s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∈ badEdges U_E wU (S.paperGraph hSimple).E
          let overIdx : Finset (Fin U.length) :=
            Finset.univ.filter fun i =>
              s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU (S.paperGraph hSimple).E ∧
              certP G * G.a (U[i.val]'i.isLt) < cOut.val.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩
          have hsub_u : idxRem ⊆ badIdx ∪ overIdx := by
            intro i hi
            have he_rem : U[i.val]'i.isLt ∈ rem := (Finset.mem_filter.mp hi).2
            by_cases hbad : s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∈ badEdges U_E wU (S.paperGraph hSimple).E
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
            · apply Finset.mem_union_right
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad, ?_⟩
              rcases hqual.2.2.2.2.1 i he_rem with hnone | hlt
              · -- Contradiction: not bad implies reachable in `(S.paperGraph hSimple).E`, so `ans i ≠ none`!
                exfalso
                have heUE : s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∈ U_E :=
                  List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem i.isLt))
                have hnotBad : ¬ IsBadEdge wU (S.paperGraph hSimple).E s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) := by
                  intro hb; exact hbad (Finset.mem_filter.mpr ⟨heUE, hb⟩)
                rw [isBadEdge_mk (fun e' he' => hwU_nn e' (hSE he'))] at hnotBad
                push Not at hnotBad
                have hreach : SubReachable (S.paperGraph hSimple).E (G.u (U[i.val]'i.isLt)) (G.v (U[i.val]'i.isLt)) := by
                  by_contra hnr
                  rw [(dSub_eq_top_iff (S.paperGraph hSimple).E wU _ _).mpr hnr] at hnotBad
                  exact WithTop.coe_ne_top (top_le_iff.mp hnotBad)
                have hEst_i := hEst_c.2 ⟨i.val, by simpa [Q] using i.isLt⟩
                have hQget : Q[i.val]'(by simpa [Q] using i.isLt) = (G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) := by
                  simp [Q]
                have hnr' : ¬ SubReachable (S.paperGraph hSimple).E (G.u (U[i.val]'i.isLt)) (G.v (U[i.val]'i.isLt)) := by
                  have h1 := hEst_i.1.mp hnone
                  simpa [hQget] using h1
                exact hnr' hreach
              · have hbd_eq : out'.boundOf i = cOut.val.boundOf ⟨i.val, by simp [Q]⟩ := by
                  unfold EstimateOutput.boundOf
                  dsimp only [out']
                  cases cOut.val.ans ⟨i.val, by simp [Q]⟩ <;> rfl
                rw [← hbd_eq]; exact hlt
          have hbad_le : badIdx.card ≤ (badEdges U_E wU (S.paperGraph hSimple).E).card := by
            have hinj : Set.InjOn (fun i : Fin U.length => s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt))) badIdx := by
              intro i1 _ i2 _ heq
              have hnd : (U.map fun e => s(G.u e, G.v e)).Nodup := hSimple
              rw [List.nodup_iff_injective_getElem] at hnd
              have h1 := hnd (a₁ := ⟨i1.val, by simpa using i1.isLt⟩) (a₂ := ⟨i2.val, by simpa using i2.isLt⟩)
                (by simpa using heq)
              exact Fin.ext (by simpa using congrArg Fin.val h1)
            calc badIdx.card = (badIdx.image fun i : Fin U.length => s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt))).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (badEdges U_E wU (S.paperGraph hSimple).E).card := Finset.card_le_card fun x hx => by
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
                  exact (Finset.mem_filter.mp hi).2
          calc rem.length = idxRem.card := hlen_eq
            _ ≤ (badIdx ∪ overIdx).card := Finset.card_le_card hsub_u
            _ ≤ badIdx.card + overIdx.card := Finset.card_union_le _ _
            _ ≤ (badEdges U_E wU (S.paperGraph hSimple).E).card + overIdx.card := Nat.add_le_add_right hbad_le _
        have hsum_over : (∑ i : Fin U.length, overI i cOut.val) =
            ((Finset.univ.filter fun i : Fin U.length =>
              s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU (S.paperGraph hSimple).E ∧
              certP G * G.a (U[i.val]'i.isLt) < cOut.val.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩).card : ENNReal) := by
          dsimp only [overI]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_over]
        have hnat : U.length ≤ 2 * ((badEdges U_E wU (S.paperGraph hSimple).E).card +
            (Finset.univ.filter fun i : Fin U.length =>
              s(G.u (U[i.val]'i.isLt), G.v (U[i.val]'i.isLt)) ∉ badEdges U_E wU (S.paperGraph hSimple).E ∧
              certP G * G.a (U[i.val]'i.isLt) < cOut.val.boundOf ⟨i.val, by simpa [Q] using i.isLt⟩).card) := by omega
        exact_mod_cast hnat
    -- Markov bound on each `overI i`: `E[overI i | S] ≤ 1 / 8`!
    have hover_le : ∀ i : Fin U.length,
        (∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val) ≤ (1 : ENNReal) / 8 := by
      intro i
      set e := U[i.val]'i.isLt
      by_cases hbad : s(G.u e, G.v e) ∈ badEdges U_E wU (S.paperGraph hSimple).E
      · have hz : ∀ cOut : Comp (EstimateOutput Q.length), overI i cOut.val = 0 :=
          fun _ => by dsimp only [overI]; simp [e, hbad]
        simp [hz]
      · have heUE : s(G.u e, G.v e) ∈ U_E :=
          List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem i.isLt))
        have hnotBad : ¬ IsBadEdge wU (S.paperGraph hSimple).E s(G.u e, G.v e) :=
          fun hb => hbad (Finset.mem_filter.mpr ⟨heUE, hb⟩)
        rw [isBadEdge_mk (fun e' he' => hwU_nn e' (hSE he'))] at hnotBad
        push Not at hnotBad
        have hwe : wU s(G.u e, G.v e) = G.a e := storedRoundSimpleEdgeWeight_eq hSimple (List.getElem_mem i.isLt)
        rw [hwe] at hnotBad
        have hreach : SubReachable (S.paperGraph hSimple).E (G.u e) (G.v e) := by
          by_contra hnr
          rw [(dSub_eq_top_iff (S.paperGraph hSimple).E wU _ _).mpr hnr] at hnotBad
          exact WithTop.coe_ne_top (top_le_iff.mp hnotBad)
        obtain ⟨dS, hdS_eq, _, _, _⟩ := dSub_eq_coe_of_reachable (fun e' he' => hwU_nn e' (hSE he')) hreach
        rw [hdS_eq, ← WithTop.coe_mul, WithTop.coe_le_coe] at hnotBad
        have hiQ : i.val < Q.length := by simpa [Q] using i.isLt
        have hQget : Q[i.val]'hiQ = (G.u e, G.v e) := by simp [Q, e]
        have hdS_S : dSub (S.paperGraph hSimple).E (S.paperGraph hSimple).w (Q[i.val]'hiQ).1 (Q[i.val]'hiQ).2 = (dS : WithTop ℝ) := by
          rw [hQget, hSw]; exact hdS_eq
        have hEbound := hEst.2.1 ⟨i.val, hiQ⟩ dS hdS_S
        have hPa_pos : 0 < certP G * G.a e := mul_pos (certP_pos G) (G.a_pos e)
        have hmarkov : ENNReal.ofReal (certP G * G.a e) *
            (∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val) ≤
            ENNReal.ofReal (certP G * G.a e) * ((1 : ENNReal) / 8) := by
          have h1 : ENNReal.ofReal (certP G * G.a e) *
              (∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val) ≤
              ∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * ENNReal.ofReal (cOut.val.boundOf ⟨i.val, hiQ⟩) := by
            rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun cOut => ?_
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            dsimp only [overI]
            by_cases hlt : certP G * G.a e < cOut.val.boundOf ⟨i.val, hiQ⟩
            · rw [if_pos ⟨hbad, hlt⟩, mul_one]
              exact ENNReal.ofReal_le_ofReal hlt.le
            · rw [if_neg (fun h => hlt h.2), mul_zero]; exact zero_le
          have h2 : 256 * (uParam G.t : ℝ) ^ 2 * dS ≤ certP G * G.a e / 8 := by
            have hP := certP_ge_bound G
            have ha := G.a_pos e
            have hu_nn : (0 : ℝ) ≤ 256 * (uParam G.t : ℝ) ^ 2 :=
              mul_nonneg (by norm_num) (sq_nonneg _)
            have hstep1 : 256 * (uParam G.t : ℝ) ^ 2 * dS ≤
                256 * (uParam G.t : ℝ) ^ 2 * ((g G.t : ℝ) * G.a e) :=
              mul_le_mul_of_nonneg_left hnotBad hu_nn
            have hstep2 : 256 * (uParam G.t : ℝ) ^ 2 * ((g G.t : ℝ) * G.a e) ≤ certP G * G.a e / 8 := by
              have hmul := mul_le_mul_of_nonneg_right hP ha.le
              linarith
            exact hstep1.trans hstep2
          have h3 : ENNReal.ofReal (certP G * G.a e / 8) =
              ENNReal.ofReal (certP G * G.a e) * ((1 : ENNReal) / 8) := by
            rw [div_eq_mul_inv, ENNReal.ofReal_mul hPa_pos.le, one_div,
              ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 8)]
            norm_num
          exact h1.trans (hEbound.trans ((ENNReal.ofReal_le_ofReal h2).trans h3.le))
        have hne0 : ENNReal.ofReal (certP G * G.a e) ≠ 0 :=
          ne_of_gt (ENNReal.ofReal_pos.mpr hPa_pos)
        have hnetop : ENNReal.ofReal (certP G * G.a e) ≠ ⊤ := ENNReal.ofReal_ne_top
        calc ∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val
            = (ENNReal.ofReal (certP G * G.a e))⁻¹ *
                (ENNReal.ofReal (certP G * G.a e) * ∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
          _ ≤ (ENNReal.ofReal (certP G * G.a e))⁻¹ *
                (ENNReal.ofReal (certP G * G.a e) * ((1 : ENNReal) / 8)) :=
              mul_le_mul_of_nonneg_left hmarkov zero_le
          _ = (1 : ENNReal) / 8 := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    calc _ ≤ ∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut *
              (2 * (((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal) + ∑ i : Fin U.length, overI i cOut.val)) := by
            refine ENNReal.tsum_le_tsum fun cOut => ?_
            by_cases h0 : estimateStoredSample ht S hSimple Q hQ cOut = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hpt cOut ((PMF.mem_support_iff _ _).mpr h0)) zero_le
      _ = 2 * ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal) +
            2 * ∑ i : Fin U.length, ∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val := by
            have hexp : ∀ cOut, estimateStoredSample ht S hSimple Q hQ cOut *
                (2 * (((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal) + ∑ i : Fin U.length, overI i cOut.val)) =
                estimateStoredSample ht S hSimple Q hQ cOut * (2 * ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal)) +
                2 * ∑ i : Fin U.length, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val := by
              intro cOut
              rw [mul_add, mul_add, mul_left_comm (estimateStoredSample ht S hSimple Q hQ cOut) 2 (∑ i, _),
                Finset.mul_sum]
            simp_rw [hexp]
            have hswap : (∑' cOut, ∑ i : Fin U.length, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val) =
                ∑ i : Fin U.length, ∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val := by
              calc (∑' cOut, ∑ i : Fin U.length, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val)
                  = ∑' cOut, ∑' i : Fin U.length, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val :=
                    tsum_congr fun _ => (tsum_fintype _).symm
                _ = ∑' i : Fin U.length, ∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val :=
                    ENNReal.tsum_comm
                _ = ∑ i : Fin U.length, ∑' cOut, estimateStoredSample ht S hSimple Q hQ cOut * overI i cOut.val :=
                    tsum_fintype _
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
              ENNReal.tsum_mul_left, hswap]
      _ ≤ 2 * ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal) + 2 * ∑ _i : Fin U.length, ((1 : ENNReal) / 8) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hover_le i) zero_le)
      _ = 2 * ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal) + (U.length : ENNReal) / 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have h28 : (2 : ENNReal) * ((U.length : ENNReal) * ((1 : ENNReal) / 8)) =
                (U.length : ENNReal) / 4 := by
              rw [← mul_assoc, mul_comm (2 : ENNReal) (U.length : ENNReal), mul_assoc,
                div_eq_mul_inv, div_eq_mul_inv, one_mul]
              congr 1
              rw [show (8 : ENNReal) = 2 * 4 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
            rw [h28]
  -- Now average over the uniform sample `S` using Lemma 6.3 (`expected_badEdges_le_ennreal`)!
  have hfail_mul_U : (U.length : ENNReal) * LVComp.failProb (storedCertRoundRaw G U hSimple hU) ≤
      (U.length : ENNReal) / 2 := by
    rw [hfail_eq, ← ENNReal.tsum_mul_left]
    have hmul_eq : (∑' c, (U.length : ENNReal) * (storedCertRoundRaw G U hSimple hU c * failInd c.val)) =
        ∑' c, storedCertRoundRaw G U hSimple hU c * ((U.length : ENNReal) * failInd c.val) :=
      tsum_congr fun c => by ring
    rw [hmul_eq, tsum_valPMF_mul (storedCertRoundRaw G U hSimple hU) (fun o => (U.length : ENNReal) * failInd o)]
    unfold storedCertRoundRaw
    rw [valPMF_seq, hbind_sum]
    have hstep_S : ∀ S ∈ (valPMF (sampleStoredRecords G U (16 * G.t) (by omega))).support,
        (∑' b, valPMF (LVComp.seq (estimateStoredSample ht S hSimple Q hQ) fun out =>
          LVComp.ofComp (Comp.bind (storedRoundQualify G U ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩)
            fun res => Comp.bind (Comp.emit .wordCmp (decide (2 * res.2.1.length ≤ U.length)))
              fun ok => if ok then Comp.pure (some res) else Comp.pure none)) b *
          ((U.length : ENNReal) * failInd b)) ≤
        2 * ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal) + (U.length : ENNReal) / 4 := by
      intro S hS_sup
      unfold valPMF at hS_sup
      rw [LVComp.mem_support_pmfMap_iff] at hS_sup
      obtain ⟨cS, hcS, rfl⟩ := hS_sup
      have hS_sp := (storedRoundSampleRecords_spec G U hSimple (16 * G.t) (by omega) (by omega)).1 cS hcS
      rw [valPMF_seq, hbind_sum]
      have hinner : ∀ out : EstimateOutput Q.length,
          (∑' b, valPMF (LVComp.ofComp (Comp.bind (storedRoundQualify G U ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩)
            fun res => Comp.bind (Comp.emit .wordCmp (decide (2 * res.2.1.length ≤ U.length)))
              fun ok => if ok then Comp.pure (some res) else Comp.pure none)) b *
            ((U.length : ENNReal) * failInd b)) =
          if 2 * (storedRoundQualify G U ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩).val.2.1.length ≤ U.length
          then 0 else (U.length : ENNReal) := by
        intro out
        rw [valPMF_ofComp, tsum_eq_single _ (by intro b hb; rw [PMF.pure_apply, if_neg hb, zero_mul])]
        rw [PMF.pure_apply_self, one_mul]
        simp only [Comp.bind_val', Comp.emit_val]
        by_cases hok : 2 * (storedRoundQualify G U ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩).val.2.1.length ≤ U.length
        · simp [hok, failInd]
        · simp [hok, failInd]
      simp_rw [hinner]
      rw [← tsum_valPMF_mul (estimateStoredSample ht cS.val hSimple Q hQ)]
      exact hcond_rem cS.val hS_sp.1 hS_sp.2.1 hS_sp.2.2
    have hbad_exp :
        (∑' S, valPMF (sampleStoredRecords G U (16 * G.t) (by omega)) S *
          ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal)) ≤ (U.length : ENNReal) / 8 := by
      have hpush := (storedRoundSampleRecords_spec G U hSimple (16 * G.t) (by omega) (by omega)).2.1
      have hre : (∑' S, valPMF (sampleStoredRecords G U (16 * G.t) (by omega)) S *
            ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal)) =
          ∑' E : Finset (Sym2 (Fin G.t)),
            LVComp.pmfMap (fun S : StoredSampleRecords G U (16 * G.t) => (S.paperGraph hSimple).E)
              (valPMF (sampleStoredRecords G U (16 * G.t) (by omega))) E *
            ((badEdges U_E wU E).card : ENNReal) := by
        dsimp only [LVComp.pmfMap]
        rw [hbind_sum]
        refine tsum_congr fun S => ?_
        rw [tsum_eq_single (S.paperGraph hSimple).E (by intro E hE; rw [PMF.pure_apply, if_neg hE, zero_mul]),
          PMF.pure_apply_self, one_mul]
      rw [hre, hpush]
      have hlem := expected_badEdges_le_ennreal U_E hU_loopless wU hwU_nn (by rw [hU_card]; exact hU)
      simpa [hU_card] using hlem
    calc _ ≤ ∑' S, valPMF (sampleStoredRecords G U (16 * G.t) (by omega)) S *
              (2 * ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal) + (U.length : ENNReal) / 4) := by
            refine ENNReal.tsum_le_tsum fun S => ?_
            by_cases h0 : valPMF (sampleStoredRecords G U (16 * G.t) (by omega)) S = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hstep_S S ((PMF.mem_support_iff _ _).mpr h0)) zero_le
      _ = 2 * (∑' S, valPMF (sampleStoredRecords G U (16 * G.t) (by omega)) S *
              ((badEdges U_E wU (S.paperGraph hSimple).E).card : ENNReal)) + (U.length : ENNReal) / 4 := by
            simp_rw [mul_add, mul_left_comm _ (2 : ENNReal)]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ 2 * ((U.length : ENNReal) / 8) + (U.length : ENNReal) / 4 :=
            add_le_add (mul_le_mul_of_nonneg_left hbad_exp zero_le) le_rfl
      _ = (U.length : ENNReal) / 2 := by
            have h28 : (2 : ENNReal) * ((U.length : ENNReal) / 8) = (U.length : ENNReal) / 4 := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
              congr 1
              rw [show (8 : ENNReal) = 2 * 4 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
            rw [h28, div_eq_mul_inv, div_eq_mul_inv, ← mul_add]
            congr 1
            rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hU_ne0 : (U.length : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU_netop : (U.length : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hfail_le : LVComp.failProb (storedCertRoundRaw G U hSimple hU) ≤ (1 : ENNReal) / 2 := by
    have h1 : (U.length : ENNReal) * LVComp.failProb (storedCertRoundRaw G U hSimple hU) ≤
        (U.length : ENNReal) * ((1 : ENNReal) / 2) := by
      simpa [div_eq_mul_inv] using hfail_mul_U
    calc LVComp.failProb (storedCertRoundRaw G U hSimple hU)
        = (U.length : ENNReal)⁻¹ * ((U.length : ENNReal) * LVComp.failProb (storedCertRoundRaw G U hSimple hU)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hU_ne0 hU_netop, one_mul]
      _ ≤ (U.length : ENNReal)⁻¹ * ((U.length : ENNReal) * ((1 : ENNReal) / 2)) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ = (1 : ENNReal) / 2 := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hU_ne0 hU_netop, one_mul]
  have hsum := LVComp.successProb_add_failProb (storedCertRoundRaw G U hSimple hU)
  have hhalf_add : (1 : ENNReal) / 2 + (1 : ENNReal) / 2 = 1 := by
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  by_contra hlt
  push Not at hlt
  have hfail_ne_top : LVComp.failProb (storedCertRoundRaw G U hSimple hU) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) hfail_le
  have hlt1 : LVComp.successProb (storedCertRoundRaw G U hSimple hU) +
      LVComp.failProb (storedCertRoundRaw G U hSimple hU) < (1 : ENNReal) / 2 + (1 : ENNReal) / 2 :=
    ENNReal.add_lt_add_of_lt_of_le hfail_ne_top hlt hfail_le
  rw [hsum, hhalf_add] at hlt1
  exact lt_irrefl 1 hlt1

/-- Expected operation count of a single trial `storedCertRoundRaw`: `O(|U| + t * log^3(t + 2))`. -/
private theorem queryOverhead_enn_ge (x : ENNReal) : x ≤ (treeQueryOverhead : ENNReal) * x := by
  have hk : (1 : ENNReal) ≤ (treeQueryOverhead : ENNReal) := by exact_mod_cast treeQueryOverhead_pos
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hk zero_le

theorem storedCertRoundRaw_expectedCost_le (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    LVComp.expectedCost (storedCertRoundRaw G U hSimple hU) ≤
      (7000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
  have ht : 2 ≤ G.t := hSimple.two_le_t_of_pos (by omega)
  let Q : List (Fin G.t × Fin G.t) := U.map fun e => (G.u e, G.v e)
  have hQ : ∀ p ∈ Q, p.1 ≠ p.2 := by
    intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact G.loopless e
  have hQlen : Q.length = U.length := List.length_map _
  have hS_sp := storedRoundSampleRecords_spec G U hSimple (16 * G.t) (by omega) (by omega)
  unfold storedCertRoundRaw
  refine LVComp.seq_expectedCost_le _ _
    (fun S => (S.paperGraph hSimple).E ⊆ (U.map fun e => s(G.u e, G.v e)).toFinset ∧ (S.paperGraph hSimple).E.card = 16 * G.t ∧ (S.paperGraph hSimple).w = storedRoundSimpleEdgeWeight G U)
    (88 * (U.length : ENNReal))
    ((6900000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3))
    hS_sp.1 hS_sp.2.2 (fun S hS => ?_) |>.trans ?_
  · have hEst := estimateStoredSample_spec_linear ht S hSimple (by omega) Q hQ
    refine LVComp.seq_expectedCost_le _ _
      (fun out => out.table.length ≤ 1120 * G.t * uParam G.t)
      ((6000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3))
      (1035 * (U.length : ENNReal) + 302000 * ((G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3))
      (fun c hc => (hEst.1 c hc).1) (by simpa [hQlen] using estimateStoredSample_cost_linear_sharp ht S hSimple (by omega) Q hQ) (fun out hout => ?_) |>.trans ?_
    · rw [LVComp.ofComp_expectedCost]
      simp only [Comp.bind_cost', Comp.emit_cost]
      let out' : EstimateOutput U.length := ⟨out.table, fun i => out.ans ⟨i.val, by simpa [Q] using i.isLt⟩⟩
      have hqual_c := (storedRoundQualify_spec G U hSimple out' hout).2.2.2.2.2
      change (storedRoundQualify G U out').cost≤_ at hqual_c
      have hif_c : (if (Comp.emit Op.wordCmp (decide (2 * (storedRoundQualify G U out').val.2.1.length ≤ U.length))).val = true
          then Comp.pure (some (storedRoundQualify G U out').val) else Comp.pure none).cost = 0 := by
        split_ifs <;> rfl
      have hnat : (storedRoundQualify G U out').cost + (1 + 0) ≤
          1035 * U.length + 302000 * (G.t * (uParam G.t) ^ 3) := by
        have hU1 : 1 ≤ U.length := by omega
        have h75 : 302000 * G.t * (uParam G.t) ^ 3 = 302000 * (G.t * (uParam G.t) ^ 3) := by ring
        omega
      change (((storedRoundQualify G U out').cost + (1 + (if (Comp.emit Op.wordCmp
          (decide (2 * (storedRoundQualify G U out').val.2.1.length ≤ U.length))).val = true
          then Comp.pure (some (storedRoundQualify G U out').val) else Comp.pure none).cost) : ℕ) : ENNReal) ≤ _
      rw [hif_c]
      exact_mod_cast hnat
    · set A := (U.length : ENNReal)
      set B := (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3
      calc (6000000 * (treeQueryOverhead : ENNReal)) * (A + B) + (1035 * A + 302000 * B)
          ≤ (6000000 * (treeQueryOverhead : ENNReal)) * (A + B) + (treeQueryOverhead : ENNReal) * (1035 * A + 302000 * B) :=
            add_le_add le_rfl (queryOverhead_enn_ge _)
        _ = (6001035 * (treeQueryOverhead : ENNReal)) * A + (6302000 * (treeQueryOverhead : ENNReal)) * B := by ring
        _ ≤ (6900000 * (treeQueryOverhead : ENNReal)) * A + (6900000 * (treeQueryOverhead : ENNReal)) * B :=
            add_le_add (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
              (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
        _ = (6900000 * (treeQueryOverhead : ENNReal)) * (A + B) := by ring
  · set A := (U.length : ENNReal)
    set B := (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3
    calc 88 * A + (6900000 * (treeQueryOverhead : ENNReal)) * (A + B)
        ≤ (treeQueryOverhead : ENNReal) * (88 * A) + (6900000 * (treeQueryOverhead : ENNReal)) * (A + B) :=
          add_le_add (queryOverhead_enn_ge _) le_rfl
      _ = (6900088 * (treeQueryOverhead : ENNReal)) * A + (6900000 * (treeQueryOverhead : ENNReal)) * B := by ring
      _ ≤ (7000000 * (treeQueryOverhead : ENNReal)) * A + (7000000 * (treeQueryOverhead : ENNReal)) * B :=
          add_le_add (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
            (mul_le_mul_of_nonneg_right (by gcongr <;> norm_num) zero_le)
      _ = (7000000 * (treeQueryOverhead : ENNReal)) * (A + B) := by ring

/-- One accepted certificate round via `LVComp.repeatUntil`, guaranteed to halve `U` and succeed
in `≤ (14000000 * (treeQueryOverhead : ENNReal)) * (|U| + t * log^3(t + 2))` expected operations. -/
noncomputable def storedCertRound (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    LVComp ((Fin G.M → ℕ) × List (Fin G.M) × List ℝ) :=
  LVComp.repeatUntil (storedCertRoundRaw G U hSimple hU) (by
    have h := storedCertRoundRaw_successProb_ge_half G U hSimple hU
    exact lt_of_lt_of_le (by norm_num) h)

theorem storedCertRound_spec (G : PivotGraph) (U : List (Fin G.M))
    (hSimple : SimpleEdgeList G U) (hU : 32 * G.t < U.length) :
    LVComp.AlwaysCorrect (storedCertRound G U hSimple hU) (fun res =>
      SimpleEdgeList G res.2.1 ∧
      (∀ e ∈ res.2.1, e ∈ U) ∧
      2 * res.2.1.length ≤ U.length ∧
      res.2.2.length ≤ 1120 * G.t * uParam G.t ∧
      (∀ e ∈ U, e ∈ res.2.1 ∨
        ∃ hlt : res.1 e < res.2.2.length,
          let lam := res.2.2[res.1 e]'hlt
          lam ∈ Set.range G.a ∧ lam ≤ G.a e ∧
          ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ certP G * lam)) ∧
    LVComp.expectedCost (storedCertRound G U hSimple hU) ≤
      (14000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
  refine ⟨LVComp.repeatUntil_alwaysCorrect _ _ _ (storedCertRoundRaw_sound G U hSimple hU), ?_⟩
  have hwald := LVComp.repeatUntil_expectedCost_le (storedCertRoundRaw G U hSimple hU)
    (lt_of_lt_of_le (by norm_num) (storedCertRoundRaw_successProb_ge_half G U hSimple hU))
  have hprob := storedCertRoundRaw_successProb_ge_half G U hSimple hU
  have hcost := storedCertRoundRaw_expectedCost_le G U hSimple hU
  calc LVComp.expectedCost (storedCertRound G U hSimple hU)
      ≤ LVComp.expectedCost (storedCertRoundRaw G U hSimple hU) /
          LVComp.successProb (storedCertRoundRaw G U hSimple hU) := hwald
    _ ≤ ((7000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3)) /
          ((1 : ENNReal) / 2) := ENNReal.div_le_div hcost hprob
    _ = (14000000 * (treeQueryOverhead : ENNReal)) * ((U.length : ENNReal) + (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 3) := by
        rw [div_eq_mul_inv, one_div, inv_inv]; ring


end SSSP.Routing
