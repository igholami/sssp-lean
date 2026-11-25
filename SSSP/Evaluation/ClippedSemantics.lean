import SSSP.Evaluation.SlotCost
import SSSP.Evaluation.VisitNodeSemantics

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem clippedCellLoop_struct_cost_feas {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (sources : List (Fin phys.n × ℝ))
    (aux : EvalAux ONH) (r : Fin ONH.K) (hr : r ∈ ONH.rootOrder)
    (q : ℝ) (hq : 0 < q) (hnu_le : ∀ C, ONH.isInternal C = true → ONH.nu C ≤ q)
    (J : ℕ) (extOffers : Fin J → List (Fin D.N × ℝ))
    (hext_feas : ∀ k : Fin J, ∀ x v, (x, v) ∈ extOffers k →
      targetDist phys sources (D.proj x) ≤ (v : WithTop ℝ))
    (hext_ge : ∀ (k : Fin J), ∀ p ∈ extOffers k, (k.val : ℝ) * q ≤ p.2) :
    ∀ (rem : ℕ) (j : ℕ) (curLo : ℝ) (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH),
      J - j = rem →
      curLo = (j : ℝ) * q →
      StructInv ONH cuts st (fun _ => False) →
      GhostInv ONH st ghost (fun _ => False) →
      CleanBefore st r curLo →
      (∀ w cPt, ONH.forest.IsAncestor r w → ghost.clipPt w = some cPt → cPt ≤ curLo) →
      (∀ sl ex ps, st.status r = .live sl ex ps → (ghost.clipPt r).getD sl = curLo) →
      FeasInv ONH sources st →
      let stF := (clippedCellLoop aux r q J extOffers j curLo st).val
      ∃ (cuts' : Finset ℕ) (ghost' : GhostState ONH),
        FeasInv ONH sources stF ∧
        StructInv ONH cuts' stF (fun _ => False) ∧
        GhostInv ONH stF ghost' (fun _ => False) ∧
        (∀ y, stF.tent y ≤ st.tent y) ∧
        (∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → stF.emitted y = (d : WithTop ℝ)) ∧
        ((clippedCellLoop aux r q J extOffers j curLo st).cost : ℝ) + evalPot ONH stF ghost' (fun _ => False) ≤
          evalPot ONH st ghost (fun _ => False) +
          5020 * (rem : ℝ) +
          5010 * ∑ k ∈ Finset.univ.filter (fun k : Fin J => j ≤ k.val), ((extOffers k).length : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro j curLo cuts st ghost hrem _ hinv hg _ _ _ hf
    have hj : ¬ j < J := by omega
    rw [clippedCellLoop]
    simp only [hj, ↓reduceDIte, Comp.pure_val, Comp.pure_cost, Nat.cast_zero, mul_zero, add_zero]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin J => j ≤ k.val), ((extOffers k).length : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact ⟨cuts, ghost, hf, hinv, hg, fun _ => le_refl _, fun _ _ h => h, by linarith⟩
  | succ rem ih =>
    intro j curLo cuts st ghost hrem hcurLo hinv hg hclean hclip hlive hf
    have hj : j < J := by omega
    rw [clippedCellLoop]
    simp only [hj, ↓reduceDIte, Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost]
    have hpe := postExtOffers_spec (extOffers ⟨j, hj⟩) cuts st (fun _ => False) hinv
    have hpeg := postExtOffers_ghost_pot (extOffers ⟨j, hj⟩) cuts st ghost (fun _ => False) hinv hg
    have hf1 := postExtOffers_feas (extOffers ⟨j, hj⟩) cuts st (fun _ => False) hinv hf (hext_feas ⟨j, hj⟩)
    set st1 := (postExtOffers (extOffers ⟨j, hj⟩) st).val
    have hclean1 : CleanBefore st1 r curLo := by
      intro x hact
      have hact0 : ActiveUnder st r x := ⟨hact.1, fun w hw1 hw2 => by rw [← hpe.2.2.1]; exact hact.2 w hw1 hw2⟩
      exact hpe.2.2.2.2.2.1 x curLo (hclean x hact0) (fun v hv => by
        rw [hcurLo]; exact hext_ge ⟨j, hj⟩ (x, v) hv)
    set nextLo := curLo + q
    have hlt : curLo < nextLo := by dsimp only [nextLo]; linarith
    let env : ClipEnv ONH :=
      { cell := some (curLo, nextLo)
        nu_le_cell := fun lo hi hcell C hCI => by
          cases Option.some.inj hcell
          have := hnu_le C hCI
          dsimp only [nextLo]; linarith }
    have hw_j : ValidWindow env nextLo ⊤ none :=
      ⟨Or.inr (Or.inr ⟨curLo, rfl⟩),
       fun lo hi hcell => by cases Option.some.inj hcell; exact le_refl _,
       fun _ h => by cases h⟩
    have hpost := (visitNode_struct_cost aux env (ONH.K - ONH.forest.depth r) r curLo nextLo ⊤ none
      cuts st1 ghost (fun _ => False) (le_refl _) hlt hpe.1 hpeg.1 (fun h => h)
      (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
      (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
      (fun _ _ _ h => h)
      (fun w cPt hrw hwc lo hi hcell => by cases Option.some.inj hcell; exact hclip w cPt hrw hwc)
      hclean1 hw_j
      (fun sl ex ps hs => ⟨trivial, hlive sl ex ps (hpe.2.2.1 ▸ hs), le_top⟩)
      (fun hu => hpe.1.root_unopened_exact r hr hu)).ex
    have hf2 := visitNode_feas sources aux env (ONH.K - ONH.forest.depth r) r curLo nextLo ⊤ none
      cuts st1 ghost (fun _ => False) (le_refl _) hlt hpe.1 hpeg.1 (fun h => h)
      (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
      (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
      (fun _ _ _ h => h)
      (fun w cPt hrw hwc lo hi hcell => by cases Option.some.inj hcell; exact hclip w cPt hrw hwc)
      hclean1 hw_j (fun sl ex ps hs => ⟨trivial, hlive sl ex ps (hpe.2.2.1 ▸ hs), le_top⟩)
      (fun hu => hpe.1.root_unopened_exact r hr hu) hf1
    obtain ⟨cuts2, ghost2, hinv2, hg2, _, _, _, hclip2, _, htent2, hem2, _, _, _, _, hclean2, hlive2, _, hcost2⟩ := hpost
    set st2 := (visitNode aux (ONH.K - ONH.forest.depth r) r curLo nextLo ⊤ none st1).val
    have hclean2' : CleanBefore st2 r nextLo := by
      intro x hact
      rcases hclean2 x hact with h1 | h2
      · exact h1
      · exact absurd h2 (not_lt_of_ge le_top)
    have hclip2' : ∀ w cPt, ONH.forest.IsAncestor r w → ghost2.clipPt w = some cPt → cPt ≤ nextLo := by
      intro w cPt hrw hwc
      rcases hclip2 w cPt hrw hwc curLo nextLo rfl with h1 | ⟨_, h2⟩
      · linarith
      · exact le_of_eq h2
    have hlive2' : ∀ sl ex ps, st2.status r = .live sl ex ps → (ghost2.clipPt r).getD sl = nextLo :=
      fun sl ex ps hs => (hlive2 sl ex ps hs).2.2.2.2.1
    have hnextLo_eq : nextLo = ((j + 1 : ℕ) : ℝ) * q := by
      dsimp only [nextLo]; rw [hcurLo]; push_cast; ring
    obtain ⟨cuts', ghost', hfF, hinv', hg', htent', hem', hcost'⟩ :=
      ih (j + 1) nextLo cuts2 st2 ghost2 (by omega) hnextLo_eq hinv2 hg2 hclean2' hclip2' hlive2' hf2
    refine ⟨cuts', ghost', hfF, hinv', hg',
      fun y => (htent' y).trans ((htent2 y).trans (hpe.2.2.2.1 y)),
      fun y d hy => hem' y d (hem2 y d (hpe.2.1.symm ▸ hy)), ?_⟩
    have hsum_split :
        ∑ k ∈ Finset.univ.filter (fun k : Fin J => j ≤ k.val), ((extOffers k).length : ℝ) =
        ((extOffers ⟨j, hj⟩).length : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin J => j + 1 ≤ k.val), ((extOffers k).length : ℝ) := by
      have hset : Finset.univ.filter (fun k : Fin J => j ≤ k.val) =
          insert ⟨j, hj⟩ (Finset.univ.filter (fun k : Fin J => j + 1 ≤ k.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot_mem : (⟨j, hj⟩ : Fin J) ∉ Finset.univ.filter (fun k : Fin J => j + 1 ≤ k.val) := by
        simp
      rw [hset, Finset.sum_insert hnot_mem]
    have hpe_c : ((postExtOffers (extOffers ⟨j, hj⟩) st).cost : ℝ) ≤ 5010 * ((extOffers ⟨j, hj⟩).length : ℝ) := by
      exact_mod_cast hpe.2.2.2.2.2.2.1
    rw [hsum_split]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [hpeg.2, hcost2, hcost', hpe_c]

end SSSP.Evaluation
