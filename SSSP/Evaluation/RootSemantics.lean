import SSSP.Evaluation.VisitNodeSemantics
import SSSP.Evaluation.SlotCost

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem processRoots_struct_cost_feas {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (sources : List (Fin phys.n × ℝ)) (aux : EvalAux ONH) :
    ∀ (rs : List (Fin ONH.K)) (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH),
      rs.Nodup →
      (∀ r ∈ rs, r ∈ ONH.rootOrder) →
      (∀ r ∈ rs, st.status r = .unopened) →
      StructInv ONH cuts st (fun _ => False) →
      GhostInv ONH st ghost (fun _ => False) →
      FeasInv ONH sources st →
      let stF := (processRoots aux rs st).val
      ∃ (cuts' : Finset ℕ) (ghost' : GhostState ONH),
        FeasInv ONH sources stF ∧
        StructInv ONH cuts' stF (fun _ => False) ∧
        GhostInv ONH stF ghost' (fun _ => False) ∧
        (∀ y, stF.tent y ≤ st.tent y) ∧
        (∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → stF.emitted y = (d : WithTop ℝ)) ∧
        ((processRoots aux rs st).cost : ℝ) + evalPot ONH stF ghost' (fun _ => False) ≤
          evalPot ONH st ghost (fun _ => False) + 10020 * (rs.length : ℝ) := by
  intro rs
  induction rs with
  | nil =>
    intro cuts st ghost _ _ _ hinv hg hf
    simp only [processRoots, Comp.pure_val, Comp.pure_cost, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    exact ⟨cuts, ghost, hf, hinv, hg, fun _ => le_refl _, fun _ _ h => h, by linarith⟩
  | cons r rest ih =>
    intro cuts st ghost hnd hmem hunop hinv hg hf
    obtain ⟨hr_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hr_in : r ∈ ONH.rootOrder := hmem r (List.mem_cons_self ..)
    have hr_unop : st.status r = .unopened := hunop r (List.mem_cons_self ..)
    have hrest_in : ∀ r' ∈ rest, r' ∈ ONH.rootOrder := fun r' hm => hmem r' (List.mem_cons_of_mem _ hm)
    have hbr := ONH.leafInterval_bounds r
    have hp0 : ONH.leafLo r < D.N := by omega
    have hexr : ExactInterval D.N cuts (ONH.leafLo r) (ONH.leafHi r) :=
      hinv.root_unopened_exact r hr_in hr_unop
    have hfm := splitFindminSFM.findMin_spec st.sfm (fun p => st.tent (ONH.posLeaf p)) cuts
      ⟨ONH.leafLo r, hp0⟩ hinv.vc hinv.sfm_valid
    have hfm_eq : (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo r, hp0⟩).val =
        rangeMin (fun p => st.tent (ONH.posLeaf p)) (ONH.leafLo r) (ONH.leafHi r) hexr.1 hexr.2.1 := by
      rw [hfm.1]; exact specFindMin_of_exactInterval hexr ⟨ONH.leafLo r, hp0⟩ rfl
    set ke := rangeMin (fun p => st.tent (ONH.posLeaf p)) (ONH.leafLo r) (ONH.leafHi r) hexr.1 hexr.2.1
    have hke_spec := rangeMin_key_spec (fun p => st.tent (ONH.posLeaf p)) hexr.1 hexr.2.1
    have hfc := sfm_findCost_le
    have hfm_c : ((splitFindminSFM.findMin st.sfm ⟨ONH.leafLo r, hp0⟩).cost : ℝ) ≤ 5000 := by
      have := hfm.2
      exact_mod_cast (show (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo r, hp0⟩).cost ≤ 5000 by omega)
    simp only [processRoots, hp0, ↓reduceDIte, Comp.bind_val', Comp.bind_cost', hfm_eq, List.length_cons]
    cases hkey : ke.key with
    | top =>
      obtain ⟨cuts', ghost', hf', hinv', hg', htent', hem', hcost'⟩ :=
        ih cuts st ghost hrest_nd hrest_in (fun r' hm => hunop r' (List.mem_cons_of_mem _ hm)) hinv hg hf
      refine ⟨cuts', ghost', hf', hinv', hg', htent', hem', ?_⟩
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    | coe D0 =>
      set exp := D0 + ONH.S r
      set hi := exp + 1
      have hSr_nn : 0 ≤ ONH.S r := ONH.S_nonneg r
      have hlt : D0 < hi := by dsimp only [hi, exp]; linarith
      let env : ClipEnv ONH := { cell := none, nu_le_cell := fun _ _ h => by cases h }
      have hclean_r : CleanBefore st r D0 := by
        intro x ⟨hax, _⟩
        have hxm := (ONH.leafInterval_mem r x).mp hax
        have hle := hke_spec.1 (ONH.leafPos x) hxm.1 hxm.2
        rw [ONH.posLeaf_leafPos, hkey] at hle
        exact hle
      have hw_r : ValidWindow env hi (exp : WithTop ℝ) none :=
        ⟨Or.inl (WithTop.coe_lt_coe.mpr (by dsimp only [hi]; linarith)),
         (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
      have hpost := (visitNode_struct_cost aux env (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none
        cuts st ghost (fun _ => False) (le_refl _) hlt hinv hg (fun h => h)
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr_in A hAr hne))
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr_in A hAr hne))
        (fun _ _ _ h => h)
        (fun _ _ _ _ _ _ h => by cases h)
        hclean_r hw_r
        (fun _ _ _ hs => by rw [hr_unop] at hs; cases hs)
        (fun _ => hexr)).ex
      have hf1 := visitNode_feas sources aux env (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none
        cuts st ghost (fun _ => False) (le_refl _) hlt hinv hg (fun h => h)
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr_in A hAr hne))
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr_in A hAr hne))
        (fun _ _ _ h => h)
        (fun _ _ _ _ _ _ h => by cases h)
        hclean_r hw_r
        (fun _ _ _ hs => by rw [hr_unop] at hs; cases hs)
        (fun _ => hexr) hf
      obtain ⟨cuts1, ghost1, hinv1, hg1, _, _, hloc1, _, _, htent1, hem1, _, _, _, _, _, _, _, hcost1⟩ := hpost
      set st1 := (visitNode aux (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none st).val
      have hrest_unop1 : ∀ r' ∈ rest, st1.status r' = .unopened := by
        intro r' hm
        have hne : r ≠ r' := fun h => hr_not_rest (h ▸ hm)
        have hnot_anc := root_not_anc_of_ne ONH (hrest_in r' hm) hne
        rw [(hloc1 r' hnot_anc).1]
        exact hunop r' (List.mem_cons_of_mem _ hm)
      obtain ⟨cuts', ghost', hf', hinv', hg', htent', hem', hcost'⟩ :=
        ih cuts1 st1 ghost1 hrest_nd hrest_in hrest_unop1 hinv1 hg1 hf1
      simp only [Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost]
      refine ⟨cuts', ghost', hf', hinv', hg', fun y => (htent' y).trans (htent1 y),
        fun y d hy => hem' y d (hem1 y d hy), ?_⟩
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [hfm_c, hcost1, hcost']


end SSSP.Evaluation

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Root evaluation preserves upper bounds on every stored physical distance. -/
theorem evalOrderedNormalized_feasible {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (sources : List (Fin phys.n × ℝ))
    (initOffer : Fin D.N → WithTop ℝ)
    (hinit : ∀ x, targetDist phys sources (D.proj x) ≤ initOffer x) :
    (∀ x, targetDist phys sources (D.proj x) ≤
      (evaluateOrderedNormalized ONH initOffer).val.tent x) ∧
    (∀ x, targetDist phys sources (D.proj x) ≤
      (evaluateOrderedNormalized ONH initOffer).val.emitted x) := by
  by_cases hN0 : D.N = 0
  · simp only [evaluateOrderedNormalized, hN0, ↓reduceDIte, Comp.pure_val]
    exact ⟨hinit, fun _ => le_top⟩
  · have hN : 1 ≤ D.N := Nat.pos_of_ne_zero hN0
    unfold evaluateOrderedNormalized
    simp only [hN0, ↓reduceDIte, Comp.bind_val', Comp.pure_val]
    set aux := (buildEvalAux ONH).val
    set st0 := (initEvalState ONH hN initOffer).val
    obtain ⟨cuts0, hinv0, _, hem0, hst0, _⟩ := initEvalState_spec ONH hN initOffer
    let ghost0 : GhostState ONH :=
      { clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0 }
    have hg0 : GhostInv ONH st0 ghost0 (fun _ => False) :=
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ hs => by rw [hst0] at hs; cases hs⟩
    have hf0 := initEvalState_feasible ONH hN sources initOffer hinit
    obtain ⟨_, _, hf, _⟩ := processRoots_struct_cost_feas sources aux
      ONH.rootOrder cuts0 st0 ghost0 ONH.rootOrder_nodup (fun _ h => h)
      (fun r _ => by rw [hst0]) hinv0 hg0 hf0
    exact ⟨hf.tent_feas, hf.emit_feas⟩

end SSSP.Evaluation

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- The full normalization and evaluation pipeline never underestimates a physical target. -/
theorem evalHierarchy_feasible {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (hex : H.toOrderedHierarchy.IsExactAnc)
    (initList : List (Fin D.N × ℝ))
    (hoff : ∀ x v, (x,v) ∈ initList → targetDist phys H.sources (D.proj x) ≤ (v : WithTop ℝ)) :
    ∀ x, targetDist phys H.sources (D.proj x) ≤
      (evaluateHierarchy H hex initList).val.emitted x := by
  unfold evaluateHierarchy
  simp only [Comp.bind_val']
  exact (evalOrderedNormalized_feasible _ H.sources _
    (reduceInitOffers_feasible D H.sources initList hoff)).2

end SSSP.Evaluation
