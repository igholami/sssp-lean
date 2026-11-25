import SSSP.Evaluation.VisitNodeProtected
import SSSP.Evaluation.RootAvailability
import SSSP.Evaluation.ProtectedOpening
import SSSP.Evaluation.RootSemantics

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Process roots in condensation order, retaining exactness of every completed root. -/
theorem processRoots_protected {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) :
    ∀ (rs : List (Fin ONH.K)) (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH),
      rs.Nodup → rs.Pairwise (fun a b => ONH.rootOrder.idxOf a < ONH.rootOrder.idxOf b) →
      (∀ r ∈ rs, r ∈ ONH.rootOrder) → (∀ r ∈ rs, st.status r = .unopened) →
      StructInv ONH cuts st (fun _ => False) → GhostInv ONH st ghost (fun _ => False) →
      FeasInv ONH H.sources st → ProtectedLifecycle H ONH st →
      (∀ x, st.tent x ≤ H.initOffer x) →
      (∀ a ∈ ONH.rootOrder, a ∉ rs → ∀ y, H.Protected y →
        ONH.forest.IsAncestor a (ONH.leaf y) →
        st.emitted y = targetDist phys H.sources (D.proj y)) →
      let out := (processRoots aux rs st).val
      ProtectedLifecycle H ONH out ∧
      (∀ a ∈ ONH.rootOrder, ∀ y, H.Protected y →
        ONH.forest.IsAncestor a (ONH.leaf y) →
        out.emitted y = targetDist phys H.sources (D.proj y)) := by
  intro rs
  induction rs with
  | nil =>
    intro cuts st ghost hnd hsort hmem hun hinv hg hf hlife hinit hprev
    exact ⟨hlife, fun a ha => hprev a ha (by simp)⟩
  | cons r rest ih =>
    intro cuts st ghost hnd hsort hmem hun hinv hg hf hlife hinit hprev
    obtain ⟨hrnot, hndrest⟩ := List.nodup_cons.mp hnd
    obtain ⟨hrsort, hsortrest⟩ := List.pairwise_cons.mp hsort
    have hr : r ∈ ONH.rootOrder := hmem r (by simp)
    have hrestmem : ∀ a ∈ rest, a ∈ ONH.rootOrder := fun a ha => hmem a (by simp [ha])
    have hrun := hun r (by simp)
    have havail : ∀ y, H.Protected y → ONH.forest.IsAncestor r (ONH.leaf y) →
        st.emitted y = ⊤ → Nonempty (AvailableSuffix H st r y) := by
      intro y hp hy htop
      apply availableSuffix_root_of_earlier_complete H st ⟨hf.tent_feas, hf.emit_feas⟩
        hlife.emitted_exact hinv.emit_relaxed hinit r hr _ hp hy htop
      intro a haroot hidx z hz haz
      apply hprev a ((ONH.rootOrder_mem a).mpr haroot) _ z hz haz
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (lt_irrefl _ hidx)
      · exact (lt_asymm hidx (hrsort a hm))
    have hbr := ONH.leafInterval_bounds r
    have hp0 : ONH.leafLo r < D.N := by omega
    have hexr := hinv.root_unopened_exact r hr hrun
    have hfm := splitFindminSFM.findMin_spec st.sfm (fun p => st.tent (ONH.posLeaf p)) cuts
      ⟨ONH.leafLo r, hp0⟩ hinv.vc hinv.sfm_valid
    have hfm_eq : (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo r, hp0⟩).val =
        rangeMin (fun p => st.tent (ONH.posLeaf p)) (ONH.leafLo r) (ONH.leafHi r) hexr.1 hexr.2.1 := by
      rw [hfm.1]; exact specFindMin_of_exactInterval hexr ⟨ONH.leafLo r, hp0⟩ rfl
    set ke := rangeMin (fun p => st.tent (ONH.posLeaf p)) (ONH.leafLo r) (ONH.leafHi r) hexr.1 hexr.2.1
    have hke := rangeMin_key_spec (fun p => st.tent (ONH.posLeaf p)) hexr.1 hexr.2.1
    simp only [processRoots, hp0, ↓reduceDIte, Comp.bind_val', hfm_eq]
    cases hkey : ke.key with
    | top =>
      have hmin : ∀ z, ONH.forest.IsAncestor r (ONH.leaf z) → st.tent z = ⊤ := by
        intro z hz
        have hpos := (ONH.leafInterval_mem r z).mp hz
        have hle := hke.1 (ONH.leafPos z) hpos.1 hpos.2
        rw [ONH.posLeaf_leafPos, hkey] at hle
        exact top_unique hle
      have hcomplete := protected_no_pending_of_infinite_minimum H st r hmin havail
      apply ih cuts st ghost hndrest hsortrest hrestmem
        (fun a ha => hun a (by simp [ha])) hinv hg hf hlife hinit
      intro a ha han z hz haz
      by_cases heq : a = r
      · subst a; exact hlife.emitted_exact z hz (hcomplete z hz haz)
      · exact hprev a ha (by simp [heq, han]) z hz haz
    | coe D0 =>
      set exp := D0 + ONH.S r
      set hi := exp + 1
      have hSr := ONH.S_nonneg r
      have hlt : D0 < hi := by dsimp [hi, exp]; linarith
      let env : ClipEnv ONH := {cell := none, nu_le_cell := fun _ _ h => by cases h}
      have hmin : ∀ z, ONH.forest.IsAncestor r (ONH.leaf z) → (D0 : WithTop ℝ) ≤ st.tent z := by
        intro z hz
        have hpos := (ONH.leafInterval_mem r z).mp hz
        have hle := hke.1 (ONH.leafPos z) hpos.1 hpos.2
        change ke.key ≤ st.tent (ONH.posLeaf (ONH.leafPos z)) at hle
        rw [hkey, ONH.posLeaf_leafPos] at hle
        exact hle
      have hclean : CleanBefore st r D0 := fun z hz => hmin z hz.1
      have hw : ValidWindow env hi (exp : WithTop ℝ) none :=
        ⟨Or.inl (WithTop.coe_lt_coe.mpr (by dsimp [hi]; linarith)),
          (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
      have hbefore : ProtectedBefore H ONH st r D0 := by
        intro y hp hy ht
        by_cases htop : st.emitted y = ⊤
        · obtain ⟨A⟩ := havail y hp hy htop
          exact False.elim (not_lt_of_ge (opening_minimum_le_protected_target A D0 hmin) ht)
        · exact hlife.emitted_exact y hp htop
      have hidx := hke.2.1
      have hrep : ONH.forest.IsAncestor r (ONH.leaf (ONH.posLeaf ke.idx)) := by
        apply (ONH.leafInterval_mem r _).mpr
        simpa only [ONH.leafPos_posLeaf] using hidx
      have hd : targetDist phys H.sources (D.proj (ONH.posLeaf ke.idx)) ≤ (D0 : WithTop ℝ) := by
        have hh := hf.tent_feas (ONH.posLeaf ke.idx)
        rw [← hke.2.2, hkey] at hh
        exact hh
      have hcap := opening_expiry_feasible ONH H.sources r (ONH.posLeaf ke.idx) D0 hrep hd
      have hpost := (visitNode_struct_cost aux env (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none
        cuts st ghost (fun _ => False) (le_refl _) hlt hinv hg (fun h => h)
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
        (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => by cases h) hclean hw
        (fun _ _ _ hs => by rw [hrun] at hs; cases hs) (fun _ => hexr)).ex
      have hfeas := visitNode_feas H.sources aux env (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none
        cuts st ghost (fun _ => False) (le_refl _) hlt hinv hg (fun h => h)
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
        (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => by cases h) hclean hw
        (fun _ _ _ hs => by rw [hrun] at hs; cases hs) (fun _ => hexr) hf
      have hprotected := visitNode_protected H aux env (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none
        cuts st ghost (fun _ => False) (le_refl _) hlt hinv hg (fun h => h)
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
        (fun A hAr hne => False.elim (root_no_strict_anc ONH hr A hAr hne))
        (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => by cases h) hclean hw
        (fun _ _ _ hs => by rw [hrun] at hs; cases hs) (fun _ => hexr)
        hf hlife hbefore (fun y hp hy _ htop => havail y hp hy htop) hcap
      obtain ⟨cuts1, ghost1, hinv1, hg1, _, _, hloc1, _, _, htent1, hem1, _, _, _, _, _, _, _, _⟩ := hpost
      set st1 := (visitNode aux (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none st).val
      have hrestun : ∀ a ∈ rest, st1.status a = .unopened := by
        intro a ha
        have hne : r ≠ a := fun h => hrnot (h ▸ ha)
        rw [(hloc1 a (root_not_anc_of_ne ONH (hrestmem a ha) hne)).1]
        exact hun a (by simp [ha])
      simp only [Comp.bind_val', Comp.realAdd_val]
      apply ih cuts1 st1 ghost1 hndrest hsortrest hrestmem hrestun hinv1 hg1 hfeas
        hprotected.1 (fun x => (htent1 x).trans (hinit x))
      intro a ha han z hz haz
      by_cases heq : a = r
      · subst a
        apply hprotected.2 z hz haz
        exact (hcap z haz).trans_lt (WithTop.coe_lt_coe.mpr (by dsimp [hi]; linarith))
      · have hold := hprev a ha (by simp [heq, han]) z hz haz
        obtain ⟨w⟩ := hz
        have hfinite := hold.trans w.tight.symm
        exact (hem1 z _ hfinite).trans w.tight

end SSSP.Evaluation

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Every protected state emits exactly under normalized hierarchy evaluation. -/
theorem evalOrderedNormalized_protected {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (ONH : OrderedNormalizedHierarchy D) :
    ∀ y, H.Protected y →
      (evaluateOrderedNormalized ONH H.initOffer).val.emitted y =
        targetDist phys H.sources (D.proj y) := by
  by_cases hN0 : D.N = 0
  · intro y
    exact Fin.elim0 (hN0 ▸ y)
  · have hN : 1 ≤ D.N := Nat.pos_of_ne_zero hN0
    unfold evaluateOrderedNormalized
    simp only [hN0, ↓reduceDIte, Comp.bind_val', Comp.pure_val]
    set aux := (buildEvalAux ONH).val
    set st0 := (initEvalState ONH hN H.initOffer).val
    obtain ⟨cuts0, hinv0, ht0, he0, hs0, _⟩ := initEvalState_spec ONH hN H.initOffer
    let ghost0 : GhostState ONH :=
      {clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0}
    have hg0 : GhostInv ONH st0 ghost0 (fun _ => False) :=
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ hs => by rw [hs0] at hs; cases hs⟩
    have hf0 := initEvalState_feasible ONH hN H.sources H.initOffer H.init_feasible
    have hlife0 : ProtectedLifecycle H ONH st0 := by
      constructor
      · intro y hp hn
        exact False.elim (hn (by rw [he0]))
      · intro X hX
        rw [hs0] at hX
        cases hX
    have hsorted : ONH.rootOrder.Pairwise
        (fun a b => ONH.rootOrder.idxOf a < ONH.rootOrder.idxOf b) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      simpa only [ONH.rootOrder_nodup.idxOf_getElem] using hij
    obtain ⟨_, hcomplete⟩ := processRoots_protected H aux ONH.rootOrder cuts0 st0 ghost0
      ONH.rootOrder_nodup hsorted (fun _ h => h) (fun r _ => by rw [hs0])
      hinv0 hg0 hf0 hlife0 (fun x => by rw [ht0])
      (fun a ha hn => False.elim (hn ha))
    intro y hp
    exact hcomplete (ONH.forest.rootOf (ONH.leaf y))
      ((ONH.rootOrder_mem _).mpr (ONH.forest.parent_rootOf _)) y hp
      (ONH.forest.isAncestor_rootOf _)

/-- Hierarchy evaluation is sound and exact on protected states when its concrete
offer list implements the seeded offer map. -/
theorem evalHierarchy_correct {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (hex : H.toOrderedHierarchy.IsExactAnc)
    (initList : List (Fin D.N × ℝ))
    (hmap : (reduceInitOffers D initList).val = H.initOffer) :
    (∀ y, targetDist phys H.sources (D.proj y) ≤
      (evaluateHierarchy H hex initList).val.emitted y) ∧
    (∀ y, H.Protected y → (evaluateHierarchy H hex initList).val.emitted y =
      targetDist phys H.sources (D.proj y)) := by
  constructor
  · apply evalHierarchy_feasible H hex initList
    intro x v hv
    have hh := (reduceInitOffers_spec D initList).1 x v hv
    rw [hmap] at hh
    exact (H.init_feasible x).trans hh
  · unfold evaluateHierarchy
    simp only [Comp.bind_val', hmap]
    exact evalOrderedNormalized_protected H _

end SSSP.Evaluation
