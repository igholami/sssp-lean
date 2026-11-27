import SSSP.Evaluation.VisitNode
import SSSP.Evaluation.VisitNodeSemantics
import SSSP.Evaluation.VisitSlotsProtected
import SSSP.Evaluation.ProtectedLeafSemantics
import SSSP.Evaluation.ProtectedMinimum
import SSSP.Evaluation.ProtectedAvailabilityPreservation
import SSSP.Evaluation.LeafFeasibility

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

structure VisitNodeProtectedPost {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {hN : 1 ≤ D.N}
    (H : SeededOrderedHierarchy D)
    (env : ClipEnv ONH) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
    (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
    (onStack : Fin ONH.K → Prop) [DecidablePred onStack]
    (st' : EvalState ONH hN) (cost : ℕ) : Prop where
  ex : ∃ (cuts' : Finset ℕ) (ghost' : GhostState ONH),
    FeasInv ONH H.sources st' ∧
    ProtectedLifecycle H ONH st' ∧
    ProtectedBefore H ONH st' X v ∧
    StructInv ONH cuts' st' onStack ∧
    GhostInv ONH st' ghost' onStack ∧
    cuts ⊆ cuts' ∧
    (∀ c ∈ cuts', c ∈ cuts ∨ (ONH.leafLo X < c ∧ c < ONH.leafHi X)) ∧
    (∀ w, ¬ ONH.forest.IsAncestor X w →
      st'.status w = st.status w ∧ ghost'.clipPt w = ghost.clipPt w ∧
      ghost'.regd w = ghost.regd w ∧ ghost'.unregBound w = ghost.unregBound w) ∧
    (∀ w cPt, ONH.forest.IsAncestor X w → ghost'.clipPt w = some cPt →
      ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v = hi ∧ cPt = hi)) ∧
    (∀ y, ¬ ONH.forest.IsAncestor X (ONH.leaf y) → st'.emitted y = st.emitted y) ∧
    (∀ y, st'.tent y ≤ st.tent y) ∧
    (∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → st'.emitted y = (d : WithTop ℝ)) ∧
    (∀ w, st.status w = .retired → st'.status w = .retired) ∧
    (∀ w, st.status w ≠ .unopened → st'.status w ≠ .unopened) ∧
    (∀ y (t : ℝ), (t : WithTop ℝ) ≤ st.tent y → t ≤ u → (t : WithTop ℝ) ≤ st'.tent y) ∧
    ExtDecrease ONH X u st st' ∧
    (∀ x, ActiveUnder st' X x → (v : WithTop ℝ) ≤ st'.tent x ∨ cap < st'.tent x) ∧
    (∀ sl' ex' ps', st'.status X = .live sl' ex' ps' →
      v ≤ ex' ∧ (v : WithTop ℝ) ≤ cap ∧
      sl' ≤ ex' ∧ (sl' : WithTop ℝ) ≤ cap ∧ (ghost'.clipPt X).getD sl' = v ∧
      sl' ≤ v ∧ v < sl' + ONH.nu X ∧
      (∀ sl ex ps, st.status X = .live sl ex ps → ex' = ex) ∧
      (st.status X = .unopened → ex' < v + ONH.S X) ∧
      ParentAlign ONH X sl' ex' parentB) ∧
    (st.status X = .unopened →
      (∃ x : Fin D.N, ONH.forest.IsAncestor X (ONH.leaf x) ∧
        ∃ z : ℝ, st.tent x = (z : WithTop ℝ) ∧ u ≤ z ∧ z < v ∧ (z : WithTop ℝ) ≤ cap) →
      st'.status X ≠ .unopened) ∧
    ((cost : ℝ) + evalPot ONH st' ghost' onStack ≤ evalPot ONH st ghost onStack + 5015)


set_option maxHeartbeats 1200000 in
/-- **Master Structural, Alignment, Clean-Before, and Amortized Cost Theorem for `visitNode`**
(induction on `hRem ≥ ONH.K - ONH.forest.depth X`). -/
theorem visitNode_struct_cost_protected {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (H : SeededOrderedHierarchy D)
    (aux : EvalAux ONH) (env : ClipEnv ONH) :
    ∀ (hRem : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
      (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
      (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
      ONH.K - ONH.forest.depth X ≤ hRem →
      u < v →
      StructInv ONH cuts st onStack →
      GhostInv ONH st ghost onStack →
      ¬ onStack X →
      (∀ A, ONH.forest.IsAncestor A X → A ≠ X → onStack A) →
      (∀ A, ONH.forest.IsAncestor A X → A ≠ X → st.status A ≠ .unopened) →
      (∀ w, ONH.forest.IsAncestor X w → w ≠ X → ¬ onStack w) →
      (∀ w cPt, ONH.forest.IsAncestor X w → ghost.clipPt w = some cPt →
        ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo) →
      CleanBefore st X u →
      ValidWindow env v cap parentB →
      (∀ sl ex ps, st.status X = .live sl ex ps →
        ParentAlign ONH X sl ex parentB ∧ (ghost.clipPt X).getD sl = u ∧ (u : WithTop ℝ) ≤ cap) →
      (st.status X = .unopened → ExactInterval D.N cuts (ONH.leafLo X) (ONH.leafHi X)) →
      FeasInv ONH H.sources st →
      ProtectedLifecycle H ONH st →
      ProtectedBefore H ONH st X u →
      (∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
        targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) → st.emitted y = ⊤ →
        Nonempty (AvailableSuffix H st X y)) →
      (∀ y, ONH.forest.IsAncestor X (ONH.leaf y) →
        targetDist phys H.sources (D.proj y) ≤ cap) →
      VisitNodeProtectedPost ONH H env X u v cap parentB cuts st ghost onStack
        (visitNode aux hRem X u v cap parentB st).val
        (visitNode aux hRem X u v cap parentB st).cost := by
  intro hRem
  induction hRem with
  | zero =>
    intro X _ _ _ _ _ _ _ _ _ hrem
    exfalso; have := ONH.forest.depth_lt X; omega
  | succ hRem ih =>
    intro X u v cap parentB cuts st ghost onStack _ hrem huv hinv hg hnot hstack_anc hanc_not_unop hstack_strict
      hclip_sub hclean hw hlive_pre hopen_ex hf hLife hBefore hAvail hCapAll
    have hC0_pos : (0 : ℝ) < evalC0 := by have := evalC0_ge; linarith
    have hvc : VisitChildSpec ONH (hN := hN) env X (visitNode (hN := hN) aux hRem) := by
      intro c uc vc capc bX cutsc stc ghostc onStackc _ hpc huvc hinvc hgc hnotc hancc hanc_nu hstrictc
        hclipc hcleanc hwc hlivec hopenc
      have hrem_c : ONH.K - ONH.forest.depth c ≤ hRem := by
        have := ONH.forest.depth_parent c X hpc; omega
      exact visitNode_struct_cost aux env hRem c uc vc capc (some bX) cutsc stc ghostc onStackc hrem_c huvc hinvc hgc hnotc hancc hanc_nu hstrictc
        hclipc hcleanc hwc hlivec hopenc
    have hvcf : VisitChildFeasSpec ONH H.sources env X (visitNode (hN := hN) aux hRem) := by
      intro c uc vc capc bX cutsc stc ghostc onStackc _ hpc huvc hinvc hgc hnotc hancc hanc_nu hstrictc
        hclipc hcleanc hwc hlivec hopenc hfc
      have hrem_c : ONH.K - ONH.forest.depth c ≤ hRem := by
        have := ONH.forest.depth_parent c X hpc; omega
      exact visitNode_feas H.sources aux env hRem c uc vc capc (some bX) cutsc stc ghostc onStackc
        hrem_c huvc hinvc hgc hnotc hancc hanc_nu hstrictc hclipc hcleanc hwc hlivec hopenc hfc
    have hvcp : VisitChildProtectedSpec ONH H env X (visitNode (hN := hN) aux hRem) := by
      intro c uc vc capc bX cutsc stc ghostc onStackc _ hpc huvc hinvc hgc hnotc hancc hanc_nu hstrictc
        hclipc hcleanc hwc hlivec hopenc hfc hlc hbc hac hcc
      have hrem_c : ONH.K - ONH.forest.depth c ≤ hRem := by
        have := ONH.forest.depth_parent c X hpc; omega
      obtain ⟨_, _, _, hlF, hbF, _⟩ := (ih c uc vc capc (some bX) cutsc stc ghostc onStackc hrem_c
        huvc hinvc hgc hnotc hancc hanc_nu hstrictc hclipc hcleanc hwc hlivec hopenc hfc hlc hbc hac hcc).ex
      exact ⟨hlF, hbF⟩
    constructor
    unfold visitNode
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
    cases hsX : st.status X with
    | retired =>
      simp only [Comp.pure_val, Comp.pure_cost]
      refine ⟨cuts, ghost, hf, hLife, (fun y hy ha _ => hLife.retired_complete X hsX y hy ha), hinv, hg, Finset.Subset.refl _, fun _ h => Or.inl h,
        fun _ _ => ⟨trivial, rfl, rfl, rfl⟩,
        fun w cPt hXw hwc lo hi hcell => Or.inl (hclip_sub w cPt hXw hwc lo hi hcell),
        fun _ _ => trivial, fun _ => le_refl _, fun _ _ h => h, fun _ h => h, fun _ h => h,
        fun _ _ h _ => h, extDecrease_refl ONH X u st,
        fun x ⟨hax, hact⟩ => absurd hsX (hact X (ONH.forest.isAncestor_refl X) hax),
        (fun _ _ _ hs => by rw [hsX] at hs; cases hs),
        (fun hu => by cases hu), by push_cast; linarith⟩
    | live slotLo expiry pieces =>
      obtain ⟨hXI, hpv⟩ := hinv.live_valid X slotLo expiry pieces hnot hsX
      obtain ⟨hsl_ex, hres_ex, hpg, hcl, hch_res, _⟩ := hg.live_ghost X slotLo expiry pieces hnot hsX
      obtain ⟨hpa, hres_u, hu_cap⟩ := hlive_pre slotLo expiry pieces hsX
      have hnuX : 0 < ONH.nu X := ONH.nu_pos X hXI
      have hsl_le_u : slotLo ≤ u := by
        rw [← hres_u]
        cases hc : ghost.clipPt X with
        | none => exact le_refl slotLo
        | some cPt => exact le_of_lt (hcl cPt hc).1
      have hu_lt_b : u < slotLo + ONH.nu X := by
        rw [← hres_u]
        cases hc : ghost.clipPt X with
        | none => dsimp only [Option.getD]; linarith
        | some cPt => exact (hcl cPt hc).2
      set cap' := min cap (expiry : WithTop ℝ)
      set sFuel := slotsFuel slotLo (min v expiry) (ONH.nu X)
      have hcap_le : cap' ≤ cap := min_le_left _ _
      have hu_cap' : (u : WithTop ℝ) ≤ cap' := le_min hu_cap (WithTop.coe_le_coe.mpr (hres_u ▸ hres_ex))
      have hsl_cap' : (slotLo : WithTop ℝ) ≤ cap' := (WithTop.coe_le_coe.mpr hsl_le_u).trans hu_cap'
      have hsl_le_v : slotLo ≤ v := le_trans hsl_le_u (le_of_lt huv)
      have hfuel : min v expiry < slotLo ∨ slotsLeft slotLo (min v expiry) (ONH.nu X) + 1 ≤ sFuel := by
        right; exact slotsFuel_ge (le_min hsl_le_v hsl_ex)
      have hinv_out : StructInv ONH cuts st (fun w => onStack w ∨ w = X) :=
        structInv_mono_stack hinv (fun _ h => Or.inl h)
      have hg_out : GhostInv ONH st ghost (fun w => onStack w ∨ w = X) :=
        { unop_not_regd := hg.unop_not_regd
          live_ghost := fun Y slY exY psY hnotY hsY => by
            obtain ⟨a, ab, b, c, cb, d⟩ := hg.live_ghost Y slY exY psY (fun h => hnotY (Or.inl h)) hsY
            exact ⟨a, ab, b, c, cb, fun P slP expP psP hnotP => d P slP expP psP (fun h => hnotP (Or.inl h))⟩ }
      have hclean_m : CleanBefore st X (max u slotLo) := by rwa [max_eq_left hsl_le_u]
      have hpa_ch : ∀ c, .reg c ∈ pieces → ∀ slc exc psc, st.status c = .live slc exc psc →
          ParentAlign ONH c slc exc (some (slotLo + ONH.nu X)) ∧
          (ghost.clipPt c).getD slc = max u slotLo ∧ (max u slotLo : WithTop ℝ) ≤ cap' := by
        intro c hc slc exc psc hsc
        have hpc : ONH.forest.parent c = some X := hpv.wf (.reg c) hc
        have hc_ne_X : c ≠ X := fun h => by have := ONH.forest.depth_parent c X hpc; rw [h] at this; omega
        have hc_not : ¬ onStack c := hstack_strict c (ONH.forest.isAncestor_parent hpc) hc_ne_X
        have hpa_c := (hg.live_ghost c slc exc psc hc_not hsc).2.2.2.2.2 X slotLo expiry pieces hnot hpc hsX
        have hres_c := hch_res c hc slc exc psc hsc
        rw [max_eq_left hsl_le_u]
        exact ⟨hpa_c, hres_u ▸ hres_c, by rw [← WithTop.coe_max, max_eq_left hsl_le_u]; exact hu_cap'⟩
      obtain ⟨cuts', ghost', hfF, hLifeF, hBeforeF, hinvF, hgF, hcuts'_sub, hcuts'_new, hlocF, hclipF, hem_outF, htentF_le, hem_monF,
        hret_monF, hunop_monF, htentF_ge_u, hextF, hcleanF, hliveF, hX_not_unopF, hpotF⟩ :=
        visitSlots_struct_cost_protected H aux env (visitNode aux hRem) X hXI hvc hvcf hvcp u v cap cap' parentB huv hcap_le hw
          sFuel slotLo expiry pieces cuts st ghost onStack rfl hfuel hinv_out hg_out hnot hstack_anc hstack_strict
          (fun _ => hclip_sub) (fun w cPt hXw hwc lo hi hcell => Or.inl (hclip_sub w cPt hXw hwc lo hi hcell))
          ⟨(by rw [hsX]; intro h; cases h), (by rw [hsX]; intro h; cases h)⟩
          hclean_m hsl_ex hsl_cap' hsl_le_v (fun h => absurd h (ne_of_lt (lt_of_le_of_lt hsl_le_u huv)))
          hu_lt_b hpa hcl hpv hpg hpa_ch hf
          (hf.live_expiry_feas X slotLo expiry pieces hsX) hLife
          (by simpa only [max_eq_left hsl_le_u] using hBefore) hAvail
          (fun y hy => le_min (hCapAll y hy) (hf.live_expiry_feas X slotLo expiry pieces hsX y hy))
      simp only [Comp.bind_val', Comp.bind_cost', KeyEntry.compWithTopMin_val, KeyEntry.compWithTopMin_cost]
      refine ⟨cuts', ghost', hfF, hLifeF, hBeforeF, hinvF, hgF, hcuts'_sub, hcuts'_new, hlocF, hclipF, hem_outF, htentF_le, hem_monF,
        hret_monF, hunop_monF, htentF_ge_u, hextF, ?_, ?_, (fun hu => by cases hu), ?_⟩
      · intro x hact
        rcases hcleanF x hact with h1 | h2
        · exact Or.inl h1
        · cases hs' : (visitSlots aux (visitNode aux hRem) X u v cap' sFuel slotLo expiry pieces st).val.status X with
          | retired => exact absurd hs' (hact.2 X (ONH.forest.isAncestor_refl X) hact.1)
          | unopened => exact absurd hs' hX_not_unopF
          | live sl' ex' ps' =>
            have hv_ex : v ≤ expiry := (hliveF sl' ex' ps' hs').2.1
            rcases le_total cap (expiry : WithTop ℝ) with hce | hec
            · exact Or.inr (lt_of_le_of_lt (le_min (le_refl cap) hce) h2)
            · exact Or.inl (le_of_lt (lt_of_le_of_lt ((WithTop.coe_le_coe.mpr hv_ex).trans (le_min hec (le_refl _))) h2))
      · intro sl' ex' ps' hs'
        obtain ⟨hex_eq, hv_ex, hv_cap', hsl'_ex, hsl'_cap', hres', hsl'_v, hv_lt', hpa'⟩ := hliveF sl' ex' ps' hs'
        refine ⟨hex_eq ▸ hv_ex, hv_cap'.trans hcap_le, hex_eq ▸ hsl'_ex, hsl'_cap'.trans hcap_le, hres', hsl'_v, hv_lt',
          (fun sl0 ex0 ps0 hs0 => by cases hs0; exact hex_eq),
          (fun hu => by cases hu), hpa'⟩
      · have hcheckout := evalPot_checkout ONH st ghost onStack X hnot
        have hlive_pot : liveNodePot ONH st ghost X =
            evalC0 * (remVisits slotLo expiry (ONH.nu X) (ghost.clipPt X).isSome : ℝ) +
            (pieces.map (piecePotBefore ONH st ghost X slotLo (ghost.clipPt X).isSome)).sum := by
          unfold liveNodePot; rw [hsX]
        push_cast; linarith only [hpotF, hcheckout, hlive_pot]
    | unopened =>
      by_cases hXI : ONH.isInternal X = true
      · -- Unopened internal node `X`!
        simp only [hXI, ↓reduceIte]
        have hbX := ONH.leafInterval_bounds X
        have hp0 : ONH.leafLo X < D.N := by omega
        have hexX := hopen_ex hsX
        have hfm := splitFindminSFM.findMin_spec st.sfm (fun p => st.tent (ONH.posLeaf p)) cuts
          ⟨ONH.leafLo X, hp0⟩ hinv.vc hinv.sfm_valid
        have hfm_eq : (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo X, hp0⟩).val =
            rangeMin (fun p => st.tent (ONH.posLeaf p)) (ONH.leafLo X) (ONH.leafHi X) hexX.1 hexX.2.1 := by
          rw [hfm.1]; exact specFindMin_of_exactInterval hexX ⟨ONH.leafLo X, hp0⟩ rfl
        set ke := rangeMin (fun p => st.tent (ONH.posLeaf p)) (ONH.leafLo X) (ONH.leafHi X) hexX.1 hexX.2.1
        have hke_spec := rangeMin_key_spec (fun p => st.tent (ONH.posLeaf p)) hexX.1 hexX.2.1
        have hcd := checkDue_spec u v cap ke.key
        have hfc := sfm_findCost_le
        have hX_act_all : ∀ x : Fin D.N, ONH.forest.IsAncestor X (ONH.leaf x) → ActiveUnder st X x := by
          intro x hax
          refine ⟨hax, fun w hw1 _ => ?_⟩
          have hw_un := hinv.unopened_desc X w hsX hw1
          rw [hw_un]; intro h; cases h
        simp only [hp0, ↓reduceDIte, Comp.bind_val', Comp.bind_cost', hfm_eq]
        cases hoz : (checkDue u v cap ke.key).val with
        | none =>
          simp only [Comp.pure_val, Comp.pure_cost]
          have hke_ge_u : (u : WithTop ℝ) ≤ ke.key := by
            rw [hke_spec.2.2]
            have hpx : (ONH.leafPos (ONH.posLeaf ke.idx)).val = ke.idx.val :=
              congrArg Fin.val (ONH.leafPos_posLeaf ke.idx)
            have hax : ONH.forest.IsAncestor X (ONH.leaf (ONH.posLeaf ke.idx)) :=
              (ONH.leafInterval_mem X _).mpr (hpx ▸ hke_spec.2.1)
            exact hclean _ (hX_act_all _ hax)
          have hke_big : (v : WithTop ℝ) ≤ ke.key ∨ cap < ke.key := by
            cases hkey : ke.key with
            | top => exact Or.inl le_top
            | coe z =>
              have huz : u ≤ z := WithTop.coe_le_coe.mp (hkey ▸ hke_ge_u)
              have hnotd : ¬ (u ≤ z ∧ z < v ∧ (z : WithTop ℝ) ≤ cap) := by
                rintro ⟨h1, h2, h3⟩; have hs := (hcd.1 z).mpr ⟨hkey, h1, h2, h3⟩; rw [hoz] at hs; cases hs
              by_cases hzv : z < v
              · right; by_contra hle; push Not at hle; exact hnotd ⟨huz, hzv, hle⟩
              · left; exact WithTop.coe_le_coe.mpr (not_lt.mp hzv)
          have hBeforeV := protected_before_of_no_due_minimum H st X u v cap ke.key hLife hAvail hCapAll
            (fun z hz => by
              have hzpos := (ONH.leafInterval_mem X z).mp hz
              simpa only [ONH.posLeaf_leafPos] using hke_spec.1 (ONH.leafPos z) hzpos.1 hzpos.2)
            hke_ge_u hoz
          refine ⟨cuts, ghost, hf, hLife, hBeforeV, hinv, hg, Finset.Subset.refl _, fun _ h => Or.inl h,
            fun _ _ => ⟨trivial, rfl, rfl, rfl⟩,
            fun w cPt hXw hwc lo hi hcell => Or.inl (hclip_sub w cPt hXw hwc lo hi hcell),
            fun _ _ => trivial, fun _ => le_refl _, fun _ _ h => h, fun _ h => h, fun _ h => h,
            fun _ _ h _ => h, extDecrease_refl ONH X u st, ?_,
            (fun _ _ _ hs => by rw [hsX] at hs; cases hs), ?_, ?_⟩
          · intro x ⟨hax, _⟩
            have hxm := (ONH.leafInterval_mem X x).mp hax
            have hle := hke_spec.1 (ONH.leafPos x) hxm.1 hxm.2
            rw [ONH.posLeaf_leafPos] at hle
            rcases hke_big with h1 | h2
            · exact Or.inl (h1.trans hle)
            · exact Or.inr (lt_of_lt_of_le h2 hle)
          · intro _ ⟨x, hax, z, htx, huz, hzv, hzcap⟩
            exfalso
            have hxm := (ONH.leafInterval_mem X x).mp hax
            have hle := hke_spec.1 (ONH.leafPos x) hxm.1 hxm.2
            rw [ONH.posLeaf_leafPos, htx] at hle
            rcases hke_big with h1 | h2
            · exact not_lt_of_ge (WithTop.coe_le_coe.mp (h1.trans hle)) hzv
            · exact not_lt_of_ge hzcap (lt_of_lt_of_le h2 hle)
          · have h1 : ((splitFindminSFM.findMin st.sfm ⟨ONH.leafLo X, hp0⟩).cost : ℝ) ≤ 5000 := by
              have := hfm.2; exact_mod_cast (show (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo X, hp0⟩).cost ≤ 5000 by omega)
            have h2 : ((checkDue u v cap ke.key).cost : ℝ) ≤ 4 := by exact_mod_cast hcd.2
            push_cast; linarith
        | some D0 =>
          -- Open internal node `X` at `D0 ∈ [u, v)` with `D0 ≤ cap`!
          obtain ⟨hke_D0, huD0, hD0v, hD0cap⟩ := (hcd.1 D0).mp hoz
          have hnuX : 0 < ONH.nu X := ONH.nu_pos X hXI
          have hSX_nn : 0 ≤ ONH.S X := ONH.S_nonneg X
          have hD0_lt_par : ∀ b, parentB = some b → D0 < b := fun b hb =>
            lt_of_lt_of_le hD0v (hw.2.2 b hb)
          have horig_sp := computeSlotOrigin_spec D0 (ONH.S X) (ONH.nu X) parentB hnuX hSX_nn hD0_lt_par
          set orig := (computeSlotOrigin D0 (ONH.S X) (ONH.nu X) parentB).val
          set expiry := D0 + ONH.S X
          set cap' := min cap (expiry : WithTop ℝ)
          set d := aux.childLen X
          have hd_eq : d = (ONH.childOrder X).length := aux.childLen_spec X
          have hd_ge2 : 2 ≤ d := hd_eq ▸ childOrder_length_ge_two ONH hXI
          have hd_pos : 0 < d := by omega
          set initPieces : List (EvalPiece ONH.K) := [.unreg 0 (d - 1)]
          set sFuel := slotsFuel orig (min v expiry) (ONH.nu X)
          set stOpen : EvalState ONH hN := { st with status := Function.update st.status X (.live orig expiry initPieces) }
          have hmin_under : ONH.forest.IsAncestor X (ONH.leaf (ONH.posLeaf ke.idx)) := by
            apply (ONH.leafInterval_mem X _).mpr
            simpa only [ONH.leafPos_posLeaf] using hke_spec.2.1
          have hmin_feas : targetDist phys H.sources (D.proj (ONH.posLeaf ke.idx)) ≤ (D0 : WithTop ℝ) := by
            rw [← hke_D0, hke_spec.2.2]
            exact hf.tent_feas _
          have hexp := opening_expiry_feasible ONH H.sources X (ONH.posLeaf ke.idx) D0 hmin_under hmin_feas
          have hfOpen : FeasInv ONH H.sources stOpen :=
            opening_status_feasible hf X orig expiry initPieces hexp
          have hminBound : ∀ z, ONH.forest.IsAncestor X (ONH.leaf z) → (D0 : WithTop ℝ) ≤ st.tent z := by
            intro z hz
            have hzpos := (ONH.leafInterval_mem X z).mp hz
            rw [← hke_D0]
            simpa only [ONH.posLeaf_leafPos] using hke_spec.1 (ONH.leafPos z) hzpos.1 hzpos.2
          have hBeforeOpen : ProtectedBefore H ONH stOpen X (max u orig) := by
            intro y hy ha htime
            by_cases hem : st.emitted y = ⊤
            · have hmaxD : max u orig ≤ D0 := max_le huD0 horig_sp.1
              have hDtime : targetDist phys H.sources (D.proj y) < (D0 : WithTop ℝ) :=
                htime.trans_le (WithTop.coe_le_coe.mpr hmaxD)
              obtain ⟨A⟩ := hAvail y hy ha (hDtime.trans (WithTop.coe_lt_coe.mpr hD0v)) hem
              exact False.elim (not_lt_of_ge (opening_minimum_le_protected_target A D0 hminBound) hDtime)
            · exact hLife.emitted_exact y hy hem
          have hLifeOpen := live_protectedLifecycle H st X orig expiry initPieces hLife
          have hAvailOpen : ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
              targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) → stOpen.emitted y = ⊤ →
              Nonempty (AvailableSuffix H stOpen X y) := by
            intro y hy ha htime hem
            obtain ⟨A⟩ := hAvail y hy ha htime hem
            exact ⟨{ A with un_emitted := A.un_emitted, ready := A.ready }⟩
          let ghostOpen : GhostState ONH :=
            { clipPt := Function.update ghost.clipPt X none
              regd := ghost.regd
              unregBound := fun Y l r => if Y = X ∧ l = 0 ∧ r = d - 1 then D0 else ghost.unregBound Y l r }
          have hX_ne_leaf : ∀ x : Fin D.N, ONH.leaf x ≠ X := fun x h => by
            have := isInternal_leaf_false ONH x; rw [h, hXI] at this; cases this
          have hpar_on_stack : ∀ P, ONH.forest.parent X = some P → onStack P := fun P hp =>
            hstack_anc P (ONH.forest.isAncestor_parent hp) (fun h => by have := ONH.forest.depth_parent X P hp; rw [h] at this; omega)
          have hinv_open : StructInv ONH cuts stOpen (fun w => onStack w ∨ w = X) :=
            { vc := hinv.vc
              sfm_valid := hinv.sfm_valid
              emit_iff_leaf_ret := fun x => by dsimp only [stOpen]; rw [Function.update_of_ne (hX_ne_leaf x)]; exact hinv.emit_iff_leaf_ret x
              emit_relaxed := hinv.emit_relaxed
              leaf_never_live := fun x => by dsimp only [stOpen]; rw [Function.update_of_ne (hX_ne_leaf x)]; exact hinv.leaf_never_live x
              unopened_desc := fun u' w hu' haw => by
                dsimp only [stOpen] at hu' ⊢
                by_cases huX : u' = X
                · subst u'; rw [Function.update_self] at hu'; cases hu'
                · rw [Function.update_of_ne huX] at hu'
                  by_cases hwX : w = X
                  · subst w; exact absurd hu' (hanc_not_unop u' haw huX)
                  · rw [Function.update_of_ne hwX]; exact hinv.unopened_desc u' w hu' haw
              root_unopened_exact := fun r hr hru => by
                dsimp only [stOpen] at hru
                by_cases hrX : r = X
                · subst r; rw [Function.update_self] at hru; cases hru
                · rw [Function.update_of_ne hrX] at hru; exact hinv.root_unopened_exact r hr hru
              live_valid := fun Y slY exY psY hnotY hsY => by
                have hYX : Y ≠ X := fun h => hnotY (Or.inr h)
                dsimp only [stOpen] at hsY; rw [Function.update_of_ne hYX] at hsY
                have ⟨hYI, hpvY⟩ := hinv.live_valid Y slY exY psY (fun h => hnotY (Or.inl h)) hsY
                have hnot_par : ONH.forest.parent X ≠ some Y := fun hp => hnotY (Or.inl (hpar_on_stack Y hp))
                have hchild_ne : ∀ c, ONH.forest.parent c = some Y → c ≠ X := fun c hc h => by subst c; exact hnot_par hc
                refine ⟨hYI, ⟨hpvY.wf, hpvY.ordered, ?_, ?_, ?_⟩⟩
                · intro l r hm
                  have h0 := hpvY.unreg_exact l r hm
                  refine ⟨h0.1, fun k hk hk1 hk2 => ?_⟩
                  have hpk := (ONH.childOrder_mem Y _).mp (List.getElem_mem hk)
                  dsimp only [stOpen]; rw [Function.update_of_ne (hchild_ne _ hpk)]; exact h0.2 k hk hk1 hk2
                · intro c hm hcu
                  have hpc := hpvY.wf (.reg c) hm
                  dsimp only [stOpen] at hcu; rw [Function.update_of_ne (hchild_ne c hpc)] at hcu
                  exact hpvY.reg_exact c hm hcu
                · intro c hpc
                  dsimp only [stOpen]; rw [Function.update_of_ne (hchild_ne c hpc)]; exact hpvY.cover c hpc }
          have hg_open : GhostInv ONH stOpen ghostOpen (fun w => onStack w ∨ w = X) := by
            refine ⟨?_, ?_⟩
            · intro u' w hu' hpw
              dsimp only [stOpen] at hu'
              have huX : u' ≠ X := fun h => by subst u'; rw [Function.update_self] at hu'; cases hu'
              rw [Function.update_of_ne huX] at hu'
              exact hg.unop_not_regd u' w hu' hpw
            · intro Y slY exY psY hnotY hsY
              have hYX : Y ≠ X := fun h => hnotY (Or.inr h)
              dsimp only [stOpen] at hsY; rw [Function.update_of_ne hYX] at hsY
              obtain ⟨h1, h1b, h2, h3, h3b, h4⟩ := hg.live_ghost Y slY exY psY (fun h => hnotY (Or.inl h)) hsY
              have hnot_par : ONH.forest.parent X ≠ some Y := fun hp => hnotY (Or.inl (hpar_on_stack Y hp))
              have hclipY : ghostOpen.clipPt Y = ghost.clipPt Y := Function.update_of_ne hYX _ _
              have hgbY : ∀ l r, ghostOpen.unregBound Y l r = ghost.unregBound Y l r := fun l r => by
                simp only [ghostOpen, hYX, false_and, ↓reduceIte]
              have hch_ne_X : ∀ c, .reg c ∈ psY → c ≠ X := fun c hc h => by
                subst c
                have ⟨_, hpvY⟩ := hinv.live_valid Y slY exY psY (fun h0 => hnotY (Or.inl h0)) hsY
                exact hnot_par (hpvY.wf (.reg X) hc)
              refine ⟨h1, hclipY ▸ h1b, ⟨fun c hc => by dsimp only [stOpen]; rw [Function.update_of_ne (hch_ne_X c hc)]; exact h2.1 c hc,
                fun l r hm => by
                  obtain ⟨hr1, hr2, w, hw1, hw2, hw3⟩ := h2.2 l r hm
                  exact ⟨hr1, hgbY l r ▸ hr2, w, hw1, hw2, hgbY l r ▸ hw3⟩⟩,
                fun cPt hcPt => h3 cPt (hclipY ▸ hcPt),
                fun c hc slc exc psc hsc => by
                  have hcX := hch_ne_X c hc
                  dsimp only [stOpen] at hsc; rw [Function.update_of_ne hcX] at hsc
                  have hclipc : ghostOpen.clipPt c = ghost.clipPt c := Function.update_of_ne hcX _ _
                  rw [hclipc, hclipY]; exact h3b c hc slc exc psc hsc,
                fun P slP expP psP hnotP hp hP => by
                  have hPX : P ≠ X := fun h => hnotP (Or.inr h)
                  dsimp only [stOpen] at hP; rw [Function.update_of_ne hPX] at hP
                  exact h4 P slP expP psP (fun h => hnotP (Or.inl h)) hp hP⟩
          have hX_ch_int := ONH.leafInterval_children X hXI (by omega)
          have hrunLo0 : runLeafLo ONH X 0 = ONH.leafLo X := by
            unfold runLeafLo; simp only [show 0 < (ONH.childOrder X).length by omega, ↓reduceDIte]
            exact hX_ch_int.1.symm
          have hrunHiD : runLeafHi ONH X (d - 1) = ONH.leafHi X := by
            unfold runLeafHi; simp only [hd_eq, show (ONH.childOrder X).length - 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
            exact hX_ch_int.2.1.symm
          have hpv_open : PiecesValid ONH X cuts stOpen initPieces :=
            { wf := fun q hq => by
                simp only [initPieces, List.mem_singleton] at hq; subst hq; exact ⟨by omega, by omega⟩
              ordered := List.pairwise_singleton _ _
              unreg_exact := fun l r hm => by
                simp only [initPieces, List.mem_singleton] at hm; cases hm
                refine ⟨by rwa [hrunLo0, hrunHiD], fun k hk _ _ => ?_⟩
                have hpk : ONH.forest.parent ((ONH.childOrder X)[k]'hk) = some X :=
                  (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
                have hne : (ONH.childOrder X)[k]'hk ≠ X := fun h => by
                  have := ONH.forest.depth_parent _ X hpk; rw [h] at this; omega
                dsimp only [stOpen]; rw [Function.update_of_ne hne]
                exact hinv.unopened_desc X _ hsX (ONH.forest.isAncestor_parent hpk)
              reg_exact := fun c hm => by simp only [initPieces, List.mem_singleton] at hm; cases hm
              cover := fun c hpc => by
                right; right; refine ⟨0, d - 1, List.mem_singleton_self _, Nat.zero_le _, ?_⟩
                have hlt := List.idxOf_lt_length_iff.mpr ((ONH.childOrder_mem X c).mpr hpc)
                omega }
          have hpg_open : PiecesGhostValid ONH X orig stOpen ghostOpen initPieces := by
            refine ⟨(fun c hc => by simp only [initPieces, List.mem_singleton] at hc; cases hc), fun l r hm => ?_⟩
            simp only [initPieces, List.mem_singleton] at hm; cases hm
            have hgb0 : ghostOpen.unregBound X 0 (d - 1) = D0 := by simp [ghostOpen]
            refine ⟨fun k hk _ _ => hg.unop_not_regd X _ hsX ((ONH.childOrder_mem X _).mp (List.getElem_mem hk)),
              hgb0 ▸ horig_sp.1, ONH.posLeaf ke.idx, ?_, ?_, ?_⟩
            · rw [hrunLo0]; have hki : ONH.leafLo X ≤ ke.idx.val ∧ ke.idx.val < ONH.leafHi X := hke_spec.2.1; have := congrArg Fin.val (ONH.leafPos_posLeaf ke.idx); omega
            · rw [hrunHiD]; have hki : ONH.leafLo X ≤ ke.idx.val ∧ ke.idx.val < ONH.leafHi X := hke_spec.2.1; have := congrArg Fin.val (ONH.leafPos_posLeaf ke.idx); omega
            · rw [hgb0, ← hke_D0]; exact le_of_eq hke_spec.2.2.symm
          have hpa_open : ParentAlign ONH X orig expiry parentB := by
            cases hpb : parentB with
            | none => trivial
            | some bP =>
              refine ⟨by dsimp only [expiry]; linarith [hD0_lt_par bP hpb], ?_⟩
              rcases horig_sp.2.2.1 bP hpb with ⟨hlt_e, _⟩ | ⟨_, j, _, hj⟩
              · exact Or.inl hlt_e
              · right; refine ⟨(j : ℤ), ?_⟩; push_cast; linarith
          have horig_ex : orig ≤ expiry := by dsimp only [expiry]; linarith [horig_sp.1]
          have horig_v : orig ≤ v := le_trans horig_sp.1 (le_of_lt hD0v)
          have hcap_le : cap' ≤ cap := min_le_left _ _
          have horig_cap' : (orig : WithTop ℝ) ≤ cap' :=
            le_min ((WithTop.coe_le_coe.mpr horig_sp.1).trans hD0cap) (WithTop.coe_le_coe.mpr horig_ex)
          have hu_lt_b : u < orig + ONH.nu X := lt_of_le_of_lt huD0 horig_sp.2.1
          have hclean_open : CleanBefore stOpen X (max u orig) := by
            intro x ⟨hax, _⟩
            have hxm := (ONH.leafInterval_mem X x).mp hax
            have hle := hke_spec.1 (ONH.leafPos x) hxm.1 hxm.2
            rw [ONH.posLeaf_leafPos, hke_D0] at hle
            exact (WithTop.coe_le_coe.mpr (max_le huD0 horig_sp.1)).trans hle
          have hfuel_open : min v expiry < orig ∨ slotsLeft orig (min v expiry) (ONH.nu X) + 1 ≤ sFuel := by
            right; exact slotsFuel_ge (le_min horig_v horig_ex)
          have hclip_sub_open : ∀ w cPt, ONH.forest.IsAncestor X w → ghostOpen.clipPt w = some cPt →
              ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo := by
            intro w cPt hXw hwc lo hi hcell
            by_cases hwX : w = X
            · subst w; simp [ghostOpen] at hwc
            · simp only [ghostOpen, Function.update_of_ne hwX] at hwc
              exact hclip_sub w cPt hXw hwc lo hi hcell
          have hpot_open : evalPot ONH stOpen ghostOpen (fun w => onStack w ∨ w = X) + openBudget ONH X =
              evalPot ONH st ghost onStack := by
            unfold evalPot
            have hterm4 : (∑ w : Fin ONH.K, (match stOpen.status w with | .unopened => openBudget ONH w | _ => 0)) +
                openBudget ONH X =
                ∑ w : Fin ONH.K, (match st.status w with | .unopened => openBudget ONH w | _ => 0) := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ X)]
              conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ X)]
              have hX1 : (match stOpen.status X with | .unopened => openBudget ONH X | _ => 0) = 0 := by
                simp [stOpen]
              have hX2 : (match st.status X with | .unopened => openBudget ONH X | _ => 0) = openBudget ONH X := by
                rw [hsX]
              rw [hX1, hX2, add_zero]
              congr 1
              refine Finset.sum_congr rfl fun w hw => ?_
              have hne : w ≠ X := (Finset.mem_erase.mp hw).1
              simp [stOpen, Function.update_of_ne hne]
            have hterm5 : ∑ w : Fin ONH.K, (if onStack w ∨ w = X then 0 else liveNodePot ONH stOpen ghostOpen w) =
                ∑ w : Fin ONH.K, (if onStack w then 0 else liveNodePot ONH st ghost w) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases hwX : w = X
              · subst w; simp [liveNodePot, hsX]
              · simp only [hwX, or_false]
                split_ifs with hstW
                · rfl
                · unfold liveNodePot
                  simp only [stOpen, Function.update_of_ne hwX]
                  cases hsW : st.status w with
                  | unopened => rfl
                  | retired => rfl
                  | live slW exW psW =>
                    dsimp only
                    have hclipW : ghostOpen.clipPt w = ghost.clipPt w := Function.update_of_ne hwX _ _
                    rw [hclipW]
                    congr 2; apply List.map_congr_left; intro q hq
                    cases q with
                    | reg c =>
                      have hne : c ≠ X := fun h => by
                        subst c
                        have ⟨_, hpvW⟩ := hinv.live_valid w slW exW psW hstW hsW
                        exact hstW (hpar_on_stack w (hpvW.wf (.reg X) hq))
                      simp [piecePotBefore, Function.update_of_ne hne]
                    | unreg l r =>
                      simp [piecePotBefore, ghostOpen, hwX]
            dsimp only [stOpen, ghostOpen] at hterm4 hterm5 ⊢
            rw [show ∀ a b c d e f : ℝ, ((((a + b) + c) + d) + e) + f = (((a + b) + c) + (d + f)) + e by intros; ring]
            exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl hterm4) (by convert hterm5)
          obtain ⟨cuts', ghost', hfF, hLifeF, hBeforeF, hinvF, hgF, hcuts'_sub, hcuts'_new, hlocF, hclipF, hem_outF, htentF_le, hem_monF,
            hret_monF, hunop_monF, htentF_ge_u, hextF, hcleanF, hliveF, hX_not_unopF, hpotF⟩ :=
            visitSlots_struct_cost_protected H aux env (visitNode aux hRem) X hXI hvc hvcf hvcp u v cap cap' parentB huv hcap_le hw
              sFuel orig expiry initPieces cuts stOpen ghostOpen onStack rfl hfuel_open hinv_open hg_open hnot
              hstack_anc hstack_strict (fun _ => hclip_sub_open)
              (fun w cPt hXw hwc lo hi hcell => Or.inl (hclip_sub_open w cPt hXw hwc lo hi hcell))
              ⟨by simp [stOpen], by simp [stOpen]⟩
              hclean_open horig_ex horig_cap' horig_v (fun h => absurd h (ne_of_lt (lt_of_le_of_lt horig_sp.1 hD0v)))
              hu_lt_b hpa_open (fun cPt hc => by simp [ghostOpen] at hc) hpv_open hpg_open
              (fun c hc => by simp only [initPieces, List.mem_singleton] at hc; cases hc) hfOpen hexp
              hLifeOpen hBeforeOpen hAvailOpen (fun y hy => le_min (hCapAll y hy) (hexp y hy))
          simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, Comp.realAdd_val, Comp.realAdd_cost,
            KeyEntry.compWithTopMin_val, KeyEntry.compWithTopMin_cost, hd_pos, ↓reduceIte]
          refine ⟨cuts', ghost', hfF, hLifeF, hBeforeF, hinvF, hgF, hcuts'_sub, hcuts'_new, ?_, hclipF, hem_outF, htentF_le, hem_monF,
            ?_, ?_, htentF_ge_u, hextF, ?_, ?_, fun _ _ => hX_not_unopF, ?_⟩
          · intro w hw
            have hne : w ≠ X := fun h => hw (h ▸ ONH.forest.isAncestor_refl X)
            obtain ⟨h1, h2, h3, h4⟩ := hlocF w hw
            refine ⟨h1.trans (Function.update_of_ne hne _ _), h2.trans (Function.update_of_ne hne _ _), h3, ?_⟩
            rw [h4]; funext l r; simp [ghostOpen, hne]
          · intro w hw
            have hne : w ≠ X := fun h => by subst w; rw [hsX] at hw; cases hw
            exact hret_monF w (by dsimp only [stOpen]; rw [Function.update_of_ne hne]; exact hw)
          · intro w hw
            by_cases hne : w = X
            · subst w; exact absurd hsX hw
            · exact hunop_monF w (by dsimp only [stOpen]; rw [Function.update_of_ne hne]; exact hw)
          · intro x hact
            rcases hcleanF x hact with h1 | h2
            · exact Or.inl h1
            · cases hs' : (visitSlots aux (visitNode aux hRem) X u v cap' sFuel orig expiry initPieces stOpen).val.status X with
              | retired => exact absurd hs' (hact.2 X (ONH.forest.isAncestor_refl X) hact.1)
              | unopened => exact absurd hs' hX_not_unopF
              | live sl' ex' ps' =>
                have hv_ex : v ≤ expiry := (hliveF sl' ex' ps' hs').2.1
                rcases le_total cap (expiry : WithTop ℝ) with hce | hec
                · exact Or.inr (lt_of_le_of_lt (le_min (le_refl cap) hce) h2)
                · exact Or.inl (le_of_lt (lt_of_le_of_lt ((WithTop.coe_le_coe.mpr hv_ex).trans (le_min hec (le_refl _))) h2))
          · intro sl' ex' ps' hs'
            obtain ⟨hex_eq, hv_ex, hv_cap', hsl'_ex, hsl'_cap', hres', hsl'_v, hv_lt', hpa'⟩ := hliveF sl' ex' ps' hs'
            refine ⟨hex_eq ▸ hv_ex, hv_cap'.trans hcap_le, hex_eq ▸ hsl'_ex, hsl'_cap'.trans hcap_le, hres', hsl'_v, hv_lt',
              (fun _ _ _ hs0 => by cases hs0),
              (fun _ => by rw [hex_eq]; dsimp only [expiry]; linarith), hpa'⟩
          · -- Bound opening cost + own-slot & initial-piece potentials by `openBudget ONH X`!
            have hown_pot : (remVisits orig expiry (ONH.nu X) (ghostOpen.clipPt X).isSome : ℝ) ≤
                4 + 2 * (ONH.S X / ONH.nu X) := by
              have h1 := remVisits_le_real hnuX horig_ex (ghostOpen.clipPt X).isSome
              have h2 : (expiry - orig) / ONH.nu X < 1 + ONH.S X / ONH.nu X := by
                have hnum : expiry - orig < ONH.nu X + ONH.S X := by dsimp only [expiry]; linarith [horig_sp.2.1]
                have hdiv : (expiry - orig) / ONH.nu X < (ONH.nu X + ONH.S X) / ONH.nu X :=
                  div_lt_div_of_pos_right hnum hnuX
                rw [add_div, div_self (ne_of_gt hnuX)] at hdiv; exact hdiv
              linarith
            have hpc_pot : (initPieces.map (piecePotBefore ONH stOpen ghostOpen X orig (ghostOpen.clipPt X).isSome)).sum ≤
                4 * evalC0 := by
              simp only [initPieces, List.map_singleton, List.sum_singleton, piecePotBefore, ghostOpen,
                Function.update_self, Option.isSome_none, true_and, ↓reduceIte]
              have h1 := remVisits_le_real hnuX horig_sp.1 false
              have h2 : (D0 - orig) / ONH.nu X < 1 := (div_lt_one hnuX).mpr (by linarith [horig_sp.2.1])
              nlinarith [hC0_pos]
            have hfm_c : ((splitFindminSFM.findMin st.sfm ⟨ONH.leafLo X, hp0⟩).cost : ℝ) ≤ 5000 := by
              have := hfm.2; exact_mod_cast (show (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo X, hp0⟩).cost ≤ 5000 by omega)
            have hcd_c : ((checkDue u v cap ke.key).cost : ℝ) ≤ 4 := by exact_mod_cast hcd.2
            have horig_c : ((computeSlotOrigin D0 (ONH.S X) (ONH.nu X) parentB).cost : ℝ) ≤ 14 + 6 * (ONH.S X / ONH.nu X) :=
              horig_sp.2.2.2
            have hob : openBudget ONH X = evalC0 * (9 + 3 * (ONH.S X / ONH.nu X)) := by
              unfold openBudget; simp [hXI]
            have hdiv_nn : 0 ≤ ONH.S X / ONH.nu X := div_nonneg hSX_nn (le_of_lt hnuX)
            have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
            have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
            simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
            nlinarith [hpotF, hpot_open, hown_pot, hpc_pot, hfm_c, hcd_c, horig_c, hob, hdiv_nn, hC0_val, hκ]
      · -- Unopened leaf node `X = ONH.leaf x`, `x = ONH.rep X`!
        have hXf : ONH.isInternal X = false := by cases h : ONH.isInternal X; rfl; exact absurd h hXI
        simp only [hXf, Bool.false_eq_true, ↓reduceIte]
        have hfLeaf := visitNode_leaf_feas hf aux hRem X u v cap parentB hsX hXf
        set x := ONH.rep X
        have hleaf_x : ONH.leaf x = X := leaf_rep_eq_of_not_internal ONH hXf
        have htopLeaf : st.emitted x = ⊤ := by
          by_contra hne
          have hret := (hinv.emit_iff_leaf_ret x).mp hne
          rw [hleaf_x, hsX] at hret
          cases hret
        have hLeafPost : ProtectedLifecycle H ONH (visitNode aux (hRem + 1) X u v cap parentB st).val ∧
            ProtectedBefore H ONH (visitNode aux (hRem + 1) X u v cap parentB st).val X v := by
          rw [← hleaf_x]
          exact visitNode_leaf_protected H st aux hRem x u v cap parentB
            (by rw [hleaf_x]; exact hsX) htopLeaf hf hLife
            (by rw [hleaf_x]; exact hBefore)
            (fun hy htime => by
              rw [hleaf_x]
              exact hAvail x hy (by rw [hleaf_x]; exact ONH.forest.isAncestor_refl X) htime htopLeaf)
            (hCapAll x (by rw [hleaf_x]; exact ONH.forest.isAncestor_refl X))
        have hanc_eq : ∀ y : Fin D.N, ONH.forest.IsAncestor X (ONH.leaf y) ↔ y = x := by
          intro y
          constructor
          · intro hay
            have h1 := (ONH.leafInterval_mem X y).mp hay
            rw [← hleaf_x] at h1
            have h2 := ONH.leafInterval_leaf x
            have hpos : ONH.leafPos y = ONH.leafPos x := Fin.ext (by omega)
            simpa [ONH.posLeaf_leafPos] using congrArg ONH.posLeaf hpos
          · rintro rfl; rw [hleaf_x]; exact ONH.forest.isAncestor_refl _
        have hcd := checkDue_spec u v cap (st.tent x)
        have hx_act : ActiveUnder st X x := ⟨(hanc_eq x).mpr rfl, fun w hw1 _ => by
          rw [hinv.unopened_desc X w hsX hw1]; intro h; cases h⟩
        simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        cases hoz : (checkDue u v cap (st.tent x)).val with
        | none =>
          simp only [Comp.pure_val, Comp.pure_cost]
          have htx_ge_u : (u : WithTop ℝ) ≤ st.tent x := hclean x hx_act
          have htx_big : (v : WithTop ℝ) ≤ st.tent x ∨ cap < st.tent x := by
            cases htx : st.tent x with
            | top => exact Or.inl le_top
            | coe z =>
              have huz : u ≤ z := WithTop.coe_le_coe.mp (htx ▸ htx_ge_u)
              have hnotd : ¬ (u ≤ z ∧ z < v ∧ (z : WithTop ℝ) ≤ cap) := by
                rintro ⟨h1, h2, h3⟩; have hs := (hcd.1 z).mpr ⟨htx, h1, h2, h3⟩; rw [hoz] at hs; cases hs
              by_cases hzv : z < v
              · right; by_contra hle; push Not at hle; exact hnotd ⟨huz, hzv, hle⟩
              · left; exact WithTop.coe_le_coe.mpr (not_lt.mp hzv)
          have hcheck : (checkDue u v cap (st.tent (ONH.rep X))).val = none := hoz
          have hPLeaf : ProtectedLifecycle H ONH st ∧ ProtectedBefore H ONH st X v := by
            simpa only [visitNode, Comp.bind_val', Comp.emit_val, hsX, hXf, Bool.false_eq_true,
              ↓reduceIte, hcheck, Comp.pure_val] using hLeafPost
          refine ⟨cuts, ghost, hf, hPLeaf.1, hPLeaf.2, hinv, hg, Finset.Subset.refl _, fun _ h => Or.inl h,
            fun _ _ => ⟨trivial, rfl, rfl, rfl⟩,
            fun w cPt hXw hwc lo hi hcell => Or.inl (hclip_sub w cPt hXw hwc lo hi hcell),
            fun _ _ => trivial, fun _ => le_refl _, fun _ _ h => h, fun _ h => h, fun _ h => h,
            fun _ _ h _ => h, extDecrease_refl ONH X u st,
            (fun y ⟨hay, _⟩ => by rw [(hanc_eq y).mp hay]; exact htx_big),
            (fun _ _ _ hs => by rw [hsX] at hs; cases hs),
            (fun _ ⟨y, hay, z, hty, huz, hzv, hzcap⟩ => by
              exfalso; rw [(hanc_eq y).mp hay] at hty
              rcases htx_big with h1 | h2
              · exact not_lt_of_ge (WithTop.coe_le_coe.mp (h1.trans (le_of_eq hty))) hzv
              · exact not_lt_of_ge hzcap (lt_of_lt_of_le h2 (le_of_eq hty))),
            by have hcd_c : ((checkDue u v cap (st.tent x)).cost : ℝ) ≤ 4 := by exact_mod_cast hcd.2
               push_cast; linarith⟩
        | some d =>
          -- Emit leaf `x` at `d ∈ [u, v)`, `d ≤ cap`, retire `X`, and relax `D.outAdj x`!
          obtain ⟨htx_d, hud, hdv, hdcap⟩ := (hcd.1 d).mp hoz
          have hx_not_emit : st.emitted x = ⊤ := by
            by_contra hne
            have hret := (hinv.emit_iff_leaf_ret x).mp hne
            rw [hleaf_x, hsX] at hret; cases hret
          set st1 : EvalState ONH hN :=
            { st with
              emitted := Function.update st.emitted x (d : WithTop ℝ)
              status := Function.update st.status X .retired }
          have hpar_on_stack : ∀ P, ONH.forest.parent X = some P → onStack P := fun P hp =>
            hstack_anc P (ONH.forest.isAncestor_parent hp) (fun h => by have := ONH.forest.depth_parent X P hp; rw [h] at this; omega)
          have hg1 : GhostInv ONH st1 ghost onStack := by
            refine ⟨fun u' w hu' hpw => ?_, fun Y slY exY psY hnotY hsY => ?_⟩
            · have huX : u' ≠ X := fun h => by subst u'; simp [st1] at hu'
              dsimp only [st1] at hu'; rw [Function.update_of_ne huX] at hu'
              exact hg.unop_not_regd u' w hu' hpw
            · have hYX : Y ≠ X := fun h => by subst Y; simp [st1] at hsY
              dsimp only [st1] at hsY; rw [Function.update_of_ne hYX] at hsY
              obtain ⟨h1, h1b, h2, h3, h3b, h4⟩ := hg.live_ghost Y slY exY psY hnotY hsY
              have hnot_par : ONH.forest.parent X ≠ some Y := fun hp => hnotY (hpar_on_stack Y hp)
              have hch_ne_X : ∀ c, .reg c ∈ psY → c ≠ X := fun c hc h => by
                subst c
                have ⟨_, hpvY⟩ := hinv.live_valid Y slY exY psY hnotY hsY
                exact hnot_par (hpvY.wf (.reg X) hc)
              refine ⟨h1, h1b, ⟨fun c hc => by dsimp only [st1]; rw [Function.update_of_ne (hch_ne_X c hc)]; exact h2.1 c hc, h2.2⟩,
                h3, fun c hc slc exc psc hsc => h3b c hc slc exc psc (by dsimp only [st1] at hsc; rwa [Function.update_of_ne (hch_ne_X c hc)] at hsc),
                fun P slP expP psP hnotP hp hP => by
                  have hPX : P ≠ X := fun h => by subst P; simp [st1] at hP
                  dsimp only [st1] at hP; rw [Function.update_of_ne hPX] at hP
                  exact h4 P slP expP psP hnotP hp hP⟩
          have hpot1 : evalPot ONH st1 ghost onStack + evalC0 * (1 + ((D.outAdj x).length : ℝ)) =
              evalPot ONH st ghost onStack := by
            unfold evalPot
            have hterm2 :
                (∑ y : Fin D.N, (if st1.emitted y = ⊤ then evalC0 * (1 + ((D.outAdj y).length : ℝ)) else 0)) +
                evalC0 * (1 + ((D.outAdj x).length : ℝ)) =
                ∑ y : Fin D.N, (if st.emitted y = ⊤ then evalC0 * (1 + ((D.outAdj y).length : ℝ)) else 0) := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
              conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
              have hx1 : (if st1.emitted x = ⊤ then evalC0 * (1 + ((D.outAdj x).length : ℝ)) else 0) = 0 := by
                simp [st1]
              have hx2 : (if st.emitted x = ⊤ then evalC0 * (1 + ((D.outAdj x).length : ℝ)) else 0) =
                  evalC0 * (1 + ((D.outAdj x).length : ℝ)) := by rw [hx_not_emit]; simp
              rw [hx1, hx2, add_zero]
              congr 1
              refine Finset.sum_congr rfl fun y hy => ?_
              have hne : y ≠ x := (Finset.mem_erase.mp hy).1
              simp [st1, Function.update_of_ne hne]
            have hterm4 :
                ∑ w : Fin ONH.K, (match st1.status w with | .unopened => openBudget ONH w | _ => 0) =
                ∑ w : Fin ONH.K, (match st.status w with | .unopened => openBudget ONH w | _ => 0) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases hwX : w = X
              · subst w; simp [st1, hsX, openBudget, hXf]
              · simp [st1, Function.update_of_ne hwX]
            have hterm5 :
                ∑ w : Fin ONH.K, (if onStack w then 0 else liveNodePot ONH st1 ghost w) =
                ∑ w : Fin ONH.K, (if onStack w then 0 else liveNodePot ONH st ghost w) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              split_ifs with hstW
              · rfl
              · by_cases hwX : w = X
                · subst w; simp [liveNodePot, st1, hsX]
                · unfold liveNodePot
                  simp only [st1, Function.update_of_ne hwX]
                  cases hsW : st.status w with
                  | unopened => rfl
                  | retired => rfl
                  | live slW exW psW =>
                    dsimp only
                    congr 2; apply List.map_congr_left; intro q hq
                    cases q with
                    | reg c =>
                      have hne : c ≠ X := fun h => by
                        subst c
                        have ⟨_, hpvW⟩ := hinv.live_valid w slW exW psW hstW hsW
                        exact hstW (hpar_on_stack w (hpvW.wf (.reg X) hq))
                      simp [piecePotBefore, Function.update_of_ne hne]
                    | unreg l r => rfl
            dsimp only [st1] at hterm2 hterm4 hterm5 ⊢
            rw [show ∀ a b c d e f : ℝ, ((((a + b) + c) + d) + e) + f = (((a + (b + f)) + c) + d) + e by intros; ring]
            exact congrArg₂ (· + ·)
              (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (by convert hterm2)) rfl) hterm4) hterm5
          have hrel := relaxOutAdj_raw X x ((hanc_eq x).mpr rfl) u d hud (D.outAdj x) cuts st1 ghost onStack
            hinv.vc hinv.sfm_valid hg1 (fun _ h => h)
          set st2 := (relaxOutAdj d (D.outAdj x) st1).val
          have hinv2 : StructInv ONH cuts st2 onStack :=
            { vc := hinv.vc
              sfm_valid := hrel.1
              emit_iff_leaf_ret := fun y => by
                rw [hrel.2.1, hrel.2.2.1]
                by_cases hyx : y = x
                · subst hyx; simp [st1, hleaf_x]
                · have hne : ONH.leaf y ≠ X := fun h => hyx ((hanc_eq y).mp (h ▸ ONH.forest.isAncestor_refl X))
                  simp only [st1, Function.update_of_ne hyx, Function.update_of_ne hne]
                  exact hinv.emit_iff_leaf_ret y
              emit_relaxed := fun y dy hy e he => by
                rw [hrel.2.1] at hy
                by_cases hyx : y = x
                · subst hyx
                  simp only [st1, Function.update_self, WithTop.coe_inj] at hy
                  subst hy
                  exact hrel.2.2.2.2.1 e he
                · simp only [st1, Function.update_of_ne hyx] at hy
                  rcases hinv.emit_relaxed y dy hy e he with h1 | h2
                  · left; rw [hrel.2.1]
                    by_cases hde : D.dst e = x
                    · rw [hde]; simp [st1]
                    · simp [st1, Function.update_of_ne hde, h1]
                  · exact Or.inr ((hrel.2.2.2.1 (D.dst e)).trans h2)
              leaf_never_live := fun y sl ex ps => by
                rw [hrel.2.2.1]
                by_cases hyx : y = x
                · subst hyx; simp [st1, hleaf_x]
                · have hne : ONH.leaf y ≠ X := fun h => hyx ((hanc_eq y).mp (h ▸ ONH.forest.isAncestor_refl X))
                  dsimp only [st1]; rw [Function.update_of_ne hne]; exact hinv.leaf_never_live y sl ex ps
              unopened_desc := fun u' w hu' haw => by
                rw [hrel.2.2.1] at hu' ⊢
                have huX : u' ≠ X := fun h => by subst u'; simp [st1] at hu'
                dsimp only [st1] at hu' ⊢; rw [Function.update_of_ne huX] at hu'
                by_cases hwX : w = X
                · subst w; exact absurd hu' (hanc_not_unop u' haw huX)
                · rw [Function.update_of_ne hwX]; exact hinv.unopened_desc u' w hu' haw
              root_unopened_exact := fun r hr hru => by
                rw [hrel.2.2.1] at hru
                have hrX : r ≠ X := fun h => by subst r; simp [st1] at hru
                dsimp only [st1] at hru; rw [Function.update_of_ne hrX] at hru
                exact hinv.root_unopened_exact r hr hru
              live_valid := fun Y slY exY psY hnotY hsY => by
                rw [hrel.2.2.1] at hsY
                have hYX : Y ≠ X := fun h => by subst Y; simp [st1] at hsY
                dsimp only [st1] at hsY; rw [Function.update_of_ne hYX] at hsY
                have ⟨hYI, hpvY⟩ := hinv.live_valid Y slY exY psY hnotY hsY
                have hnot_par : ONH.forest.parent X ≠ some Y := fun hp => hnotY (hpar_on_stack Y hp)
                have hchild_ne : ∀ c, ONH.forest.parent c = some Y → c ≠ X := fun c hc h => by subst c; exact hnot_par hc
                refine ⟨hYI, ⟨hpvY.wf, hpvY.ordered, ?_, ?_, ?_⟩⟩
                · intro l r hm
                  have h0 := hpvY.unreg_exact l r hm
                  refine ⟨h0.1, fun k hk hk1 hk2 => ?_⟩
                  have hpk := (ONH.childOrder_mem Y _).mp (List.getElem_mem hk)
                  rw [hrel.2.2.1]; dsimp only [st1]; rw [Function.update_of_ne (hchild_ne _ hpk)]; exact h0.2 k hk hk1 hk2
                · intro c hm hcu
                  have hpc := hpvY.wf (.reg c) hm
                  rw [hrel.2.2.1] at hcu; dsimp only [st1] at hcu; rw [Function.update_of_ne (hchild_ne c hpc)] at hcu
                  exact hpvY.reg_exact c hm hcu
                · intro c hpc
                  rw [hrel.2.2.1]; dsimp only [st1]; rw [Function.update_of_ne (hchild_ne c hpc)]; exact hpvY.cover c hpc }
          simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
          have hcheck : (checkDue u v cap (st.tent (ONH.rep X))).val = some d := hoz
          have hfFinal : FeasInv ONH H.sources (relaxOutAdj d (D.outAdj x) st1).val := by
            simpa only [visitNode, Comp.bind_val', Comp.emit_val, hsX, hXf, Bool.false_eq_true,
              ↓reduceIte, hcheck, Comp.emitN_val] using hfLeaf
          have hPFinal : ProtectedLifecycle H ONH (relaxOutAdj d (D.outAdj x) st1).val ∧
              ProtectedBefore H ONH (relaxOutAdj d (D.outAdj x) st1).val X v := by
            simpa only [visitNode, Comp.bind_val', Comp.emit_val, hsX, hXf, Bool.false_eq_true,
              ↓reduceIte, hcheck, Comp.emitN_val] using hLeafPost
          refine ⟨cuts, ghost, hfFinal, hPFinal.1, hPFinal.2, hinv2, hrel.2.2.2.2.2.2.2.1, Finset.Subset.refl _, fun _ h => Or.inl h,
            ?_, fun w cPt hXw hwc lo hi hcell => Or.inl (hclip_sub w cPt hXw hwc lo hi hcell),
            ?_, hrel.2.2.2.1, ?_, ?_, ?_, ?_, hrel.2.2.2.2.2.2.1,
            fun y ⟨hay, hact⟩ => absurd (by rw [hrel.2.2.1]; simp [st1]) (hact X (ONH.forest.isAncestor_refl X) hay),
            (fun _ _ _ hs => by rw [hrel.2.2.1] at hs; simp [st1] at hs),
            (fun _ _ => by rw [hrel.2.2.1]; simp [st1]), ?_⟩
          · intro w hw
            have hne : w ≠ X := fun h => hw (h ▸ ONH.forest.isAncestor_refl X)
            exact ⟨by rw [hrel.2.2.1]; dsimp only [st1]; rw [Function.update_of_ne hne], rfl, rfl, rfl⟩
          · intro y hy
            have hne : y ≠ x := fun h => hy ((hanc_eq y).mpr h)
            rw [hrel.2.1]; dsimp only [st1]; rw [Function.update_of_ne hne]
          · intro y dy hy
            rw [hrel.2.1]; dsimp only [st1]
            by_cases hyx : y = x
            · subst hyx; rw [hx_not_emit] at hy; cases hy
            · rw [Function.update_of_ne hyx]; exact hy
          · intro w hw
            rw [hrel.2.2.1]; dsimp only [st1]
            by_cases hwX : w = X
            · subst w; simp
            · rw [Function.update_of_ne hwX]; exact hw
          · intro w hw
            rw [hrel.2.2.1]; dsimp only [st1]
            by_cases hwX : w = X
            · subst w; simp
            · rw [Function.update_of_ne hwX]; exact hw
          · intro y u0 hu0 hle
            exact hrel.2.2.2.2.2.1 y u0 hu0 (fun e he _ => by linarith [D.len_nonneg e])
          · have hcd_c : ((checkDue u v cap (st.tent x)).cost : ℝ) ≤ 4 := by exact_mod_cast hcd.2
            have hrel_c : ((relaxOutAdj d (D.outAdj x) st1).cost : ℝ) ≤ 5015 * ((D.outAdj x).length : ℝ) := by
              exact_mod_cast hrel.2.2.2.2.2.2.2.2.2.1
            have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
            have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
            have hlen_nn : (0 : ℝ) ≤ ((D.outAdj x).length : ℝ) := Nat.cast_nonneg _
            simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
            nlinarith [hrel.2.2.2.2.2.2.2.2.1, hpot1, hcd_c, hrel_c, hC0_val, hlen_nn]

theorem visitNode_protected {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (H : SeededOrderedHierarchy D)
    (aux : EvalAux ONH) (env : ClipEnv ONH) :
    ∀ (hRem : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
      (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
      (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
      ONH.K - ONH.forest.depth X ≤ hRem →
      u < v →
      StructInv ONH cuts st onStack →
      GhostInv ONH st ghost onStack →
      ¬ onStack X →
      (∀ A, ONH.forest.IsAncestor A X → A ≠ X → onStack A) →
      (∀ A, ONH.forest.IsAncestor A X → A ≠ X → st.status A ≠ .unopened) →
      (∀ w, ONH.forest.IsAncestor X w → w ≠ X → ¬ onStack w) →
      (∀ w cPt, ONH.forest.IsAncestor X w → ghost.clipPt w = some cPt →
        ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo) →
      CleanBefore st X u →
      ValidWindow env v cap parentB →
      (∀ sl ex ps, st.status X = .live sl ex ps →
        ParentAlign ONH X sl ex parentB ∧ (ghost.clipPt X).getD sl = u ∧ (u : WithTop ℝ) ≤ cap) →
      (st.status X = .unopened → ExactInterval D.N cuts (ONH.leafLo X) (ONH.leafHi X)) →
      FeasInv ONH H.sources st →
      ProtectedLifecycle H ONH st →
      ProtectedBefore H ONH st X u →
      (∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
        targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) → st.emitted y = ⊤ →
        Nonempty (AvailableSuffix H st X y)) →
      (∀ y, ONH.forest.IsAncestor X (ONH.leaf y) →
        targetDist phys H.sources (D.proj y) ≤ cap) →
      ProtectedLifecycle H ONH (visitNode aux hRem X u v cap parentB st).val ∧
      ProtectedBefore H ONH (visitNode aux hRem X u v cap parentB st).val X v := by
  intro hRem X u v cap parentB cuts st ghost onStack _ hrem huv hinv hg hnot hstack_anc hanc_not_unop
    hstack_strict hclip_sub hclean hw hlive_pre hopen_ex hf hLife hBefore hAvail hCapAll
  obtain ⟨_, _, _, hLifeF, hBeforeF, _⟩ := (visitNode_struct_cost_protected H aux env hRem X u v cap parentB
    cuts st ghost onStack hrem huv hinv hg hnot hstack_anc hanc_not_unop hstack_strict
    hclip_sub hclean hw hlive_pre hopen_ex hf hLife hBefore hAvail hCapAll).ex
  exact ⟨hLifeF, hBeforeF⟩

end SSSP.Evaluation
