import SSSP.Evaluation.LoggedInvariant
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem scanZipperLogged_bounded_invariant {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (lower upper : ℝ)
    (logged : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (P : LoggedState ONH hN → Prop)
    (hchild : ∀ c u v cap p s, lower ≤ u → v ≤ upper → P s → P (logged c u v cap p s).val)
    (hsplit : ∀ X b z lo hi x st events, P (st, events) →
      P ((splitRunAt aux X b z lo hi x st).val.2, events))
    (X : Fin ONH.K) (b u v : ℝ) (cap : WithTop ℝ) (hlower : lower ≤ u) (hupper : v ≤ upper) :
    ∀ fuel doneRev todo s, P s →
      P (scanZipperLogged aux logged X b u v cap fuel doneRev todo s).val.2 := by
  intro fuel
  induction fuel with
  | zero => intro doneRev todo s hp; exact hp
  | succ fuel ih =>
    intro doneRev todo s hp
    rcases s with ⟨st, events⟩
    cases todo with
    | nil => exact hp
    | cons piece rest =>
      cases piece with
      | unreg lo hi =>
        simp only [scanZipperLogged, Comp.bind_val']
        cases hquery : (queryRunMin aux X lo st).val with
        | none => exact ih _ _ (st, events) hp
        | some ke =>
          simp only [Comp.bind_val']
          cases hdue : (checkDue u v cap ke.key).val with
          | none => exact ih _ _ (st, events) hp
          | some z =>
            simp only [Comp.bind_val', Comp.emit_val]
            exact ih _ _ _ (hsplit X b z lo hi (ONH.posLeaf ke.idx) st events hp)
      | reg c =>
        simp only [scanZipperLogged, Comp.bind_val', Comp.emit_val]
        have hc := hchild c u v cap (some b) (st, events) hlower hupper hp
        cases (logged c u v cap (some b) (st, events)).val.1.status c <;>
          exact ih _ _ _ hc

theorem visitSlotsLogged_bounded_invariant {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (lower upper : ℝ)
    (logged : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (P : LoggedState ONH hN → Prop)
    (hchild : ∀ c u v cap p s, lower ≤ u → v ≤ upper → P s → P (logged c u v cap p s).val)
    (hsplit : ∀ X b z lo hi x st events, P (st, events) →
      P ((splitRunAt aux X b z lo hi x st).val.2, events))
    (hwrite : ∀ X newStatus st events, newStatus ≠ .unopened → P (st, events) →
      P ({st with status := Function.update st.status X newStatus}, events))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (hlower : lower ≤ u) (hupper : v ≤ upper) :
    ∀ fuel lo expiry pieces s, P s →
      P (visitSlotsLogged aux logged X u v cap fuel lo expiry pieces s).val := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo expiry pieces s hp
    rcases s with ⟨st, events⟩
    exact hwrite X (.live lo expiry pieces) st events (by intro h; cases h) hp
  | succ fuel ih =>
    intro lo expiry pieces s hp
    rcases s with ⟨st, events⟩
    cases pieces with
    | nil => exact hwrite X .retired st events (by intro h; cases h) hp
    | cons p ps =>
      simp only [visitSlotsLogged, Comp.bind_val']
      by_cases hg : ((Comp.realLt lo v).val && (KeyEntry.compWithTopLe (lo : WithTop ℝ) cap).val) = true
      · simp only [hg, ↓reduceIte, Comp.bind_val', Comp.realAdd_val, Comp.realMax_val, Comp.realMin_val]
        generalize heq : (scanZipperLogged aux logged X (lo + ONH.nu X) (max u lo)
          (min v (lo + ONH.nu X)) cap (4 * aux.childLen X + 2) [] (p :: ps) (st, events)).val = res
        have hp1 := scanZipperLogged_bounded_invariant aux lower upper logged P hchild hsplit X (lo + ONH.nu X)
          (max u lo) (min v (lo + ONH.nu X)) cap
          (hlower.trans (le_max_left _ _)) ((min_le_left _ _).trans hupper)
          (4 * aux.childLen X + 2) [] (p :: ps) (st, events) hp
        rw [heq] at hp1
        rcases res with ⟨pieces', st', events'⟩
        dsimp only at hp1 ⊢
        cases pieces' with
        | nil => exact hwrite X .retired st' events' (by intro h; cases h) hp1
        | cons p' ps' =>
          split_ifs
          · exact hwrite X .retired st' events' (by intro h; cases h) hp1
          · simp only [Comp.bind_val']
            split_ifs
            · exact ih _ _ _ _ hp1
            · exact hwrite X (.live lo expiry (p' :: ps')) st' events' (by intro h; cases h) hp1
      · simpa only [hg, Bool.false_eq_true, ↓reduceIte, Comp.emit_val] using
          hwrite X (.live lo expiry (p :: ps)) st events (by intro h; cases h) hp

/-- Every fresh leaf event is emitted inside the visit's half-open window. -/
theorem visitNodeLogged_events_window {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (lower upper : ℝ) :
    ∀ (fuel : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (p : Option ℝ)
      (st : EvalState ONH hN) (events : EmissionLog D),
      lower ≤ u → v ≤ upper →
      (∀ x d, (x,d) ∈ events → lower ≤ d ∧ d < upper) →
      ∀ x d, (x,d) ∈ (visitNodeLogged aux fuel X u v cap p (st,events)).val.2 →
        lower ≤ d ∧ d < upper := by
  intro fuel
  induction fuel with
  | zero => intro X u v cap p st events hl hr hi; exact hi
  | succ fuel ih =>
    intro X u v cap p st events hl hr hi
    let P : LoggedState ONH hN → Prop := fun s =>
      ∀ x d, (x,d) ∈ s.2 → lower ≤ d ∧ d < upper
    have hc : ∀ c uc vc capc pc s, lower ≤ uc → vc ≤ upper →
        P s → P (visitNodeLogged aux fuel c uc vc capc pc s).val := by
      intro c uc vc capc pc s huc hvc hp
      exact ih c uc vc capc pc s.1 s.2 huc hvc hp
    have hsp : ∀ X b z lo hi x st events, P (st,events) →
        P ((splitRunAt aux X b z lo hi x st).val.2,events) := by
      intro X b z lo hi x st events hp; exact hp
    have hwr : ∀ X newStatus st events, newStatus ≠ .unopened → P (st,events) →
        P ({st with status := Function.update st.status X newStatus},events) := by
      intro X status st events hne hp; exact hp
    simp only [visitNodeLogged,Comp.bind_val',Comp.emit_val]
    cases hs : st.status X with
    | retired => exact hi
    | live lo expiry pieces =>
      simp only [Comp.bind_val',KeyEntry.compWithTopMin_val]
      exact visitSlotsLogged_bounded_invariant aux lower upper _ P hc hsp hwr X u v _ hl hr
        _ lo expiry pieces (st,events) hi
    | unopened =>
      by_cases hXI : ONH.isInternal X = true
      · simp only [hXI,↓reduceIte]
        by_cases hp : ONH.leafLo X < D.N
        · simp only [hp,↓reduceDIte,Comp.bind_val']
          cases hdue : (checkDue u v cap (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo X,hp⟩).val.key).val with
          | none => exact hi
          | some d0 =>
            simp only [Comp.bind_val',Comp.realAdd_val,KeyEntry.compWithTopMin_val,Comp.emit_val]
            apply visitSlotsLogged_bounded_invariant aux lower upper _ P hc hsp hwr X u v _ hl hr
            exact hi
        · simpa only [hp,↓reduceDIte,Comp.pure_val] using hi
      · have hfalse : ONH.isInternal X = false := Bool.eq_false_iff.mpr hXI
        simp only [hfalse,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val]
        cases hdue : (checkDue u v cap (st.tent (ONH.rep X))).val with
        | none => exact hi
        | some d =>
          simp only [Comp.bind_val',Comp.emitN_val,Comp.emit_val]
          intro x z hm
          rcases List.mem_cons.mp hm with heq | hm
          · cases heq
            have hd := ((checkDue_spec u v cap (st.tent (ONH.rep X))).1 d).mp hdue
            exact ⟨hl.trans hd.2.1,hd.2.2.1.trans_le hr⟩
          · exact hi x z hm

end SSSP.Evaluation
