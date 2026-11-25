import SSSP.Evaluation.LoggedEvaluator

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem scanZipperLogged_projection {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (plain : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN))
    (logged : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (hrefine : ∀ c u v cap p st events,
      (logged c u v cap p (st, events)).val.1 = (plain c u v cap p st).val)
    (X : Fin ONH.K) (b u v : ℝ) (cap : WithTop ℝ) :
    ∀ fuel doneRev todo st events,
      let res := (scanZipperLogged aux logged X b u v cap fuel doneRev todo (st, events)).val
      (res.1, res.2.1) = (scanZipper aux plain X b u v cap fuel doneRev todo st).val := by
  intro fuel
  induction fuel with
  | zero => intro doneRev todo st events; rfl
  | succ fuel ih =>
    intro doneRev todo st events
    cases todo with
    | nil => rfl
    | cons piece rest =>
      cases piece with
      | unreg lo hi =>
        simp only [scanZipperLogged, scanZipper, Comp.bind_val']
        cases hquery : (queryRunMin aux X lo st).val with
        | none => exact ih _ _ st events
        | some ke =>
          simp only [Comp.bind_val']
          cases hdue : (checkDue u v cap ke.key).val with
          | none => exact ih _ _ st events
          | some z =>
            simp only [Comp.bind_val', Comp.emit_val]
            generalize hs : (splitRunAt aux X b z lo hi (ONH.posLeaf ke.idx) st).val = p
            rcases p with ⟨newPieces, st'⟩
            exact ih _ _ st' events
      | reg c =>
        simp only [scanZipperLogged, scanZipper, Comp.bind_val', Comp.emit_val]
        generalize heq : (logged c u v cap (some b) (st, events)).val = s'
        have hp := hrefine c u v cap (some b) st events
        rw [heq] at hp
        rw [← hp]
        cases s'.1.status c <;> exact ih _ _ s'.1 s'.2

theorem visitSlotsLogged_projection {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (plain : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN))
    (logged : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (hrefine : ∀ c u v cap p st events,
      (logged c u v cap p (st, events)).val.1 = (plain c u v cap p st).val)
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) :
    ∀ fuel lo expiry pieces st events,
      (visitSlotsLogged aux logged X u v cap fuel lo expiry pieces (st, events)).val.1 =
        (visitSlots aux plain X u v cap fuel lo expiry pieces st).val := by
  intro fuel
  induction fuel with
  | zero => intro lo expiry pieces st events; rfl
  | succ fuel ih =>
    intro lo expiry pieces st events
    cases pieces with
    | nil => rfl
    | cons p ps =>
      simp only [visitSlotsLogged, visitSlots, Comp.bind_val']
      by_cases hg : ((Comp.realLt lo v).val && (KeyEntry.compWithTopLe (lo : WithTop ℝ) cap).val) = true
      · simp only [hg, ↓reduceIte, Comp.bind_val', Comp.realAdd_val, Comp.realMax_val, Comp.realMin_val]
        generalize heq : (scanZipperLogged aux logged X (lo + ONH.nu X) (max u lo)
          (min v (lo + ONH.nu X)) cap (4 * aux.childLen X + 2) [] (p :: ps) (st, events)).val = res
        have hp := scanZipperLogged_projection aux plain logged hrefine X (lo + ONH.nu X)
          (max u lo) (min v (lo + ONH.nu X)) cap (4 * aux.childLen X + 2) [] (p :: ps) st events
        rw [heq] at hp
        rw [← hp]
        rcases res with ⟨pieces', st', events'⟩
        dsimp only
        cases pieces' with
        | nil => rfl
        | cons p' ps' =>
          split_ifs
          · rfl
          · simp only [Comp.bind_val']
            split_ifs
            · exact ih _ _ _ st' events'
            · rfl
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Comp.emit_val]

theorem visitNodeLogged_projection {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N} (aux : EvalAux ONH) :
    ∀ (fuel : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (p : Option ℝ)
      (st : EvalState ONH hN) (events : EmissionLog D),
      (visitNodeLogged aux fuel X u v cap p (st, events)).val.1 =
        (visitNode aux fuel X u v cap p st).val := by
  intro fuel
  induction fuel with
  | zero => intro X u v cap p st events; rfl
  | succ fuel ih =>
    intro X u v cap p st events
    simp only [visitNodeLogged, visitNode, Comp.bind_val', Comp.emit_val]
    cases hs : st.status X with
    | retired => rfl
    | live lo expiry pieces =>
      simp only [Comp.bind_val', KeyEntry.compWithTopMin_val]
      exact visitSlotsLogged_projection aux (visitNode aux fuel) (visitNodeLogged aux fuel)
        ih X u v _ _ lo expiry pieces st events
    | unopened =>
      by_cases hXI : ONH.isInternal X = true
      · simp only [hXI, ↓reduceIte]
        by_cases hp : ONH.leafLo X < D.N
        · simp only [hp, ↓reduceDIte]
          simp only [Comp.bind_val']
          cases hdue : (checkDue u v cap (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo X, hp⟩).val.key).val with
          | none => rfl
          | some d0 =>
            simp only [Comp.bind_val', Comp.realAdd_val, KeyEntry.compWithTopMin_val, Comp.emit_val]
            exact visitSlotsLogged_projection aux (visitNode aux fuel) (visitNodeLogged aux fuel)
              ih X u v _ _ _ _ _ _ events
        · simp only [hp, ↓reduceDIte, Comp.pure_val]
      · have hfalse : ONH.isInternal X = false := by cases h : ONH.isInternal X <;> simp_all
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hdue : (checkDue u v cap (st.tent (ONH.rep X))).val with
        | none => rfl
        | some d => simp only [Comp.bind_val', Comp.emitN_val, Comp.emit_val]

end SSSP.Evaluation
