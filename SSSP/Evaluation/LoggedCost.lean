import SSSP.Evaluation.LoggedProjection

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem scanZipperLogged_cost_le {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (plain : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN))
    (logged : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (hrefine : ∀ c u v cap p st events,
      (logged c u v cap p (st, events)).val.1 = (plain c u v cap p st).val)
    (hcost : ∀ c u v cap p st events,
      (logged c u v cap p (st, events)).cost ≤ 2 * (plain c u v cap p st).cost)
    (X : Fin ONH.K) (b u v : ℝ) (cap : WithTop ℝ) :
    ∀ fuel doneRev todo st events,
      (scanZipperLogged aux logged X b u v cap fuel doneRev todo (st, events)).cost ≤
        2 * (scanZipper aux plain X b u v cap fuel doneRev todo st).cost := by
  intro fuel
  induction fuel with
  | zero => intro doneRev todo st events; simp only [scanZipperLogged, scanZipper, Comp.pure_cost, mul_zero, le_refl]
  | succ fuel ih =>
    intro doneRev todo st events
    cases todo with
    | nil => simp only [scanZipperLogged, scanZipper, Comp.pure_cost, mul_zero, le_refl]
    | cons piece rest =>
      cases piece with
      | unreg lo hi =>
        simp only [scanZipperLogged, scanZipper, Comp.bind_cost']
        cases hquery : (queryRunMin aux X lo st).val with
        | none => have hc := ih (.unreg lo hi :: doneRev) rest st events; (try dsimp only at *); omega
        | some ke =>
          simp only [Comp.bind_cost']
          cases hdue : (checkDue u v cap ke.key).val with
          | none => have hc := ih (.unreg lo hi :: doneRev) rest st events; (try dsimp only at *); omega
          | some z =>
            simp only [Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
            generalize hs : (splitRunAt aux X b z lo hi (ONH.posLeaf ke.idx) st).val = p
            rcases p with ⟨newPieces, st'⟩
            have hc := ih doneRev (newPieces ++ rest) st' events
            try dsimp only at *
            omega
      | reg c =>
        simp only [scanZipperLogged, scanZipper, Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        generalize heq : (logged c u v cap (some b) (st, events)).val = s'
        rcases s' with ⟨sstate, logs⟩
        have hp := hrefine c u v cap (some b) st events
        have hc := hcost c u v cap (some b) st events
        rw [heq] at hp
        rw [← hp]
        cases hs : sstate.status c with
        | retired => have hrec := ih doneRev rest sstate logs; (try dsimp only at *); omega
        | unopened => have hrec := ih (.reg c :: doneRev) rest sstate logs; (try dsimp only at *); omega
        | live lo ex ps => have hrec := ih (.reg c :: doneRev) rest sstate logs; (try dsimp only at *); omega

theorem visitSlotsLogged_cost_le {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (plain : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN))
    (logged : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (hrefine : ∀ c u v cap p st events,
      (logged c u v cap p (st, events)).val.1 = (plain c u v cap p st).val)
    (hcost : ∀ c u v cap p st events,
      (logged c u v cap p (st, events)).cost ≤ 2 * (plain c u v cap p st).cost)
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) :
    ∀ fuel lo expiry pieces st events,
      (visitSlotsLogged aux logged X u v cap fuel lo expiry pieces (st, events)).cost ≤
        2 * (visitSlots aux plain X u v cap fuel lo expiry pieces st).cost := by
  intro fuel
  induction fuel with
  | zero => intro lo expiry pieces st events; simp only [visitSlotsLogged, visitSlots, Comp.emit_cost]; (try dsimp only at *); omega
  | succ fuel ih =>
    intro lo expiry pieces st events
    cases pieces with
    | nil => simp only [visitSlotsLogged, visitSlots, Comp.emit_cost]; (try dsimp only at *); omega
    | cons p ps =>
      simp only [visitSlotsLogged, visitSlots, Comp.bind_cost']
      by_cases hg : ((Comp.realLt lo v).val && (KeyEntry.compWithTopLe (lo : WithTop ℝ) cap).val) = true
      · simp only [hg, ↓reduceIte, Comp.bind_cost', Comp.realAdd_val, Comp.realMax_val, Comp.realMin_val]
        generalize heq : (scanZipperLogged aux logged X (lo + ONH.nu X) (max u lo)
          (min v (lo + ONH.nu X)) cap (4 * aux.childLen X + 2) [] (p :: ps) (st, events)).val = res
        have hp := scanZipperLogged_projection aux plain logged hrefine X (lo + ONH.nu X)
          (max u lo) (min v (lo + ONH.nu X)) cap (4 * aux.childLen X + 2) [] (p :: ps) st events
        have hc := scanZipperLogged_cost_le aux plain logged hrefine hcost X (lo + ONH.nu X)
          (max u lo) (min v (lo + ONH.nu X)) cap (4 * aux.childLen X + 2) [] (p :: ps) st events
        rw [heq] at hp
        rw [← hp]
        rcases res with ⟨pieces', st', events'⟩
        dsimp only
        cases pieces' with
        | nil => simp only [Comp.emit_cost]; (try dsimp only at *); omega
        | cons p' ps' =>
          split_ifs
          · simp only [Comp.emit_cost]; (try dsimp only at *); omega
          · simp only [Comp.bind_cost']
            split_ifs
            · have hrec := ih (lo + ONH.nu X) expiry (p' :: ps') st' events'; (try dsimp only at *); omega
            · simp only [Comp.emit_cost]; (try dsimp only at *); omega
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Comp.emit_cost]; (try dsimp only at *); omega

theorem visitNodeLogged_cost_le {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N} (aux : EvalAux ONH) :
    ∀ (fuel : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (p : Option ℝ)
      (st : EvalState ONH hN) (events : EmissionLog D),
      (visitNodeLogged aux fuel X u v cap p (st, events)).cost ≤
        2 * (visitNode aux fuel X u v cap p st).cost := by
  intro fuel
  induction fuel with
  | zero => intro X u v cap p st events; simp only [visitNodeLogged, visitNode, Comp.pure_cost, mul_zero, le_refl]
  | succ fuel ih =>
    intro X u v cap p st events
    simp only [visitNodeLogged, visitNode, Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
    cases hs : st.status X with
    | retired => simp only [Comp.pure_cost]; (try dsimp only at *); omega
    | live lo expiry pieces =>
      simp only [Comp.bind_cost', KeyEntry.compWithTopMin_val]
      have hc := visitSlotsLogged_cost_le aux (visitNode aux fuel) (visitNodeLogged aux fuel)
        (visitNodeLogged_projection aux fuel) ih X u v (min cap (expiry : WithTop ℝ))
          (slotsFuel lo (min v expiry) (ONH.nu X)) lo expiry pieces st events
      try dsimp only at *
      omega
    | unopened =>
      by_cases hXI : ONH.isInternal X = true
      · simp only [hXI, ↓reduceIte]
        by_cases hp : ONH.leafLo X < D.N
        · simp only [hp, ↓reduceDIte, Comp.bind_cost']
          cases hdue : (checkDue u v cap (splitFindminSFM.findMin st.sfm ⟨ONH.leafLo X, hp⟩).val.key).val with
          | none => simp only [Comp.pure_cost]; (try dsimp only at *); omega
          | some d0 =>
            simp only [Comp.bind_cost', Comp.realAdd_val, KeyEntry.compWithTopMin_val, Comp.emit_val, Comp.emit_cost]
            have hc := visitSlotsLogged_cost_le aux (visitNode aux fuel) (visitNodeLogged aux fuel)
              (visitNodeLogged_projection aux fuel) ih X u v
              (min cap ((d0 + ONH.S X : ℝ) : WithTop ℝ))
              (slotsFuel (computeSlotOrigin d0 (ONH.S X) (ONH.nu X) p).val
                (min v (d0 + ONH.S X)) (ONH.nu X))
              (computeSlotOrigin d0 (ONH.S X) (ONH.nu X) p).val (d0 + ONH.S X)
              (if 0 < aux.childLen X then [.unreg 0 (aux.childLen X - 1)] else [])
              { st with status := (Function.update st.status X
                (.live ((computeSlotOrigin d0 (ONH.S X) (ONH.nu X) p).val) (d0 + ONH.S X)
                  (if 0 < aux.childLen X then [.unreg 0 (aux.childLen X - 1)] else []))) } events
            try dsimp only at *
            omega
        · simp only [hp, ↓reduceDIte, Comp.pure_cost]; (try dsimp only at *); omega
      · have hfalse : ONH.isInternal X = false := by cases h : ONH.isInternal X <;> simp_all
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        cases hdue : (checkDue u v cap (st.tent (ONH.rep X))).val with
        | none => simp only [Comp.pure_cost]; (try dsimp only at *); omega
        | some d => simp only [Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, Comp.emit_cost]; (try dsimp only at *); omega

end SSSP.Evaluation
