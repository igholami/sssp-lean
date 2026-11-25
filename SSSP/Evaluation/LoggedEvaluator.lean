import SSSP.Evaluation.SlotDefs

/-! The existing evaluator instrumented with a constant-time event log. Each
leaf emission adds one charged list-cons operation. A calendar scheduler may
consume these events after the cell, without scanning every local state. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

abbrev EmissionLog {phys : Multigraph} (D : StateGraph phys) := List (Fin D.N × ℝ)
abbrev LoggedState {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (hN : 1 ≤ D.N) := EvalState ONH hN × EmissionLog D

noncomputable def scanZipperLogged {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (X : Fin ONH.K) (b u v : ℝ) (cap : WithTop ℝ) :
    ℕ → List (EvalPiece ONH.K) → List (EvalPiece ONH.K) → LoggedState ONH hN →
      Comp (List (EvalPiece ONH.K) × LoggedState ONH hN)
  | 0, doneRev, todo, s => Comp.pure (doneRev.reverse ++ todo, s)
  | _ + 1, doneRev, [], s => Comp.pure (doneRev.reverse, s)
  | fuel + 1, doneRev, .unreg lo hi :: rest, (st, events) =>
    Comp.bind (queryRunMin aux X lo st) fun oke =>
      match oke with
      | none => scanZipperLogged aux visitChild X b u v cap fuel (.unreg lo hi :: doneRev) rest (st, events)
      | some ke =>
        Comp.bind (checkDue u v cap ke.key) fun oz =>
          match oz with
          | none => scanZipperLogged aux visitChild X b u v cap fuel (.unreg lo hi :: doneRev) rest (st, events)
          | some z =>
            Comp.bind (Comp.emit .arrayRead (ONH.posLeaf ke.idx)) fun xMin =>
            Comp.bind (splitRunAt aux X b z lo hi xMin st) fun ⟨newPieces, st'⟩ =>
              scanZipperLogged aux visitChild X b u v cap fuel doneRev (newPieces ++ rest) (st', events)
  | fuel + 1, doneRev, .reg c :: rest, s =>
    Comp.bind (visitChild c u v cap (some b) s) fun s' =>
    Comp.bind (Comp.emit .arrayRead (s'.1.status c)) fun sc =>
      match sc with
      | .retired => scanZipperLogged aux visitChild X b u v cap fuel doneRev rest s'
      | _ => scanZipperLogged aux visitChild X b u v cap fuel (.reg c :: doneRev) rest s'

noncomputable def visitSlotsLogged {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) :
    ℕ → ℝ → ℝ → List (EvalPiece ONH.K) → LoggedState ONH hN → Comp (LoggedState ONH hN)
  | 0, lo, expiry, pieces, (st, events) =>
    Comp.emit .arrayWrite ({st with status := Function.update st.status X (.live lo expiry pieces)}, events)
  | fuel + 1, lo, expiry, pieces, (st, events) =>
    match pieces with
    | [] => Comp.emit .arrayWrite ({st with status := Function.update st.status X .retired}, events)
    | _ :: _ =>
      Comp.bind (Comp.realLt lo v) fun ltV =>
      Comp.bind (KeyEntry.compWithTopLe (lo : WithTop ℝ) cap) fun leCap =>
        if ltV && leCap then
          Comp.bind (Comp.realAdd lo (ONH.nu X)) fun b =>
          Comp.bind (Comp.realMax u lo) fun u' =>
          Comp.bind (Comp.realMin v b) fun v' =>
          Comp.bind (scanZipperLogged aux visitChild X b u' v' cap
            (4 * aux.childLen X + 2) [] pieces (st, events)) fun ⟨pieces', s1⟩ =>
          Comp.bind (KeyEntry.compWithTopLe (v' : WithTop ℝ) cap) fun vLeCap =>
          match pieces' with
          | [] => Comp.emit .arrayWrite ({s1.1 with status := Function.update s1.1.status X .retired}, s1.2)
          | _ :: _ =>
            if !vLeCap then
              Comp.emit .arrayWrite ({s1.1 with status := Function.update s1.1.status X .retired}, s1.2)
            else
              Comp.bind (Comp.realLe b v) fun bLeV =>
                if bLeV then visitSlotsLogged aux visitChild X u v cap fuel b expiry pieces' s1
                else Comp.emit .arrayWrite
                  ({s1.1 with status := Function.update s1.1.status X (.live lo expiry pieces')}, s1.2)
        else Comp.emit .arrayWrite
          ({st with status := Function.update st.status X (.live lo expiry pieces)}, events)

noncomputable def visitNodeLogged {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) :
    ℕ → Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → LoggedState ONH hN → Comp (LoggedState ONH hN)
  | 0, _, _, _, _, _, s => Comp.pure s
  | fuel + 1, X, u, v, cap, parentB, (st, events) =>
    Comp.bind (Comp.emit .arrayRead (st.status X)) fun stX =>
      match stX with
      | .retired => Comp.pure (st, events)
      | .unopened =>
        if ONH.isInternal X then
          let p0 := ONH.leafLo X
          if hp : p0 < D.N then
            Comp.bind (splitFindminSFM.findMin st.sfm ⟨p0, hp⟩) fun ke =>
            Comp.bind (checkDue u v cap ke.key) fun oz =>
              match oz with
              | none => Comp.pure (st, events)
              | some d0 =>
                Comp.bind (computeSlotOrigin d0 (ONH.S X) (ONH.nu X) parentB) fun orig =>
                Comp.bind (Comp.realAdd d0 (ONH.S X)) fun expiry =>
                Comp.bind (KeyEntry.compWithTopMin cap (expiry : WithTop ℝ)) fun cap' =>
                  let d := aux.childLen X
                  let pieces := if 0 < d then [.unreg 0 (d - 1)] else []
                  Comp.bind (Comp.emit .arrayWrite
                    {st with status := Function.update st.status X (.live orig expiry pieces)}) fun stOpen =>
                    visitSlotsLogged aux (visitNodeLogged aux fuel) X u v cap'
                      (slotsFuel orig (min v expiry) (ONH.nu X)) orig expiry pieces (stOpen, events)
          else Comp.pure (st, events)
        else
          let x := ONH.rep X
          Comp.bind (Comp.emit .arrayRead (st.tent x)) fun cur =>
          Comp.bind (checkDue u v cap cur) fun oz =>
            match oz with
            | none => Comp.pure (st, events)
            | some d =>
              Comp.bind (Comp.emitN .arrayWrite 2
                { st with
                  emitted := Function.update st.emitted x (d : WithTop ℝ)
                  status := Function.update st.status X .retired }) fun st1 =>
              Comp.bind (relaxOutAdj d (D.outAdj x) st1) fun st2 =>
                Comp.emit .arrayWrite (st2, (x, d) :: events)
      | .live lo expiry pieces =>
        Comp.bind (KeyEntry.compWithTopMin cap (expiry : WithTop ℝ)) fun cap' =>
          visitSlotsLogged aux (visitNodeLogged aux fuel) X u v cap'
            (slotsFuel lo (min v expiry) (ONH.nu X)) lo expiry pieces (st, events)

end SSSP.Evaluation
