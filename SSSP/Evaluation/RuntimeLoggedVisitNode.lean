import SSSP.Evaluation.RuntimeLoggedSlotLoop
import SSSP.Evaluation.RuntimeSlotOrigin

/-! Event-logging traversal for the auxiliary scheduler, with successive-step clocks. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def visitNodeLoggedRuntime {phys : Multigraph} {D : StateGraph phys}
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
                Comp.bind (computeSlotOriginRuntime d0 (ONH.S X) (ONH.nu X) parentB) fun orig =>
                Comp.bind (Comp.realAdd d0 (ONH.S X)) fun expiry =>
                Comp.bindCertified (KeyEntry.compWithTopMin cap (expiry : WithTop ℝ)) fun cap' hcap' =>
                  let d := aux.childLen X
                  let pieces := if 0 < d then [.unreg 0 (d - 1)] else []
                  Comp.bind (Comp.emit .arrayWrite
                    {st with status := Function.update st.status X (.live orig expiry pieces)}) fun stOpen =>
                    visitSlotsLoggedRuntime aux (visitNodeLoggedRuntime aux fuel) X u v cap' expiry
                      (by rw [hcap',KeyEntry.compWithTopMin_val];exact min_le_right _ _) orig pieces (stOpen,events)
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
        Comp.bindCertified (KeyEntry.compWithTopMin cap (expiry : WithTop ℝ)) fun cap' hcap' =>
          visitSlotsLoggedRuntime aux (visitNodeLoggedRuntime aux fuel) X u v cap' expiry
            (by rw [hcap',KeyEntry.compWithTopMin_val];exact min_le_right _ _) lo pieces (st,events)

end SSSP.Evaluation
