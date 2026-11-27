import SSSP.Evaluation.RuntimeSlotLoop
import SSSP.Evaluation.RuntimeSlotOrigin

/-! The paper's node traversal with successive-step clocks and slot loops.
The real-number floor bounds belong solely to its reference proofs. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def visitNodeRuntime {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) :
    ℕ → Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN)
  | 0, _, _, _, _, _, st => Comp.pure st
  | hRem + 1, X, u, v, cap, parentB, st =>
    Comp.bind (Comp.emit .arrayRead (st.status X)) fun stX =>
      match stX with
      | .retired => Comp.pure st
      | .unopened =>
        if ONH.isInternal X then
          -- Query current minimum of `X`'s interval `[leafLo X, leafHi X)`.
          let p0 := ONH.leafLo X
          if hp : p0 < D.N then
            Comp.bind (splitFindminSFM.findMin st.sfm ⟨p0, hp⟩) fun ke =>
            Comp.bind (checkDue u v cap ke.key) fun oz =>
              match oz with
              | none => Comp.pure st
              | some D0 =>
                Comp.bind (computeSlotOriginRuntime D0 (ONH.S X) (ONH.nu X) parentB) fun orig =>
                Comp.bind (Comp.realAdd D0 (ONH.S X)) fun expiry =>
                Comp.bindCertified (KeyEntry.compWithTopMin cap (expiry : WithTop ℝ)) fun cap' hcap' =>
                  let d := aux.childLen X
                  let initPieces : List (EvalPiece ONH.K) :=
                    if 0 < d then [.unreg 0 (d - 1)] else []
                  Comp.bind
                    (Comp.emit .arrayWrite
                      { st with status := Function.update st.status X (.live orig expiry initPieces) }) fun stOpen =>
                    visitSlotsRuntime aux (visitNodeRuntime aux hRem) X u v cap' expiry
                      (by rw [hcap',KeyEntry.compWithTopMin_val];exact min_le_right _ _) orig initPieces stOpen
          else Comp.pure st
        else
          -- Leaf node `X = ONH.leaf x`: emit its due value once and relax all outgoing arcs!
          let x := ONH.rep X
          Comp.bind (Comp.emit .arrayRead (st.tent x)) fun cur =>
          Comp.bind (checkDue u v cap cur) fun oz =>
            match oz with
            | none => Comp.pure st
            | some d =>
              Comp.bind
                (Comp.emitN .arrayWrite 2
                  { st with
                    emitted := Function.update st.emitted x (d : WithTop ℝ)
                    status := Function.update st.status X .retired }) fun st1 =>
                relaxOutAdj d (D.outAdj x) st1
      | .live slotLo expiry pieces =>
        Comp.bindCertified (KeyEntry.compWithTopMin cap (expiry : WithTop ℝ)) fun cap' hcap' =>
          visitSlotsRuntime aux (visitNodeRuntime aux hRem) X u v cap' expiry
            (by rw [hcap',KeyEntry.compWithTopMin_val];exact min_le_right _ _) slotLo pieces st

end SSSP.Evaluation
