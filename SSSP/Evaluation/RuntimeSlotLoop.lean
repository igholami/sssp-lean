import SSSP.Evaluation.RuntimeSlotStep

/-! Slot traversal with no real-valued division or floor in its executable body.
Bounds needed for termination are erased certificates of actual comparisons. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

noncomputable def visitSlotsRuntime (aux : EvalAux ONH)
    (visitChild : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ EvalState ONH hN→ Comp (EvalState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (hcap : cap≤(expiry : WithTop ℝ))
    (slotLo : ℝ) (pieces : List (EvalPiece ONH.K)) (st : EvalState ONH hN) : Comp (EvalState ONH hN) :=
  Comp.bind (Comp.realLt v slotLo) fun beyondV =>
  if beyondV then
    Comp.emit .arrayWrite {st with status:=Function.update st.status X (.live slotLo expiry pieces)}
  else
    Comp.bind (Comp.realLt expiry slotLo) fun beyondExpiry =>
    if beyondExpiry then
      Comp.emit .arrayWrite {st with status:=Function.update st.status X (.live slotLo expiry pieces)}
    else
      Comp.bindCertified (Comp.realLt 0 (ONH.nu X)) fun positive hpositive =>
      if hp : positive=true then
        visitSlotsUnbounded aux visitChild X u v cap expiry
          (of_decide_eq_true (hpositive.symm.trans hp)) hcap slotLo pieces st
      else
        visitSlots aux visitChild X u v cap 2 slotLo expiry pieces st

end SSSP.Evaluation
