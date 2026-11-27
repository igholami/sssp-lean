import SSSP.Evaluation.RuntimeLoggedSlotStep

/-! Slot traversal with no real-valued division or floor in its executable body.
Bounds needed for termination are erased certificates of actual comparisons. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

noncomputable def visitSlotsLoggedRuntime (aux : EvalAux ONH)
    (visitChild : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (hcap : cap≤(expiry : WithTop ℝ))
    (slotLo : ℝ) (pieces : List (EvalPiece ONH.K)) (st : LoggedState ONH hN) : Comp (LoggedState ONH hN) :=
  Comp.bind (Comp.realLt v slotLo) fun beyondV =>
  if beyondV then
    Comp.emit .arrayWrite ({st.1 with status:=Function.update st.1.status X (.live slotLo expiry pieces)},st.2)
  else
    Comp.bind (Comp.realLt expiry slotLo) fun beyondExpiry =>
    if beyondExpiry then
      Comp.emit .arrayWrite ({st.1 with status:=Function.update st.1.status X (.live slotLo expiry pieces)},st.2)
    else
      Comp.bindCertified (Comp.realLt 0 (ONH.nu X)) fun positive hpositive =>
      if hp : positive=true then
        visitSlotsLoggedUnbounded aux visitChild X u v cap expiry
          (of_decide_eq_true (hpositive.symm.trans hp)) hcap slotLo pieces st
      else
        visitSlotsLogged aux visitChild X u v cap 2 slotLo expiry pieces st

end SSSP.Evaluation
