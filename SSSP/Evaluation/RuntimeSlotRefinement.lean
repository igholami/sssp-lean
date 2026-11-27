import SSSP.Evaluation.RuntimeSlotLoopSpec
import SSSP.Evaluation.SlotCostRefinement

/-! The three loop-entry comparisons are paid for by the status write already
present at the end of every slot traversal. The factor is common at all depths. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

theorem visitSlotsRuntime_refines (aux : EvalAux ONH)
    (actual reference : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ EvalState ONH hN→ Comp (EvalState ONH hN))
    (hchild : ∀c u v cap parent st,Comp.Refines 8 (actual c u v cap parent st) (reference c u v cap parent st))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (hcap : cap≤(expiry : WithTop ℝ))
    (lo : ℝ) (pieces : List (EvalPiece ONH.K)) (st : EvalState ONH hN) :
    Comp.Refines 8 (visitSlotsRuntime aux actual X u v cap expiry hcap lo pieces st)
      (visitSlots aux reference X u v cap (slotsFuel lo (min v expiry) (ONH.nu X)) lo expiry pieces st) := by
  exact visitSlotsRuntime_spec aux actual reference hchild X u v cap expiry hcap lo pieces st
end SSSP.Evaluation
