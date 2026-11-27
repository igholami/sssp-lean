import SSSP.Evaluation.RuntimeLoggedSlotLoopSpec
import SSSP.Evaluation.LoggedSlotCostRefinement

/-! The three loop-entry comparisons are paid for by the status write already
present at the end of every slot traversal. The factor is common at all depths. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

theorem visitSlotsLoggedRuntime_refines (aux : EvalAux ONH)
    (actual reference : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (hchild : ∀c u v cap parent st,Comp.Refines 8 (actual c u v cap parent st) (reference c u v cap parent st))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (expiry : ℝ)
    (hcap : cap≤(expiry : WithTop ℝ))
    (lo : ℝ) (pieces : List (EvalPiece ONH.K)) (st : LoggedState ONH hN) :
    Comp.Refines 8 (visitSlotsLoggedRuntime aux actual X u v cap expiry hcap lo pieces st)
      (visitSlotsLogged aux reference X u v cap (slotsFuel lo (min v expiry) (ONH.nu X)) lo expiry pieces st) := by
  exact visitSlotsLoggedRuntime_spec aux actual reference hchild X u v cap expiry hcap lo pieces st
end SSSP.Evaluation
