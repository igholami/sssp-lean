import SSSP.Evaluation.RuntimeLoggedSlotStep
import SSSP.Model.WhileRefinement

/-! The scan preserves any common constant-factor bound on child calls. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

theorem scanZipperLogged_refines (factor : ℕ) (hf : 1≤factor) (aux : EvalAux ONH)
    (actual reference : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (hchild : ∀c u v cap parent st,Comp.Refines factor (actual c u v cap parent st) (reference c u v cap parent st))
    (X : Fin ONH.K) (b u v : ℝ) (cap : WithTop ℝ) :
    ∀fuel done todo st,Comp.Refines factor
      (scanZipperLogged aux actual X b u v cap fuel done todo st)
      (scanZipperLogged aux reference X b u v cap fuel done todo st) := by
  intro fuel
  induction fuel with
  | zero =>intro done todo st;exact Comp.Refines.refl _ hf
  | succ fuel ih =>
    intro done todo st
    cases todo with
    | nil =>exact Comp.Refines.refl _ hf
    | cons first rest =>
      cases first with
      | unreg lo hi =>
        rw [scanZipperLogged,scanZipperLogged]
        apply Comp.Refines.bind (Comp.Refines.refl _ hf)
        intro found
        cases found with
        | none =>exact ih _ _ _
        | some ke =>
          apply Comp.Refines.bind (Comp.Refines.refl _ hf)
          intro due
          cases due with
          | none =>exact ih _ _ _
          | some z =>
            apply Comp.Refines.bind (Comp.Refines.refl _ hf)
            intro xmin
            apply Comp.Refines.bind (Comp.Refines.refl _ hf)
            intro pair
            exact ih _ _ _
      | reg c =>
        rw [scanZipperLogged,scanZipperLogged]
        apply Comp.Refines.bind (hchild c u v cap (some b) st)
        intro next
        apply Comp.Refines.bind (Comp.Refines.refl _ hf)
        intro status
        cases status <;> exact ih _ _ _
end SSSP.Evaluation
