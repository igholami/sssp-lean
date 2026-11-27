import SSSP.Evaluation.RuntimeVisitNode
import SSSP.Evaluation.RuntimeSlotRefinement
import SSSP.Model.RefinementLaws

/-! The successive-step evaluator preserves every result of the reference node
traversal, with one common constant factor in the actual operation trace. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

theorem visitNodeRuntime_refines (aux : EvalAux ONH) :
    ∀fuel X u v cap parent (st : EvalState ONH hN),Comp.Refines 8
      (visitNodeRuntime aux fuel X u v cap parent st) (visitNode aux fuel X u v cap parent st) := by
  intro fuel
  induction fuel with
  | zero =>intro X u v cap parent st;exact Comp.Refines.refl (factor :=8) _ (by decide)
  | succ fuel ih =>
    intro X u v cap parent st
    rw [visitNodeRuntime,visitNode]
    apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
    intro status
    cases status with
    | retired =>exact Comp.Refines.refl (factor :=8) _ (by decide)
    | unopened =>
      dsimp only
      by_cases hinternal : ONH.isInternal X=true
      · simp only [hinternal,ite_true]
        by_cases hp : ONH.leafLo X<D.N
        · simp only [hp,dite_true]
          apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
          intro ke
          apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
          intro due
          cases due with
          | none =>exact Comp.Refines.refl (factor :=8) _ (by decide)
          | some d0 =>
            apply Comp.Refines.bind ((computeSlotOriginRuntime_refines d0 (ONH.S X) (ONH.nu X) parent).mono (by decide))
            intro origin
            apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
            intro expiry
            apply Comp.Refines.bindCertified 8 (by decide)
            intro cap' hcap'
            apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
            intro opened
            exact visitSlotsRuntime_refines aux (visitNodeRuntime aux fuel) (visitNode aux fuel) ih X u v cap' expiry _ _ _ opened
        · simp only [hp,dite_false]
          exact Comp.Refines.refl (factor :=8) _ (by decide)
      · simp only [hinternal,ite_false]
        exact Comp.Refines.refl (factor :=8) _ (by decide)
    | live lo expiry pieces =>
      dsimp only
      apply Comp.Refines.bindCertified 8 (by decide)
      intro cap' hcap'
      exact visitSlotsRuntime_refines aux (visitNodeRuntime aux fuel) (visitNode aux fuel) ih X u v cap' expiry _ lo pieces st
end SSSP.Evaluation
