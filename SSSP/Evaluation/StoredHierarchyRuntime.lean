import SSSP.Evaluation.RuntimeDriverRefinement
import SSSP.Evaluation.StoredNormalization
import SSSP.Evaluation.StoredChildOrder
import SSSP.Model.RefinementLaws

/-! Full evaluator with retained normalization input and output metadata. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

noncomputable def evaluateHierarchyStoredRuntime {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (hex : H.toOrderedHierarchy.IsExactAnc)
    (hc0 : H.c0 = 2) (initList : List (Fin D.N × ℝ)) : Comp (EvalOutput D) :=
  Comp.bind (reduceInitOffers D initList) fun initOffer =>
  Comp.bind (normalizeHierarchyStoredTwo H.toOrderedHierarchy hex hc0) fun NH =>
  Comp.bind (orderChildrenStored NH) fun ONH =>
    evaluateOrderedNormalizedRuntime ONH initOffer

theorem evaluateHierarchyStoredRuntime_refines {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (hex : H.toOrderedHierarchy.IsExactAnc)
    (hc0 : H.c0 = 2) (initList : List (Fin D.N × ℝ)) :
    Comp.Refines 8 (evaluateHierarchyStoredRuntime H hex hc0 initList)
      (evaluateHierarchy H hex initList) := by
  rw [evaluateHierarchyStoredRuntime, evaluateHierarchy]
  apply Comp.Refines.bind (Comp.Refines.refl (factor := 8) _ (by decide))
  intro offers
  apply Comp.Refines.bind ((normalizeHierarchyStoredTwo_refines H.toOrderedHierarchy hex hc0).mono (by decide))
  intro normalized
  apply Comp.Refines.bind ((orderChildrenStored_refines normalized).mono (by decide))
  intro ordered
  exact evaluateOrderedNormalizedRuntime_refines ordered offers

end SSSP.Evaluation
