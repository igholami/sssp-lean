import SSSP.Evaluation.StoredNormalizedDepths
import SSSP.Evaluation.ChildOrder
import SSSP.Model.While

/-! Child ordering consumes retained, computed depths for both forests. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

noncomputable def orderChildrenStored {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) : Comp (OrderedNormalizedHierarchy D) :=
  Comp.bind (cacheNormalizedHierarchyDepths NH) fun prepared => orderChildren prepared.val

theorem orderChildrenStored_val {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) : (orderChildrenStored NH).val = (orderChildren NH).val := by
  unfold orderChildrenStored
  rw [Comp.bind_val']
  generalize hp : (cacheNormalizedHierarchyDepths NH).val = prepared
  rcases prepared with ⟨prepared, heq⟩
  subst prepared
  rfl

theorem orderChildrenStored_cost_eq {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) :
    (orderChildrenStored NH).cost = (cacheNormalizedHierarchyDepths NH).cost + (orderChildren NH).cost := by
  unfold orderChildrenStored
  rw [Comp.bind_cost']
  congr 1
  generalize hp : (cacheNormalizedHierarchyDepths NH).val = prepared
  rcases prepared with ⟨prepared, heq⟩
  subst prepared
  rfl

theorem orderChildrenStored_refines {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) : Comp.Refines 4 (orderChildrenStored NH) (orderChildren NH) := by
  refine ⟨orderChildrenStored_val NH, ?_⟩
  rw [orderChildrenStored_cost_eq]
  have hp := cacheNormalizedHierarchyDepths_cost NH
  have hn := orderChildren_cost_ge NH
  omega

theorem orderChildrenStored_cost_le {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) :
    (orderChildrenStored NH).cost ≤ 6000 * treeQueryOverhead * (D.M + D.N) := by
  rw [orderChildrenStored_cost_eq]
  have hp := cacheNormalizedHierarchyDepths_cost NH
  have hn := orderChildren_cost_le_sharp NH
  have hq := Nat.mul_le_mul_right (D.M + D.N) treeQueryOverhead_pos
  nlinarith only [hp, hn, hq]

end SSSP.Evaluation
