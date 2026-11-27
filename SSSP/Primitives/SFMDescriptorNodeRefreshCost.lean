import SSSP.Primitives.SFMDescriptorNodeRefresh

/-! The clipped refresh charges scan work only for newly exposed nodes.
Unchanged descriptor entries incur only their explicit control/read overhead. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNode_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    (state.refreshDescriptorNode node clipLower clipUpper).cost≤58+62*
      (if clipLower≤(state.layout.lower.view node).val ∧
          (state.layout.upper.view node).val≤clipUpper
       then (state.layout.upper.view node).val-(state.layout.lower.view node).val else 0) := by
  have budget := state.refreshNode_cost node proper bounded
  by_cases left : clipLower≤(state.layout.lower.view node).val <;>
    by_cases right : (state.layout.upper.view node).val≤clipUpper
  all_goals
    simp only [refreshDescriptorNode,Comp.bindCertified_cost,Comp.bindCertified_val,
      Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,Comp.branchValue_cost,
      Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,SFMHandleColumn.read_cost,SFMHandleColumn.read_val,
      Comp.wordAdd_cost,Comp.wordLe_cost,Comp.wordLt_cost,Comp.wordLe_val,Comp.wordLt_val,
      decide_eq_true proper,decide_eq_true bounded,decide_true,decide_false,Bool.false_eq_true,dite_true,dite_false,ite_true,ite_false,
      Comp.pure_cost,left,right,not_false_eq_true,and_self] 
    omega

end RegisterDyadicState
end SSSP.Primitives
