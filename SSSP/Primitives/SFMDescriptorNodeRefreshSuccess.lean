import SSSP.Primitives.SFMDescriptorNodeRefreshCorrectness

/-! Well-formed stored node intervals cannot fail the physical clipped step. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNode_success {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    ∃ updated,(state.refreshDescriptorNode node clipLower clipUpper).val=some updated ∧
      NodeColumnsUpdate state updated.val := by
  have succeeds : (state.refreshDescriptorNode node clipLower clipUpper).val≠none := by
    unfold refreshDescriptorNode
    repeat' first
      | simp only [Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
          Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,SFMHandleColumn.read_val,Comp.pure_val,
          Comp.wordLt_val,Comp.wordLe_val,decide_eq_true proper,decide_eq_true bounded,
          dite_true,ite_true,reduceCtorEq,not_false_eq_true]
      | split_ifs
    all_goals exact Option.some_ne_none _
  cases run : (state.refreshDescriptorNode node clipLower clipUpper).val with
  | none => exact False.elim (succeeds run)
  | some updated => exact ⟨updated,rfl,state.refreshDescriptorNode_update node clipLower clipUpper updated run⟩

end RegisterDyadicState
end SSSP.Primitives
