import SSSP.Primitives.SFMDescriptorNodeRefresh

/-! The clipped step mutates only the node caches and member handles. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNode_update {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ)
    (updated : {out : RegisterDyadicState capacity slots k live //
      out.arena.contents.table.written=state.arena.contents.table.written})
    (run : (state.refreshDescriptorNode node clipLower clipUpper).val=some updated) :
    NodeColumnsUpdate state updated.val := by
  unfold refreshDescriptorNode at run
  repeat' first
    | simp only [Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
        Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,SFMHandleColumn.read_val,Comp.pure_val] at run
    | split_ifs at run
  all_goals first
    | cases run <;> exact NodeColumnsUpdate.refl state
    | cases run <;> exact state.refreshNode_update node (of_decide_eq_true (by assumption))
        (of_decide_eq_true (by assumption))

end RegisterDyadicState
end SSSP.Primitives
