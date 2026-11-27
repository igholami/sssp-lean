import SSSP.Primitives.SFMDescriptorNodeRefreshCorrectness
import SSSP.Primitives.SFMNodeMemberCorrectness

/-! Member correctness follows the actual clipped refresh branches. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNode_preserves_member {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ) (i : Fin slots)
    (updated : {out : RegisterDyadicState capacity slots k live //
      out.arena.contents.table.written=state.arena.contents.table.written})
    (run : (state.refreshDescriptorNode node clipLower clipUpper).val=some updated)
    (correct : NodeMemberCorrect state i) :
    NodeMemberCorrect updated.val i := by
  unfold refreshDescriptorNode at run
  repeat' first
    | simp only [Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
        Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,SFMHandleColumn.read_val,Comp.pure_val] at run
    | split_ifs at run
  all_goals first
    | cases run <;> exact correct
    | cases run <;> exact state.refreshNode_preserves_member node
        (of_decide_eq_true (by assumption)) (of_decide_eq_true (by assumption)) i correct

theorem refreshDescriptorNode_exposed_member {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots)
    (i : Fin slots)
    (member : (state.layout.lower.view node).val ≤ i.val ∧ i.val < (state.layout.upper.view node).val)
    (starts : clipLower≤(state.layout.lower.view node).val)
    (ends : (state.layout.upper.view node).val≤clipUpper)
    (updated : {out : RegisterDyadicState capacity slots k live //
      out.arena.contents.table.written=state.arena.contents.table.written})
    (run : (state.refreshDescriptorNode node clipLower clipUpper).val=some updated) :
    NodeMemberCorrect updated.val i := by
  unfold refreshDescriptorNode at run
  repeat' simp only [Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
    Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,SFMHandleColumn.read_val,Comp.pure_val,Comp.wordLe_val,Comp.wordLt_val,
    decide_eq_true starts,decide_eq_true ends,decide_eq_true proper,decide_eq_true bounded,
    dite_true,ite_true] at run
  cases run
  exact state.refreshNode_member_correct node proper bounded i member

theorem refreshDescriptorNode_exposed_pointer {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots)
    (i : Fin slots)
    (member : (state.layout.lower.view node).val ≤ i.val ∧ i.val < (state.layout.upper.view node).val)
    (starts : clipLower≤(state.layout.lower.view node).val)
    (ends : (state.layout.upper.view node).val≤clipUpper)
    (updated : {out : RegisterDyadicState capacity slots k live //
      out.arena.contents.table.written=state.arena.contents.table.written})
    (run : (state.refreshDescriptorNode node clipLower clipUpper).val=some updated) :
    (updated.val.nodeOf.view i).val=node.val := by
  unfold refreshDescriptorNode at run
  repeat' simp only [Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
    Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,SFMHandleColumn.read_val,Comp.pure_val,Comp.wordLe_val,Comp.wordLt_val,
    decide_eq_true starts,decide_eq_true ends,decide_eq_true proper,decide_eq_true bounded,
    dite_true,ite_true] at run
  cases run
  rw [refreshNode_member,if_pos member]

end RegisterDyadicState
end SSSP.Primitives
