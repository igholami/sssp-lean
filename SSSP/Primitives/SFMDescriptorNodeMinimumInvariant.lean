import SSSP.Primitives.SFMDescriptorNodeRefreshCorrectness
import SSSP.Primitives.SFMNodeMinimumWord

/-! A clipped refresh preserves existing valid cache entries and establishes
validity for the exposed node it actually scans. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNode_preserves_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper target : ℕ)
    (updated : {out : RegisterDyadicState capacity slots k live //
      out.arena.contents.table.written=state.arena.contents.table.written})
    (run : (state.refreshDescriptorNode node clipLower clipUpper).val=some updated)
    (correct : NodeMinimumWordCorrect state target) :
    NodeMinimumWordCorrect updated.val target := by
  unfold refreshDescriptorNode at run
  repeat' first
    | simp only [Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
        Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,SFMHandleColumn.read_val,Comp.pure_val] at run
    | split_ifs at run
  all_goals first
    | cases run <;> exact correct
    | cases run <;> exact state.refreshNode_preserves_word node
        (of_decide_eq_true (by assumption)) (of_decide_eq_true (by assumption)) target correct

theorem refreshDescriptorNode_exposed_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots)
    (starts : clipLower≤(state.layout.lower.view node).val)
    (ends : (state.layout.upper.view node).val≤clipUpper)
    (updated : {out : RegisterDyadicState capacity slots k live //
      out.arena.contents.table.written=state.arena.contents.table.written})
    (run : (state.refreshDescriptorNode node clipLower clipUpper).val=some updated) :
    NodeMinimumWordCorrect updated.val node.val := by
  unfold refreshDescriptorNode at run
  repeat' simp only [Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
    Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,SFMHandleColumn.read_val,Comp.pure_val,Comp.wordLe_val,Comp.wordLt_val,
    decide_eq_true starts,decide_eq_true ends,decide_eq_true proper,decide_eq_true bounded,
    dite_true,ite_true] at run
  cases run
  exact state.refreshNode_word_correct node proper bounded

end RegisterDyadicState
end SSSP.Primitives
