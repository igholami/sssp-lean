import SSSP.Primitives.RetainedEulerConstruction
import SSSP.Primitives.RetainedTreeDenotation

/-! Join retained augmented parent/depth input, actual child-list construction,
and the owned Euler traversal. The cached size word supplies every allocation
length; the forest denotation is used only in erased correctness proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedAugmentedEuler {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live) where
  childLists : RetainedChildLists tree.parents tree.after (tree.depths.span::tree.parents.span::live)
  tour : RetainedEulerResult tree.denotation childLists tree.rootNode.val

noncomputable def buildRetainedAugmentedEuler {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live)
    (space : tree.after.cursor+3+(tree.sizeWord+1)+3+tree.sizeWord+
      3+(2*tree.sizeWord-1)+3+tree.sizeWord+3+tree.sizeWord≤capacity) :
    Comp (RetainedAugmentedEuler tree) :=by
  let childCall:=Comp.emit .call ()
  let childLists:=buildRetainedChildLists tree.sizeWord tree.parents tree.after
    (tree.depths.span::tree.parents.span::live) tree.parents_owned tree.parent_word_le
    tree.bounded tree.depths_owned.2 (by omega)
  let root:=tree.rootNode
  have childCorrect : ∀v : Fin tree.sizeWord,
      childLists.val.buckets.chainFrom (childLists.val.first v).val=children tree.denotation v :=by
    intro v
    rw [RetainedChildLists.first_chain]
    exact tree.child_lists tree.after (tree.depths.span::tree.parents.span::live) tree.parents
      tree.parents_owned tree.parent_word_le tree.parent_code tree.bounded tree.depths_owned.2 (by omega) v
  have tourSpace : childLists.val.after.cursor+3+(2*tree.sizeWord-1)+3+tree.sizeWord+3+tree.sizeWord≤capacity :=by
    rw [childLists.val.cursor_eq,childLists.val.keyCount_eq]
    exact space
  let tourCall:=Comp.emit .call ()
  let tour:=buildRetainedEuler tree.sizeWord childLists.val root.val tree.rootNode_depth tree.root_all_ancestors childCorrect tourSpace
  exact ⟨⟨childLists.val,tour.val⟩,childCall.trace++childLists.trace++root.trace++tourCall.trace++tour.trace⟩

theorem buildRetainedAugmentedEuler_cost {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live)
    (space : tree.after.cursor+3+(tree.sizeWord+1)+3+tree.sizeWord+
      3+(2*tree.sizeWord-1)+3+tree.sizeWord+3+tree.sizeWord≤capacity) :
    (buildRetainedAugmentedEuler tree space).cost≤287*tree.sizeWord+48 :=by
  have childCost:=buildRetainedChildLists_cost tree.sizeWord tree.parents tree.after
    (tree.depths.span::tree.parents.span::live) tree.parents_owned tree.parent_word_le
    tree.bounded tree.depths_owned.2 (by omega : tree.after.cursor+3+(tree.sizeWord+1)+3+tree.sizeWord≤capacity)
  unfold buildRetainedAugmentedEuler Comp.cost
  simp only [List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.emit_cost,RetainedAugmentedTree.rootNode_cost]
  apply Nat.le_trans (Nat.add_le_add_left (buildRetainedEuler_cost ..) _)
  omega
end SSSP.Primitives
