import SSSP.Primitives.RetainedAugmentedTree

/-! Word bounds for the actual tree input/augmented columns. A caller still
supplies the global arena-width bound; these bounds are derived from values,
not assumed operation counts. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

theorem RetainedTreeSource.parent_word_le {n : ℕ} {forest : RootedForest n}
    (source : RetainedTreeSource forest) (i : Fin n) :
    (source.readParent i).val≤source.sizeWord :=by
  rw [source.parent_eq,source.size_eq]
  cases parent : forest.parent i with
  | none=>exact Nat.zero_le _
  | some p=>change p.val+1≤n;exact p.isLt

theorem RetainedTreeSource.depth_word_lt {n : ℕ} {forest : RootedForest n}
    (source : RetainedTreeSource forest) (i : Fin n) :
    (source.readDepth i).val<source.sizeWord :=by
  rw [source.depth_eq,source.size_eq]
  exact forest.depth_lt i

theorem RetainedAugmentedTree.size_le_capacity {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live) : tree.sizeWord≤capacity :=by
  have length:=tree.parents.span_length_eq
  have finish:=tree.parents.span.limit_eq
  have bounded:=tree.parents.span.limit_le
  omega

theorem RetainedAugmentedTree.parent_word_le {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live) (i : Fin tree.sizeWord) :
    tree.parents.cells[i.val]'(by rw [tree.parents.size_eq];exact i.isLt)≤tree.sizeWord :=by
  have bounded:=tree.asSource.parent_word_le (Fin.cast tree.size_eq i)
  simpa only [RetainedAugmentedTree.asSource,readRetainedScalar_val,Fin.val_cast] using bounded

theorem RetainedAugmentedTree.depth_word_lt {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live) (i : Fin tree.sizeWord) :
    tree.depths.cells[i.val]'(by rw [tree.depths.size_eq];exact i.isLt)<tree.sizeWord :=by
  have bounded:=tree.asSource.depth_word_lt (Fin.cast tree.size_eq i)
  simpa only [RetainedAugmentedTree.asSource,readRetainedScalar_val,Fin.val_cast] using bounded
end SSSP.Primitives
