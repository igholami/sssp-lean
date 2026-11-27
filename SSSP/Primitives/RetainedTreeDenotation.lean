import SSSP.Primitives.RetainedTreeWordBounds
import SSSP.Primitives.RetainedChildLists
import SSSP.Primitives.TreeQueriesCore

/-! Proof-only forest denotation at the cached physical size, plus the charged
super-root register. Runtime traversal reads the retained columns/head links. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

@[inline] def RootedForest.castSize {n m : ℕ} (forest : RootedForest n) (same : n=m) : RootedForest m :=same ▸ forest

@[simp] theorem RootedForest.castSize_parent {n m : ℕ} (forest : RootedForest n) (same : n=m) (i : Fin n) :
    (forest.castSize same).parent (Fin.cast same i)=(forest.parent i).map (Fin.cast same) :=by
  cases same
  simp only [castSize,Fin.cast_refl,Option.map_id_fun,id_eq]

@[simp] theorem RootedForest.castSize_depth {n m : ℕ} (forest : RootedForest n) (same : n=m) (i : Fin n) :
    (forest.castSize same).depth (Fin.cast same i)=forest.depth i :=by cases same;rfl

@[simp] theorem RootedForest.castSize_isAncestor {n m : ℕ} (forest : RootedForest n)
    (same : n=m) (a b : Fin n) :
    (forest.castSize same).IsAncestor (Fin.cast same a) (Fin.cast same b)↔forest.IsAncestor a b :=by
  cases same
  rfl

@[simp] theorem encodedTreeParent_map_cast {n m : ℕ} (same : n=m) (parent : Option (Fin n)) :
    encodedTreeParent (parent.map (Fin.cast same))=encodedTreeParent parent :=by
  cases parent <;> rfl

theorem encodedTreeParent_some_iff {n : ℕ} (parent : Option (Fin n)) (v : Fin n) :
    encodedTreeParent parent=v.val+1 ↔ parent=some v :=by
  cases parent with
  | none=>simp [encodedTreeParent]
  | some p=>simp only [encodedTreeParent,Nat.add_right_cancel_iff,Option.some.injEq,Fin.ext_iff]

namespace RetainedAugmentedTree
variable {capacity n : ℕ} {forest : RootedForest n} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)}

/-- Proof-only view. Neither parent nor depth is invoked by runtime accessors. -/
def denotation (tree : RetainedAugmentedTree forest before live) : RootedForest tree.sizeWord :=
  forest.augment.castSize tree.size_eq.symm

theorem parent_code (tree : RetainedAugmentedTree forest before live) (i : Fin tree.sizeWord) :
    tree.parents.cells[i.val]'(by rw [tree.parents.size_eq];exact i.isLt)=
      encodedTreeParent (tree.denotation.parent i) :=by
  let original:=Fin.cast tree.size_eq i
  have back : Fin.cast tree.size_eq.symm original=i :=Fin.ext rfl
  have represented:=RootedForest.castSize_parent forest.augment tree.size_eq.symm original
  simp only [back] at represented
  rw [show tree.denotation.parent i=(forest.augment.parent original).map (Fin.cast tree.size_eq.symm) from represented,
    encodedTreeParent_map_cast]
  exact tree.parent_eq original

theorem depth_code (tree : RetainedAugmentedTree forest before live) (i : Fin tree.sizeWord) :
    tree.depths.cells[i.val]'(by rw [tree.depths.size_eq];exact i.isLt)=tree.denotation.depth i :=by
  let original:=Fin.cast tree.size_eq i
  have back : Fin.cast tree.size_eq.symm original=i :=Fin.ext rfl
  have represented:=RootedForest.castSize_depth forest.augment tree.size_eq.symm original
  simp only [back] at represented
  exact (tree.depth_eq original).trans represented.symm

@[inline] def rootNode (tree : RetainedAugmentedTree forest before live) : Comp (Fin tree.sizeWord) :=
  Comp.bindProduced (Comp.wordSub tree.sizeWord 1) fun root same=>
    Comp.pure ⟨root,by
      rw [←same,Comp.wordSub_val]
      have positive : 0<tree.sizeWord :=by rw [tree.size_eq];omega
      omega⟩

@[simp] theorem rootNode_cost (tree : RetainedAugmentedTree forest before live) : (tree.rootNode).cost=1 :=by
  simp only [rootNode,Comp.bindProduced_cost,Comp.wordSub_cost,Comp.pure_cost,Nat.add_zero]

theorem rootNode_eq (tree : RetainedAugmentedTree forest before live) :
    tree.rootNode.val=Fin.cast tree.size_eq.symm (Fin.last n) :=by
  apply Fin.ext
  change tree.sizeWord-1=n
  rw [tree.size_eq]
  omega

theorem rootNode_parent (tree : RetainedAugmentedTree forest before live) :
    tree.denotation.parent tree.rootNode.val=none :=by
  rw [rootNode_eq]
  simp only [denotation,RootedForest.castSize_parent,forest.augment_parent_last,Option.map_none]

theorem rootNode_depth (tree : RetainedAugmentedTree forest before live) :
    tree.denotation.depth tree.rootNode.val=0 :=by
  rw [rootNode_eq]
  simp only [denotation,RootedForest.castSize_depth,forest.augment_depth_last]

theorem root_all_ancestors (tree : RetainedAugmentedTree forest before live) (v : Fin tree.sizeWord) :
    tree.denotation.IsAncestor tree.rootNode.val v :=by
  let original:=Fin.cast tree.size_eq v
  have back : Fin.cast tree.size_eq.symm original=v :=Fin.ext rfl
  have transported:=(RootedForest.castSize_isAncestor forest.augment tree.size_eq.symm (Fin.last n) original).mpr
    (forest.augment_isAncestor_last original)
  simpa only [←rootNode_eq,back,denotation] using transported

theorem euler_length (tree : RetainedAugmentedTree forest before live) :
    (eulerSubtree tree.denotation tree.rootNode.val).length=2*tree.sizeWord-1 :=by
  rw [eulerSubtree_length,subtreeSize_root_of_all_anc tree.denotation tree.root_all_ancestors]

theorem child_lists {nextCapacity : ℕ} (tree : RetainedAugmentedTree forest before live)
    (cursor : ScalarArena nextCapacity) (inventory : List (ScalarSpan nextCapacity))
    (parents : RetainedScalarArray nextCapacity ℕ tree.sizeWord)
    (owned : ScalarArrayOwnership inventory parents)
    (parentBound : ∀i : Fin tree.sizeWord,parents.cells[i.val]'(by rw [parents.size_eq];exact i.isLt)≤tree.sizeWord)
    (parentEq : ∀i : Fin tree.sizeWord,parents.cells[i.val]'(by rw [parents.size_eq];exact i.isLt)=encodedTreeParent (tree.denotation.parent i))
    (bounded : ∀span∈inventory,span.limit≤cursor.cursor) (disjoint : inventory.Pairwise ScalarSpan.Disjoint)
    (space : cursor.cursor+3+(tree.sizeWord+1)+3+tree.sizeWord≤nextCapacity)
    (vertex : Fin tree.sizeWord) :
    (buildRetainedChildLists tree.sizeWord parents cursor inventory owned parentBound bounded disjoint space).val.buckets.chain
      ⟨vertex.val+1,by change vertex.val+1<tree.sizeWord+1;have:=vertex.isLt;omega⟩=children tree.denotation vertex :=by
  rw [buildRetainedChildLists_chain]
  unfold children
  congr 1
  funext i
  rw [parentEq]
  simp only [encodedTreeParent_some_iff]
end RetainedAugmentedTree
end SSSP.Primitives
