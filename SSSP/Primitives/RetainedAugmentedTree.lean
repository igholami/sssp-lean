import SSSP.Primitives.RetainedTreeSource

/-! Materialize the augmented parent/depth columns once, in the caller's arena.
Only current readable tables escape; initialization receipts remain proof-only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedAugmentedTree {capacity n : ℕ} (forest : RootedForest n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  sizeWord : ℕ
  size_eq : sizeWord=n+1
  parents : RetainedScalarArray capacity ℕ sizeWord
  depths : RetainedScalarArray capacity ℕ sizeWord
  parents_owned : ScalarArrayOwnership (depths.span::parents.span::live) parents
  depths_owned : ScalarArrayOwnership (depths.span::parents.span::live) depths
  parent_eq : ∀i : Fin (n+1),parents.cells[i.val]'(by rw [parents.size_eq,size_eq];exact i.isLt)=
    encodedTreeParent (forest.augment.parent i)
  depth_eq : ∀i : Fin (n+1),depths.cells[i.val]'(by rw [depths.size_eq,size_eq];exact i.isLt)=
    forest.augment.depth i
  cursor_eq : after.cursor=before.cursor+3+sizeWord+3+sizeWord
  bounded : ∀span∈depths.span::parents.span::live,span.limit≤after.cursor

noncomputable def buildRetainedAugmentedTree {capacity n : ℕ} {forest : RootedForest n}
    (source : RetainedTreeSource forest) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+(n+1)+3+(n+1)≤capacity) :
    Comp (RetainedAugmentedTree forest before live) :=by
  let size:=Comp.wordAdd source.sizeWord 1
  have sizeEq : size.val=n+1 :=by simp only [size,Comp.wordAdd_val,source.size_eq]
  let parentCall:=Comp.emit .call ()
  let parents:=generateRetainedScalarArray .word before live bounded disjoint size.val (by rw [sizeEq];omega)
    (fun i=>source.augmentedParent size.val sizeEq (Fin.cast sizeEq i))
  let depthCall:=Comp.emit .call ()
  let depths:=generateRetainedScalarArray .word parents.val.after (parents.val.table.span::live)
    parents.val.live_bounded parents.val.owned.2 size.val
    (by rw [parents.val.after_cursor,sizeEq];exact space)
    (fun i=>source.augmentedDepth (Fin.cast sizeEq i))
  let result : RetainedAugmentedTree forest before live := {
    after:=depths.val.after
    sizeWord:=size.val
    size_eq:=sizeEq
    parents:=parents.val.table
    depths:=depths.val.table
    parents_owned:=⟨List.mem_cons_of_mem _ parents.val.owned.1,depths.val.owned.2⟩
    depths_owned:=depths.val.owned
    parent_eq:=by
      intro i
      have entry:=generateRetainedScalarArray_at .word before live bounded disjoint size.val
        (by rw [sizeEq];omega)
        (fun j=>source.augmentedParent size.val sizeEq (Fin.cast sizeEq j)) (Fin.cast sizeEq.symm i)
      have back : Fin.cast sizeEq (Fin.cast sizeEq.symm i)=i :=Fin.ext rfl
      simpa only [Fin.val_cast,RetainedTreeSource.augmentedParent_val,back] using entry
    depth_eq:=by
      intro i
      have entry:=generateRetainedScalarArray_at .word parents.val.after (parents.val.table.span::live)
        parents.val.live_bounded parents.val.owned.2 size.val
        (by rw [parents.val.after_cursor,sizeEq];exact space)
        (fun j=>source.augmentedDepth (Fin.cast sizeEq j)) (Fin.cast sizeEq.symm i)
      have back : Fin.cast sizeEq (Fin.cast sizeEq.symm i)=i :=Fin.ext rfl
      simpa only [Fin.val_cast,RetainedTreeSource.augmentedDepth_val,back] using entry
    cursor_eq:=by rw [depths.val.after_cursor,parents.val.after_cursor]
    bounded:=depths.val.live_bounded }
  exact ⟨result,size.trace++parentCall.trace++parents.trace++depthCall.trace++depths.trace⟩

theorem buildRetainedAugmentedTree_cost {capacity n : ℕ} {forest : RootedForest n}
    (source : RetainedTreeSource forest) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+(n+1)+3+(n+1)≤capacity)
    (P D : ℕ) (parents : ∀i,(source.readParent i).cost≤P) (depths : ∀i,(source.readDepth i).cost≤D) :
    (buildRetainedAugmentedTree source before live bounded disjoint space).cost≤(P+D+27)*(n+1)+33 :=by
  have parentBound : ∀count (same : count=n+1) (i : Fin count),
      (source.augmentedParent count same (Fin.cast same i)).cost≤P+5 :=by
    intro count same i
    exact source.augmentedParent_cost count same (Fin.cast same i) P parents
  have depthBound : ∀count (same : count=n+1) (i : Fin count),
      (source.augmentedDepth (Fin.cast same i)).cost≤D+4 :=by
    intro count same i
    exact source.augmentedDepth_cost (Fin.cast same i) D depths
  have parentGenerated : ∀(cursor : ScalarArena capacity) (inventory : List (ScalarSpan capacity))
      (hb : ∀span∈inventory,span.limit≤cursor.cursor) (hd : inventory.Pairwise ScalarSpan.Disjoint)
      (count : ℕ) (same : count=n+1) (space : cursor.cursor+3+count≤capacity),
      (generateRetainedScalarArray .word cursor inventory hb hd count space
        (fun i=>source.augmentedParent count same (Fin.cast same i))).cost≤(P+14)*count+15 :=by
    intro cursor inventory hb hd count same space
    have actual:=generateRetainedScalarArray_cost .word cursor inventory hb hd count space
      (fun i=>source.augmentedParent count same (Fin.cast same i)) (P+5) (parentBound count same)
    simpa only [Nat.add_left_comm,Nat.add_assoc] using actual
  have depthGenerated : ∀(cursor : ScalarArena capacity) (inventory : List (ScalarSpan capacity))
      (hb : ∀span∈inventory,span.limit≤cursor.cursor) (hd : inventory.Pairwise ScalarSpan.Disjoint)
      (count : ℕ) (same : count=n+1) (space : cursor.cursor+3+count≤capacity),
      (generateRetainedScalarArray .word cursor inventory hb hd count space
        (fun i=>source.augmentedDepth (Fin.cast same i))).cost≤(D+13)*count+15 :=by
    intro cursor inventory hb hd count same space
    have actual:=generateRetainedScalarArray_cost .word cursor inventory hb hd count space
      (fun i=>source.augmentedDepth (Fin.cast same i)) (D+4) (depthBound count same)
    simpa only [Nat.add_left_comm,Nat.add_assoc] using actual
  unfold buildRetainedAugmentedTree
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.wordAdd_cost,Comp.emit_cost]
  have sizeEq : (Comp.wordAdd source.sizeWord 1).val=n+1 :=by rw [Comp.wordAdd_val,source.size_eq]
  simp only [Comp.cost] at parentGenerated depthGenerated
  simp only [Comp.cost]
  grind only

@[inline] def RetainedAugmentedTree.asSource {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live) : RetainedTreeSource forest.augment where
  sizeWord:=tree.sizeWord
  size_eq:=tree.size_eq
  readParent:=fun i=>readRetainedScalar tree.parents tree.parents_owned (Fin.cast tree.size_eq.symm i)
  parent_eq:=by intro i;simpa only [readRetainedScalar_val,Fin.val_cast] using tree.parent_eq i
  readDepth:=fun i=>readRetainedScalar tree.depths tree.depths_owned (Fin.cast tree.size_eq.symm i)
  depth_eq:=by intro i;simpa only [readRetainedScalar_val,Fin.val_cast] using tree.depth_eq i

end SSSP.Primitives
