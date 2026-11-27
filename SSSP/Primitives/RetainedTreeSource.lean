import SSSP.Primitives.TreeForest
import SSSP.Primitives.RetainedScalarGeneration

/-! Charged readers for an input forest, followed by the actual scalar readers
for adding the super-root. Forest functions appear only in erased value laws;
preprocessing invokes the supplied readers and keeps their full traces. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

/-- Proof-only denotation of the optional-parent word encoding. -/
def encodedTreeParent {n : ℕ} : Option (Fin n)→ℕ
  | none=>0
  | some parent=>parent.val+1

structure RetainedTreeSource {n : ℕ} (forest : RootedForest n) where
  sizeWord : ℕ
  size_eq : sizeWord=n
  readParent : Fin n→Comp ℕ
  parent_eq : ∀i,(readParent i).val=encodedTreeParent (forest.parent i)
  readDepth : Fin n→Comp ℕ
  depth_eq : ∀i,(readDepth i).val=forest.depth i

namespace RetainedTreeSource
variable {n : ℕ} {forest : RootedForest n}

@[inline] noncomputable def augmentedParent (source : RetainedTreeSource forest)
    (nodeCount : ℕ) (count_eq : nodeCount=n+1) (i : Fin (n+1)) : Comp ℕ :=by
  let tested:=Comp.wordLt i.val source.sizeWord
  let branch:=Comp.branchValue tested.val
  if ordinary : branch.val=true then
    have inside : i.val<n :=by
      have h:=of_decide_eq_true (show decide (i.val<source.sizeWord)=true from ordinary)
      rwa [source.size_eq] at h
    let parent:=Comp.invoke fun _=>source.readParent ⟨i.val,inside⟩
    let zero:=Comp.wordEq parent.val 0
    let selected:=Comp.branchValue zero.val
    let value:=if selected.val then nodeCount else parent.val
    exact ⟨value,tested.trace++branch.trace++parent.trace++zero.trace++selected.trace⟩
  else
    let zero:=Comp.wordAdd 0 0
    exact ⟨zero.val,tested.trace++branch.trace++zero.trace⟩

@[inline] noncomputable def augmentedDepth (source : RetainedTreeSource forest)
    (i : Fin (n+1)) : Comp ℕ :=by
  let tested:=Comp.wordLt i.val source.sizeWord
  let branch:=Comp.branchValue tested.val
  if ordinary : branch.val=true then
    have inside : i.val<n :=by
      have h:=of_decide_eq_true (show decide (i.val<source.sizeWord)=true from ordinary)
      rwa [source.size_eq] at h
    let depth:=Comp.invoke fun _=>source.readDepth ⟨i.val,inside⟩
    let next:=Comp.wordAdd depth.val 1
    exact ⟨next.val,tested.trace++branch.trace++depth.trace++next.trace⟩
  else
    let zero:=Comp.wordAdd 0 0
    exact ⟨zero.val,tested.trace++branch.trace++zero.trace⟩

theorem augmentedParent_cost (source : RetainedTreeSource forest)
    (nodeCount : ℕ) (count_eq : nodeCount=n+1) (i : Fin (n+1))
    (B : ℕ) (bound : ∀j,(source.readParent j).cost≤B) :
    (source.augmentedParent nodeCount count_eq i).cost≤B+5 :=by
  unfold augmentedParent
  dsimp only
  split_ifs
  all_goals
    simp only [Comp.cost,List.length_append]
    have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
    simp only [asCost,Comp.wordLt_cost,Comp.branchValue_cost,Comp.invoke_cost,
      Comp.wordEq_cost,Comp.wordAdd_cost]
    grind only

theorem augmentedDepth_cost (source : RetainedTreeSource forest)
    (i : Fin (n+1)) (B : ℕ) (bound : ∀j,(source.readDepth j).cost≤B) :
    (source.augmentedDepth i).cost≤B+4 :=by
  unfold augmentedDepth
  dsimp only
  split_ifs
  all_goals
    simp only [Comp.cost,List.length_append]
    have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
    simp only [asCost,Comp.wordLt_cost,Comp.branchValue_cost,Comp.invoke_cost,Comp.wordAdd_cost]
    grind only

theorem augmentedParent_val (source : RetainedTreeSource forest)
    (nodeCount : ℕ) (count_eq : nodeCount=n+1) (i : Fin (n+1)) :
    (source.augmentedParent nodeCount count_eq i).val=encodedTreeParent (forest.augment.parent i) :=by
  unfold augmentedParent
  dsimp only
  by_cases inside : i.val<n
  · have selected : decide (i.val<source.sizeWord)=true :=by rw [source.size_eq];exact decide_eq_true inside
    simp only [Comp.wordLt_val,Comp.branchValue_val,selected,↓reduceDIte,
      Comp.invoke_val,Comp.wordEq_val]
    let original : Fin n:=⟨i.val,inside⟩
    have same : i=Fin.castSucc original :=Fin.ext rfl
    change (if decide ((source.readParent original).val=0)=true then nodeCount else (source.readParent original).val)=_
    rw [source.parent_eq]
    have parentEq : forest.augment.parent i=forest.augment.parent (Fin.castSucc original) :=
      congrArg forest.augment.parent same
    rw [parentEq]
    cases parent : forest.parent original with
    | none=>rw [forest.augment_parent_castSucc_none parent];simp only [encodedTreeParent,decide_true,ite_true,Fin.val_last,count_eq]
    | some p=>rw [forest.augment_parent_castSucc_some parent];simp only [encodedTreeParent,Fin.val_castSucc,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,ite_false]
  · have selected : decide (i.val<source.sizeWord)=false :=by rw [source.size_eq];exact decide_eq_false inside
    simp only [Comp.wordLt_val,Comp.branchValue_val,selected,Bool.false_eq_true,↓reduceDIte,Comp.wordAdd_val,Nat.zero_add]
    have same : i=Fin.last n :=Fin.ext (show i.val=n by have:=i.isLt;omega)
    rw [same,forest.augment_parent_last]
    rfl

theorem augmentedDepth_val (source : RetainedTreeSource forest) (i : Fin (n+1)) :
    (source.augmentedDepth i).val=forest.augment.depth i :=by
  unfold augmentedDepth
  dsimp only
  by_cases inside : i.val<n
  · have selected : decide (i.val<source.sizeWord)=true :=by rw [source.size_eq];exact decide_eq_true inside
    simp only [Comp.wordLt_val,Comp.branchValue_val,selected,↓reduceDIte,
      Comp.invoke_val,Comp.wordAdd_val,source.depth_eq]
    let original : Fin n:=⟨i.val,inside⟩
    have same : i=Fin.castSucc original :=Fin.ext rfl
    change forest.depth original+1=forest.augment.depth i
    exact ((congrArg forest.augment.depth same).trans (forest.augment_depth_castSucc original)).symm
  · have selected : decide (i.val<source.sizeWord)=false :=by rw [source.size_eq];exact decide_eq_false inside
    simp only [Comp.wordLt_val,Comp.branchValue_val,selected,Bool.false_eq_true,↓reduceDIte,Comp.wordAdd_val,Nat.zero_add]
    have same : i=Fin.last n :=Fin.ext (show i.val=n by have:=i.isLt;omega)
    rw [same,forest.augment_depth_last]
end RetainedTreeSource
end SSSP.Primitives
