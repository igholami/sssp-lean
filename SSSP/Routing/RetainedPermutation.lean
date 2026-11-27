import SSSP.Routing.PermutationSwapLaws
import SSSP.Primitives.RetainedScalarArray
import SSSP.Primitives.ScalarGeneration

/-! Actual permutation routing uses two retained scalar columns. The Equiv
projection is a specification view of those cells, never a chain of updates.
The live inventory is a ghost type index; no algorithm enumerates it. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

structure RetainedPermutation (capacity n : ℕ) (live : List (ScalarSpan capacity)) where
  forward : RetainedScalarArray capacity (Fin n) n
  inverse : RetainedScalarArray capacity (Fin n) n
  forwardOwned : ScalarArrayOwnership live forward
  inverseOwned : ScalarArrayOwnership live inverse
  leftInverse : ∀i : Fin n,
    inverse.cells[(forward.cells[i.val]'(by rw [forward.size_eq];exact i.isLt)).val]'
      (by rw [inverse.size_eq];exact (forward.cells[i.val]'(by rw [forward.size_eq];exact i.isLt)).isLt)=i
  rightInverse : ∀i : Fin n,
    forward.cells[(inverse.cells[i.val]'(by rw [inverse.size_eq];exact i.isLt)).val]'
      (by rw [forward.size_eq];exact (inverse.cells[i.val]'(by rw [inverse.size_eq];exact i.isLt)).isLt)=i

namespace RetainedPermutation
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

def asEquiv (cache : RetainedPermutation capacity n live) : Equiv.Perm (Fin n) where
  toFun:=fun i=>cache.forward.cells[i.val]'(by rw [cache.forward.size_eq];exact i.isLt)
  invFun:=fun i=>cache.inverse.cells[i.val]'(by rw [cache.inverse.size_eq];exact i.isLt)
  left_inv:=cache.leftInverse
  right_inv:=cache.rightInverse

def readForward (cache : RetainedPermutation capacity n live) (i : Fin n) : Comp (Fin n) :=
  readRetainedScalar cache.forward cache.forwardOwned i

def readInverse (cache : RetainedPermutation capacity n live) (i : Fin n) : Comp (Fin n) :=
  readRetainedScalar cache.inverse cache.inverseOwned i

@[simp] theorem readForward_val (cache : RetainedPermutation capacity n live) (i : Fin n) :
    (cache.readForward i).val=cache.asEquiv i :=readRetainedScalar_val _ _ _
@[simp] theorem readInverse_val (cache : RetainedPermutation capacity n live) (i : Fin n) :
    (cache.readInverse i).val=cache.asEquiv.symm i :=readRetainedScalar_val _ _ _
@[simp] theorem readForward_cost (cache : RetainedPermutation capacity n live) (i : Fin n) :
    (cache.readForward i).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readInverse_cost (cache : RetainedPermutation capacity n live) (i : Fin n) :
    (cache.readInverse i).cost=4 :=readRetainedScalar_cost _ _ _

private theorem writeValue {α : Type} (table : RetainedScalarArray capacity α n)
    (permission : ScalarArrayOwnership live table) (i : Fin n) (value : α) (j : Fin n) :
    (writeRetainedScalar table permission i value).val.cells[j.val]'
      (by rw [(writeRetainedScalar table permission i value).val.size_eq];exact j.isLt)=
      Function.update (fun k : Fin n=>table.cells[k.val]'(by rw [table.size_eq];exact k.isLt)) i value j :=by
  rw [writeRetainedScalar_at]
  by_cases same : i=j
  · subst j;simp
  · simp only [same,↓reduceIte,Function.update_of_ne (Ne.symm same)]

noncomputable def swap (cache : RetainedPermutation capacity n live) (i j : Fin n) :
    Comp (RetainedPermutation capacity n live) :=by
  let first:=cache.readInverse i
  let second:=cache.readInverse j
  let forward1:=writeRetainedScalar cache.forward cache.forwardOwned first.val j
  have ownedForward1:=writeRetainedScalar_owned cache.forward cache.forwardOwned first.val j
  let forward2:=writeRetainedScalar forward1.val ownedForward1 second.val i
  have ownedForward2:=writeRetainedScalar_owned forward1.val ownedForward1 second.val i
  let inverse1:=writeRetainedScalar cache.inverse cache.inverseOwned i second.val
  have ownedInverse1:=writeRetainedScalar_owned cache.inverse cache.inverseOwned i second.val
  let inverse2:=writeRetainedScalar inverse1.val ownedInverse1 j first.val
  have ownedInverse2:=writeRetainedScalar_owned inverse1.val ownedInverse1 j first.val
  let reference:=Equiv.swap i j*cache.asEquiv
  have forwardValue (x : Fin n) : forward2.val.cells[x.val]'(by rw [forward2.val.size_eq];exact x.isLt)=reference x :=by
    rw [writeValue]
    have one : (fun k : Fin n=>forward1.val.cells[k.val]'(by rw [forward1.val.size_eq];exact k.isLt))=
        Function.update cache.asEquiv first.val j :=by
      funext k
      exact writeValue cache.forward cache.forwardOwned first.val j k
    rw [one]
    change Function.update (Function.update cache.asEquiv first.val j) second.val i x=reference x
    rw [readInverse_val,readInverse_val]
    exact swapCache_forward cache.asEquiv i j x
  have inverseValue (x : Fin n) : inverse2.val.cells[x.val]'(by rw [inverse2.val.size_eq];exact x.isLt)=reference.symm x :=by
    rw [writeValue]
    have one : (fun k : Fin n=>inverse1.val.cells[k.val]'(by rw [inverse1.val.size_eq];exact k.isLt))=
        Function.update cache.asEquiv.symm i second.val :=by
      funext k
      exact writeValue cache.inverse cache.inverseOwned i second.val k
    rw [one]
    change Function.update (Function.update cache.asEquiv.symm i second.val) j first.val x=reference.symm x
    rw [readInverse_val,readInverse_val]
    exact swapCache_inverse cache.asEquiv i j x
  let result : RetainedPermutation capacity n live:={
    forward:=forward2.val
    inverse:=inverse2.val
    forwardOwned:=ownedForward2
    inverseOwned:=ownedInverse2
    leftInverse:=by intro x;rw [forwardValue,inverseValue];exact reference.symm_apply_apply x
    rightInverse:=by intro x;rw [inverseValue,forwardValue];exact reference.apply_symm_apply x }
  exact ⟨result,first.trace++second.trace++forward1.trace++forward2.trace++inverse1.trace++inverse2.trace⟩

@[simp] theorem swap_val (cache : RetainedPermutation capacity n live) (i j : Fin n) :
    (cache.swap i j).val.asEquiv=Equiv.swap i j*cache.asEquiv :=by
  apply Equiv.ext
  intro x
  simp only [swap,asEquiv,writeValue,readInverse_val]
  exact swapCache_forward cache.asEquiv i j x

@[simp] theorem swap_cost (cache : RetainedPermutation capacity n live) (i j : Fin n) :
    (cache.swap i j).cost=24 :=by
  unfold swap
  simp only [Comp.cost,List.length_append]
  change (cache.readInverse i).cost+(cache.readInverse j).cost+
    (writeRetainedScalar _ _ _ _).cost+(writeRetainedScalar _ _ _ _).cost+
    (writeRetainedScalar _ _ _ _).cost+(writeRetainedScalar _ _ _ _).cost=24
  simp only [readInverse_cost,writeRetainedScalar_cost]

end RetainedPermutation
private noncomputable def initializeIdentityColumn {capacity : ℕ} (n : ℕ)
    (span : ScalarSpan capacity) (lengthEq : span.length=n) :
    Comp (InitializedScalarArray (Fin n) n) :=by
  cases n with
  | zero =>
    let empty : InitializedScalarArray (Fin 0) 0 := {
      cells := #[]
      size_eq := rfl
      initialized := by
        refine ⟨rfl,le_rfl,?_⟩
        intro i hi;omega }
    exact ⟨empty,[.wordCmp,.branch]⟩
  | succ n =>
    -- The iteration index is already a word register; returning it aliases
    -- that register. The generator charges its store and counter advance.
    let run:=generateScalarsInSpan (.index (n+1)) span (n+1) lengthEq
      (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) (fun i=>Comp.pure i)
    have size : run.val.size=n+1 :=generateScalarsInSpan_size _ _ _ _ _ _
    have full : InitializedScalarPrefix run.val.toList run.val (n+1) :=by
      refine ⟨by simpa only [Array.length_toList],by simpa only [Array.length_toList,size] using le_rfl,?_⟩
      intro i hi;simp only [Array.getElem_toList]
    exact ⟨⟨run.val,size,full⟩,[.wordCmp,.branch]++run.trace⟩

private theorem initializeIdentityColumn_at {capacity : ℕ} (n : ℕ)
    (span : ScalarSpan capacity) (lengthEq : span.length=n) (i : Fin n) :
    (initializeIdentityColumn n span lengthEq).val.cells[i.val]'
      (by rw [(initializeIdentityColumn n span lengthEq).val.size_eq];exact i.isLt)=i :=by
  cases n with
  | zero =>exact Fin.elim0 i
  | succ n =>
    exact generateScalarsInSpan_at (.index (n+1)) span (n+1) lengthEq
      (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) (fun i=>Comp.pure i) i

private theorem initializeIdentityColumn_cost {capacity : ℕ} (n : ℕ)
    (span : ScalarSpan capacity) (lengthEq : span.length=n) :
    (initializeIdentityColumn n span lengthEq).cost≤9*n+7 :=by
  cases n with
  | zero=>simp [initializeIdentityColumn,Comp.cost]
  | succ n=>
    have run:=generateScalarsInSpan_cost (.index (n+1)) span (n+1) lengthEq
      (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) (fun i=>Comp.pure i) 0 (fun _=>le_rfl)
    unfold initializeIdentityColumn
    simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
    change 2+(generateScalarsInSpan _ _ _ _ _ _).cost≤_
    omega

/-- Frame extension: allocation of a disjoint output column preserves both
permutation columns and the inverse invariant. This changes no runtime data. -/
def RetainedPermutation.extend {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (permutation : RetainedPermutation capacity n live) {α : Type} {k : ℕ}
    {before : ScalarArena capacity} (allocation : RetainedScalarAllocation α k before live) :
    RetainedPermutation capacity n (allocation.table.span::live) where
  forward:=permutation.forward
  inverse:=permutation.inverse
  forwardOwned:=allocation.preserveOwnership permutation.forward permutation.forwardOwned
  inverseOwned:=allocation.preserveOwnership permutation.inverse permutation.inverseOwned
  leftInverse:=permutation.leftInverse
  rightInverse:=permutation.rightInverse

@[simp] theorem RetainedPermutation.extend_asEquiv {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (permutation : RetainedPermutation capacity n live) {α : Type} {k : ℕ}
    {before : ScalarArena capacity} (allocation : RetainedScalarAllocation α k before live) :
    (permutation.extend allocation).asEquiv=permutation.asEquiv :=rfl

structure RetainedPermutationInitialization {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  first : RetainedScalarAllocation (Fin n) n before live
  second : RetainedScalarAllocation (Fin n) n first.after (first.table.span::live)
  cache : RetainedPermutation capacity n (second.table.span::first.table.span::live)
  forward_eq : cache.forward=first.table
  inverse_eq : cache.inverse=second.table
  identity : cache.asEquiv=Equiv.refl (Fin n)

/-- Initialize both identity columns in fresh, disjoint spans after all
currently live arrays. `space` is derived from the caller's arena capacity;
it is not an assumed operation bound. -/
noncomputable def buildRetainedIdentityPermutation {capacity : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+6+2*n≤capacity) :
    Comp (RetainedPermutationInitialization n before live) :=by
  have space1 : before.cursor+3+n≤capacity :=by omega
  let first:=allocateRetainedScalarArray (.index n) before live bounded disjoint n space1
    (initializeIdentityColumn n)
  have firstCursor : first.val.after.cursor=before.cursor+3+n :=by
    rw [first.val.cursor_eq,first.val.table.span.limit_eq,
      first.val.table.span.payload_eq,first.val.header_eq,first.val.table.span_length_eq]
  have bounded1 : ∀span∈first.val.table.span::live,span.limit≤first.val.after.cursor :=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span;exact le_of_eq first.val.cursor_eq.symm
    · exact (bounded span old).trans (by rw [firstCursor];omega)
  have space2 : first.val.after.cursor+3+n≤capacity :=by rw [firstCursor];omega
  let second:=allocateRetainedScalarArray (.index n) first.val.after (first.val.table.span::live)
    bounded1 first.val.owned.2 n space2 (initializeIdentityColumn n)
  have forwardOwned:=second.val.preserveOwnership first.val.table first.val.owned
  have firstAt (i : Fin n) : first.val.table.cells[i.val]'(by rw [first.val.table.size_eq];exact i.isLt)=i :=by
    exact initializeIdentityColumn_at n (allocateScalarSpan before n space1).val.span
      (allocateScalarSpan before n space1).val.length_eq i
  have secondAt (i : Fin n) : second.val.table.cells[i.val]'(by rw [second.val.table.size_eq];exact i.isLt)=i :=by
    exact initializeIdentityColumn_at n (allocateScalarSpan first.val.after n space2).val.span
      (allocateScalarSpan first.val.after n space2).val.length_eq i
  let cache : RetainedPermutation capacity n (second.val.table.span::first.val.table.span::live):={
    forward:=first.val.table
    inverse:=second.val.table
    forwardOwned:=forwardOwned
    inverseOwned:=second.val.owned
    leftInverse:=by intro i;simp only [firstAt,secondAt]
    rightInverse:=by intro i;simp only [secondAt,firstAt] }
  have identity : cache.asEquiv=Equiv.refl (Fin n) :=by
    apply Equiv.ext
    exact firstAt
  exact ⟨⟨first.val,second.val,cache,rfl,rfl,identity⟩,first.trace++second.trace⟩

@[simp] theorem buildRetainedIdentityPermutation_val {capacity : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+6+2*n≤capacity) :
    (buildRetainedIdentityPermutation before live bounded disjoint n space).val.cache.asEquiv=
      Equiv.refl (Fin n) :=
  (buildRetainedIdentityPermutation before live bounded disjoint n space).val.identity

theorem buildRetainedIdentityPermutation_cost {capacity : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+6+2*n≤capacity) :
    (buildRetainedIdentityPermutation before live bounded disjoint n space).cost≤18*n+36 :=by
  unfold buildRetainedIdentityPermutation
  simp only [Comp.cost,List.length_append]
  change (allocateRetainedScalarArray _ _ _ _ _ _ _ _).cost+
    (allocateRetainedScalarArray _ _ _ _ _ _ _ _).cost≤_
  rw [allocateRetainedScalarArray_cost,allocateRetainedScalarArray_cost]
  calc _≤(11+(9*n+7))+(11+(9*n+7)) :=by
          apply Nat.add_le_add
          · exact Nat.add_le_add_left (initializeIdentityColumn_cost n _ _) 11
          · exact Nat.add_le_add_left (initializeIdentityColumn_cost n _ _) 11
       _=18*n+36 :=by omega

end SSSP.Routing
