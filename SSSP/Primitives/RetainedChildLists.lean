import SSSP.Primitives.RetainedBucketCorrectness
import SSSP.Primitives.HandleBucketViews

/-! Materialized ordered child lists as head/link word columns. The parent
column is read by the actual insertion loop; filtered lists are proof views. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

@[inline] def retainedParentKey {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (parents : RetainedScalarArray capacity ℕ n) (owned : ScalarArrayOwnership live parents)
    (bounded : ∀i : Fin n,parents.cells[i.val]'(by rw [parents.size_eq];exact i.isLt)≤n)
    (keyCount : ℕ) (count_eq : keyCount=n+1) (i : Fin n) : Comp (Fin keyCount) :=
  Comp.bindProduced (readRetainedScalar parents owned i) fun code same=>
    Comp.pure ⟨code,by
      rw [count_eq,←same,readRetainedScalar_val]
      exact Nat.lt_succ_of_le (bounded i)⟩

structure RetainedChildLists {capacity n : ℕ}
    (parents : RetainedScalarArray capacity ℕ n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  keyCount : ℕ
  keyCount_eq : keyCount=n+1
  heads : RetainedScalarArray capacity ℕ keyCount
  next : RetainedScalarArray capacity ℕ n
  heads_owned : ScalarArrayOwnership (next.span::heads.span::live) heads
  next_owned : ScalarArrayOwnership (next.span::heads.span::live) next
  separate : heads.span.Disjoint next.span
  head_le : ∀i : Fin keyCount,heads.cells[i.val]'(by rw [heads.size_eq];exact i.isLt)≤n
  next_le : ∀i : Fin n,next.cells[i.val]'(by rw [next.size_eq];exact i.isLt)≤n
  advances : ∀i : Fin n,i.val<next.cells[i.val]'(by rw [next.size_eq];exact i.isLt)
  cursor_eq : after.cursor=before.cursor+3+keyCount+3+n
  bounded : ∀span∈next.span::heads.span::live,span.limit≤after.cursor

@[inline] def RetainedChildLists.buckets {capacity n : ℕ}
    {parents : RetainedScalarArray capacity ℕ n} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (children : RetainedChildLists parents before live) :
    RetainedHandleBuckets capacity n children.keyCount (children.next.span::children.heads.span::live) where
  heads:=children.heads
  next:=children.next
  heads_owned:=children.heads_owned
  next_owned:=children.next_owned
  separate:=children.separate
  head_le:=children.head_le
  next_le:=children.next_le
  advances:=children.advances

noncomputable def buildRetainedChildLists {capacity : ℕ} (size : ℕ)
    (parents : RetainedScalarArray capacity ℕ size) (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (owned : ScalarArrayOwnership live parents)
    (parentBound : ∀i : Fin size,parents.cells[i.val]'(by rw [parents.size_eq];exact i.isLt)≤size)
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+(size+1)+3+size≤capacity) :
    Comp (RetainedChildLists parents before live) :=by
  let count:=Comp.wordAdd size 1
  have countEq : count.val=size+1 :=rfl
  let allocateCall:=Comp.emit .call ()
  let allocation:=allocateRetainedBuckets size count.val before live bounded disjoint
    (by rw [countEq];exact space)
  let reader:=retainedParentKey parents owned parentBound count.val countEq
  let buildCall:=Comp.emit .call ()
  let built:=RetainedHandleBuckets.build reader size (le_refl _) allocation.val.buckets allocation.val.headsAbove
  have spans:=RetainedHandleBuckets.build_spans reader size (le_refl _) allocation.val.buckets allocation.val.headsAbove
  have inventory : built.val.next.span::built.val.heads.span::live=
      allocation.val.next.span::allocation.val.heads.span::live :=by rw [spans.1,spans.2];rfl
  let result : RetainedChildLists parents before live := {
    after:=allocation.val.after
    keyCount:=count.val
    keyCount_eq:=countEq
    heads:=built.val.heads
    next:=built.val.next
    heads_owned:=by rw [inventory];exact built.val.heads_owned
    next_owned:=by rw [inventory];exact built.val.next_owned
    separate:=built.val.separate
    head_le:=built.val.head_le
    next_le:=built.val.next_le
    advances:=built.val.advances
    cursor_eq:=allocation.val.cursor_eq
    bounded:=by rw [inventory];exact allocation.val.bounded }
  exact ⟨result,count.trace++allocateCall.trace++allocation.trace++buildCall.trace++built.trace⟩

theorem buildRetainedChildLists_cost {capacity : ℕ} (size : ℕ)
    (parents : RetainedScalarArray capacity ℕ size) (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (owned : ScalarArrayOwnership live parents)
    (parentBound : ∀i : Fin size,parents.cells[i.val]'(by rw [parents.size_eq];exact i.isLt)≤size)
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+(size+1)+3+size≤capacity) :
    (buildRetainedChildLists size parents before live owned parentBound bounded disjoint space).cost≤37*size+45 :=by
  have readerBound : ∀count (same : count=size+1) (i : Fin size),
      (retainedParentKey parents owned parentBound count same i).cost≤4 :=by
    intro count same i
    simp only [retainedParentKey,Comp.bindProduced_cost,Comp.pure_cost,Nat.add_zero,readRetainedScalar_cost,le_refl]
  have buildBound : ∀count (same : count=size+1) (inventory : List (ScalarSpan capacity))
      (buckets : RetainedHandleBuckets capacity size count inventory)
      (lower : RetainedHandleBuckets.HeadsAbove size buckets),
      (RetainedHandleBuckets.build (retainedParentKey parents owned parentBound count same)
        size (le_refl _) buckets lower).cost≤21*size+2 :=by
    intro count same inventory buckets lower
    exact RetainedHandleBuckets.build_cost _ 4 (readerBound count same) size (le_refl _) buckets lower
  unfold buildRetainedChildLists
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.wordAdd_cost,Comp.emit_cost,allocateRetainedBuckets_cost,Comp.wordAdd_val]
  simp only [Comp.cost] at buildBound
  simp only [Comp.cost]
  grind only

@[inline] def RetainedChildLists.first {capacity n : ℕ}
    {parents : RetainedScalarArray capacity ℕ n} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (children : RetainedChildLists parents before live)
    (vertex : Fin n) : Comp ℕ :=
  Comp.bindProduced (Comp.wordAdd vertex.val 1) fun key same=>
    readRetainedScalar children.heads children.heads_owned
      ⟨key,by rw [←same,Comp.wordAdd_val,children.keyCount_eq];have:=vertex.isLt;omega⟩

@[simp] theorem RetainedChildLists.first_cost {capacity n : ℕ}
    {parents : RetainedScalarArray capacity ℕ n} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (children : RetainedChildLists parents before live)
    (vertex : Fin n) : (children.first vertex).cost=5 :=by
  simp only [first,Comp.bindProduced_cost,Comp.wordAdd_cost,readRetainedScalar_cost]

@[inline] def RetainedChildLists.follow {capacity n : ℕ}
    {parents : RetainedScalarArray capacity ℕ n} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (children : RetainedChildLists parents before live)
    (vertex : Fin n) : Comp ℕ :=readRetainedScalar children.next children.next_owned vertex

@[simp] theorem RetainedChildLists.follow_cost {capacity n : ℕ}
    {parents : RetainedScalarArray capacity ℕ n} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (children : RetainedChildLists parents before live)
    (vertex : Fin n) : (children.follow vertex).cost=4 :=readRetainedScalar_cost _ _ _

theorem buildRetainedChildLists_chain {capacity : ℕ} (size : ℕ)
    (parents : RetainedScalarArray capacity ℕ size) (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (owned : ScalarArrayOwnership live parents)
    (parentBound : ∀i : Fin size,parents.cells[i.val]'(by rw [parents.size_eq];exact i.isLt)≤size)
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+(size+1)+3+size≤capacity)
    (key : Fin (size+1)) :
    (buildRetainedChildLists size parents before live owned parentBound bounded disjoint space).val.buckets.chain key=
      (List.finRange size).filter (fun i=>decide
        (parents.cells[i.val]'(by rw [parents.size_eq];exact i.isLt)=key.val)) :=by
  let allocation:=allocateRetainedBuckets size (size+1) before live bounded disjoint space
  have stored:=allocation.val.built_chain (retainedParentKey parents owned parentBound (size+1) rfl) key
  have viewEq : (buildRetainedChildLists size parents before live owned parentBound bounded disjoint space).val.buckets.chain key=
      (RetainedHandleBuckets.build (retainedParentKey parents owned parentBound (size+1) rfl)
        size (le_refl _) allocation.val.buckets allocation.val.headsAbove).val.chain key :=by
    apply RetainedHandleBuckets.chain_congr
    · intro index;rfl
    · intro index;rfl
  rw [viewEq]
  simpa only [retainedParentKey,Comp.bindProduced_val,Comp.pure_val,readRetainedScalar_val,Fin.ext_iff] using stored

end SSSP.Primitives
