import SSSP.Primitives.CountedStorage
import SSSP.Primitives.ScalarArena

/-! Scalar arrays bound to actual bounded-arena spans. Ownership is an explicit
ghost inventory permission, never inferred from a table value. Returning a
table does not release its span. Input span metadata are already-loaded fixed register descriptors. Payload
copies use wordAdd(x+0), and cell instructions name their computed address.
Caller blocks that load descriptors from object tables must account for those
loads separately. The entry algorithm must construct the arena
and maintain the complete inventory through allocation and last-use release. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedScalarArray (capacity : ℕ) (α : Type) (n : ℕ) where
  span : ScalarSpan capacity
  span_length_eq : span.length=n
  cells : Array α
  size_eq : cells.size=n
  scalar : Nonempty (ScalarCell α)
  initialized : InitializedScalarPrefix cells.toList cells n

def ScalarArrayOwnership {capacity n : ℕ} {α : Type} (live : List (ScalarSpan capacity))
    (table : RetainedScalarArray capacity α n) : Prop :=
  table.span∈live ∧live.Pairwise ScalarSpan.Disjoint

structure InitializedScalarArray (α : Type) (n : ℕ) where
  cells : Array α
  size_eq : cells.size=n
  initialized : InitializedScalarPrefix cells.toList cells n

structure RetainedScalarAllocation {capacity : ℕ} (α : Type) (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  table : RetainedScalarArray capacity α n
  header_eq : table.span.header=before.cursor
  cursor_eq : after.cursor=table.span.limit
  owned : ScalarArrayOwnership (table.span::live) table
  old_before : ∀span∈live,span.limit≤table.span.header

/-- Allocate one disjoint live span and run the actual initializer on that
returned span. The initializer trace is retained in full; no cost premise is
accepted. Its unread logical array view can be supplied by its own callback. -/
def allocateRetainedScalarArray {capacity : ℕ} {α : Type} (kind : ScalarCell α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+3+n≤capacity)
    (initBody : (span : ScalarSpan capacity)→span.length=n→Comp (InitializedScalarArray α n)) :
    Comp (RetainedScalarAllocation α n before live) :=by
  let reservation:=allocateScalarSpan before n space
  let initialized:=initBody reservation.val.span reservation.val.length_eq
  have old_before : ∀span∈live,span.limit≤reservation.val.span.header :=by
    intro span hm
    rw [reservation.val.header_eq]
    exact bounded span hm
  have hd : (reservation.val.span::live).Pairwise ScalarSpan.Disjoint :=by
    apply List.pairwise_cons.mpr
    refine ⟨?_,disjoint⟩
    intro span hm
    exact Or.inr (old_before span hm)
  let table : RetainedScalarArray capacity α n := {
    span:=reservation.val.span
    span_length_eq:=reservation.val.length_eq
    cells:=initialized.val.cells
    size_eq:=initialized.val.size_eq
    scalar:=⟨kind⟩
    initialized:=initialized.val.initialized }
  exact {
    val := {
      after:=reservation.val.after
      table:=table
      header_eq:=reservation.val.header_eq
      cursor_eq:=reservation.val.cursor_eq
      owned:=⟨List.mem_cons_self,hd⟩
      old_before:=old_before }
    trace:=[.call]++reservation.trace++[.call]++initialized.trace }

theorem allocateRetainedScalarArray_cost {capacity : ℕ} {α : Type} (kind : ScalarCell α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+3+n≤capacity)
    (initBody : (span : ScalarSpan capacity)→span.length=n→Comp (InitializedScalarArray α n)) :
    (allocateRetainedScalarArray kind before live bounded disjoint n space initBody).cost=
      11+(initBody (allocateScalarSpan before n space).val.span (allocateScalarSpan before n space).val.length_eq).cost :=by
  unfold allocateRetainedScalarArray
  simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
  have h:=allocateScalarSpan_cost before n space
  simp only [Comp.cost] at h
  omega

@[inline] def readRetainedScalar {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (_permission : ScalarArrayOwnership live table)
    (i : Fin n) : Comp α :=by
  let base:=Comp.emit .wordAdd (table.span.payload+0)
  let address:=Comp.emit .wordAdd (base.val+i.val)
  let offset:=Comp.emit .wordSub (address.val-base.val)
  have hoffset : offset.val=i.val :=Nat.add_sub_cancel_left _ _
  let value:=Comp.emit .arrayRead (address.val,table.cells[offset.val]'(by rw [hoffset,table.size_eq];exact i.isLt))
  exact {val:=value.val.2,trace:=base.trace++address.trace++offset.trace++value.trace}

theorem readRetainedScalar_val {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (permission : ScalarArrayOwnership live table)
    (i : Fin n) : (readRetainedScalar table permission i).val=table.cells[i.val]'(by rw [table.size_eq];exact i.isLt) :=by
  simp only [readRetainedScalar,Comp.emit_val,Nat.add_sub_cancel_left]

theorem readRetainedScalar_cost {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (permission : ScalarArrayOwnership live table)
    (i : Fin n) : (readRetainedScalar table permission i).cost=4 :=rfl

@[inline] def writeRetainedScalar {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (_permission : ScalarArrayOwnership live table)
    (i : Fin n) (value : α) : Comp (RetainedScalarArray capacity α n) :=by
  let base:=Comp.emit .wordAdd (table.span.payload+0)
  let address:=Comp.emit .wordAdd (base.val+i.val)
  let offset:=Comp.emit .wordSub (address.val-base.val)
  have hoffset : offset.val=i.val :=Nat.add_sub_cancel_left _ _
  have hi : offset.val<table.cells.size :=by rw [hoffset,table.size_eq];exact i.isLt
  let cells:=Comp.emit .arrayWrite (address.val,table.cells.set offset.val value hi)
  have hs : cells.val.2.size=n :=by change (table.cells.set offset.val value hi).size=n;simpa only [Array.size_set] using table.size_eq
  have hf : InitializedScalarPrefix cells.val.2.toList cells.val.2 n :=by
    refine ⟨by simpa only [Array.length_toList],by simpa only [Array.length_toList,hs] using (le_rfl : n≤n),?_⟩
    intro j hj
    simp only [Array.getElem_toList]
  exact {
    val := {
      span:=table.span
      span_length_eq:=table.span_length_eq
      cells:=cells.val.2
      size_eq:=hs
      scalar:=table.scalar
      initialized:=hf }
    trace:=base.trace++address.trace++offset.trace++cells.trace }

theorem writeRetainedScalar_cells {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (permission : ScalarArrayOwnership live table)
    (i : Fin n) (value : α) :
    (writeRetainedScalar table permission i value).val.cells=
      table.cells.set i.val value (by rw [table.size_eq];exact i.isLt) :=by
  simp only [writeRetainedScalar,Comp.emit_val,Nat.add_sub_cancel_left]

theorem writeRetainedScalar_span {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (permission : ScalarArrayOwnership live table)
    (i : Fin n) (value : α) : (writeRetainedScalar table permission i value).val.span=table.span :=rfl

theorem writeRetainedScalar_owned {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (permission : ScalarArrayOwnership live table)
    (i : Fin n) (value : α) : ScalarArrayOwnership live (writeRetainedScalar table permission i value).val :=by
  unfold ScalarArrayOwnership
  rw [writeRetainedScalar_span]
  exact permission

theorem writeRetainedScalar_cost {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (permission : ScalarArrayOwnership live table)
    (i : Fin n) (value : α) : (writeRetainedScalar table permission i value).cost=4 :=rfl

theorem RetainedScalarAllocation.preserveOwnership {capacity n m : ℕ} {α β : Type}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (allocation : RetainedScalarAllocation α n before live)
    (old : RetainedScalarArray capacity β m) (permission : ScalarArrayOwnership live old) :
    ScalarArrayOwnership (allocation.table.span::live) old :=
  ⟨List.mem_cons_of_mem _ permission.1,allocation.owned.2⟩

theorem retainedScalar_address_bound {capacity n : ℕ} {α : Type}
    (table : RetainedScalarArray capacity α n) (i : Fin n) :
    table.span.payload+i.val<table.span.limit ∧table.span.limit≤capacity :=by
  refine ⟨?_,table.span.limit_le⟩
  rw [table.span.limit_eq,table.span_length_eq]
  omega

theorem writeRetainedScalar_at {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (permission : ScalarArrayOwnership live table)
    (i j : Fin n) (value : α) :
    (writeRetainedScalar table permission i value).val.cells[j.val]'(by
      rw [(writeRetainedScalar table permission i value).val.size_eq];exact j.isLt)=
      if i=j then value else table.cells[j.val]'(by rw [table.size_eq];exact j.isLt) :=by
  have h:=congrArg (fun cells : Array α=>cells[j.val]?) (writeRetainedScalar_cells table permission i value)
  rw [Array.getElem?_eq_getElem (by rw [(writeRetainedScalar table permission i value).val.size_eq];exact j.isLt),
    Array.getElem?_eq_getElem (by simp only [Array.size_set,table.size_eq];exact j.isLt)] at h
  simpa only [Array.getElem_set,Fin.ext_iff] using Option.some.inj h

theorem writeRetainedScalar_other {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (permission : ScalarArrayOwnership live table)
    (i j : Fin n) (value : α) (hne : i≠j) :
    (writeRetainedScalar table permission i value).val.cells[j.val]'(by
      rw [(writeRetainedScalar table permission i value).val.size_eq];exact j.isLt)=
      table.cells[j.val]'(by rw [table.size_eq];exact j.isLt) :=by
  rw [writeRetainedScalar_at]
  simp only [hne,↓reduceIte]

end SSSP.Primitives
