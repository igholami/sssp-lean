import SSSP.Primitives.ScalarArena
import SSSP.Primitives.CountedStorage
import SSSP.Model.ControlPrimitives

/-! Unread reserved scalar capacity with an initialized, append-only table.
Only the table may be read. Reservation does not materialize the fallback
values in the logical Array view. Descriptor counters/pointers are already
loaded word registers; copies use wordAdd(_,0), not fictitious heap accesses.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedScalarPrefix (capacity : ℕ) (α : Type) (reserved : ℕ) where
  span : ScalarSpan capacity
  span_length_eq : span.length = reserved
  cells : Array α
  size_eq : cells.size = reserved
  scalar : Nonempty (ScalarCell α)
  written : ℕ
  written_le : written ≤ reserved
  initialized : InitializedScalarPrefix cells.toList cells written

def ScalarPrefixOwnership {capacity reserved : ℕ} {α : Type}
    (live : List (ScalarSpan capacity)) (table : RetainedScalarPrefix capacity α reserved) : Prop :=
  table.span ∈ live ∧ live.Pairwise ScalarSpan.Disjoint

structure RetainedPrefixAllocation {capacity : ℕ} (α : Type) (reserved : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  table : RetainedScalarPrefix capacity α reserved
  header_eq : table.span.header = before.cursor
  cursor_eq : after.cursor = table.span.limit
  owned : ScalarPrefixOwnership (table.span :: live) table
  old_before : ∀ span ∈ live, span.limit ≤ table.span.header

/-- Reserve without filling. The fallback is an unread semantic placeholder;
no instruction reads it. Only the allocated header and zero cursor are produced. -/
def reserveRetainedScalarPrefix {capacity : ℕ} {α : Type} (kind : ScalarCell α) (fallback : α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (reserved : ℕ)
    (space : before.cursor + 3 + reserved ≤ capacity) :
    Comp (RetainedPrefixAllocation α reserved before live) := by
  let allocated := Comp.invoke fun _ => allocateScalarSpan before reserved space
  let zero := Comp.emit .wordAdd (0 + 0)
  let table : RetainedScalarPrefix capacity α reserved := {
    span := allocated.val.span
    span_length_eq := allocated.val.length_eq
    cells := Array.replicate reserved fallback
    size_eq := Array.size_replicate
    scalar := ⟨kind⟩
    written := zero.val
    written_le := Nat.zero_le _
    initialized := by
      refine ⟨by simp, by simp [zero,Comp.emit_val], ?_⟩
      intro i hi
      exact False.elim (Nat.not_lt_zero i hi) }
  have ho : ∀ span ∈ live, span.limit ≤ table.span.header := by
    intro span hm
    rw [allocated.val.header_eq]
    exact bounded span hm
  have hd : (table.span :: live).Pairwise ScalarSpan.Disjoint := by
    refine List.pairwise_cons.mpr ⟨?_, disjoint⟩
    intro span hm
    exact Or.inr (ho span hm)
  exact {
    val := {
      after := allocated.val.after
      table := table
      header_eq := allocated.val.header_eq
      cursor_eq := allocated.val.cursor_eq
      owned := ⟨List.mem_cons_self,hd⟩
      old_before := ho }
    trace := allocated.trace ++ zero.trace }

theorem reserveRetainedScalarPrefix_cost {capacity : ℕ} {α : Type} (kind : ScalarCell α) (fallback : α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (reserved : ℕ)
    (space : before.cursor + 3 + reserved ≤ capacity) :
    (reserveRetainedScalarPrefix kind fallback before live bounded disjoint reserved space).cost = 11 := by
  simp only [reserveRetainedScalarPrefix, Comp.cost, List.length_append, Comp.invoke_trace,
    List.length_cons, List.length_nil, Comp.emit]
  have h := allocateScalarSpan_cost before reserved space
  simp only [Comp.cost] at h
  omega

@[inline] def readRetainedScalarPrefix {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (_permission : ScalarPrefixOwnership live table) (i : Fin reserved)
    (_readable : i.val < table.written) : Comp α := by
  let base := Comp.emit .wordAdd (table.span.payload + 0)
  let address := Comp.emit .wordAdd (base.val + i.val)
  let offset := Comp.emit .wordSub (address.val - base.val)
  have he : offset.val = i.val := Nat.add_sub_cancel_left _ _
  -- An instruction descriptor: address is an existing register, not another loaded cell.
  let loaded := Comp.emit .arrayRead (address.val, table.cells[offset.val]'(by rw [he,table.size_eq]; exact i.isLt))
  exact { val := loaded.val.2, trace := base.trace ++ address.trace ++ offset.trace ++ loaded.trace }

theorem readRetainedScalarPrefix_val {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (permission : ScalarPrefixOwnership live table) (i : Fin reserved) (readable : i.val < table.written) :
    (readRetainedScalarPrefix table permission i readable).val =
      table.cells[i.val]'(by rw [table.size_eq]; exact i.isLt) := by
  simp only [readRetainedScalarPrefix,Comp.emit_val,Nat.add_sub_cancel_left]

theorem readRetainedScalarPrefix_cost {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (permission : ScalarPrefixOwnership live table) (i : Fin reserved) (readable : i.val < table.written) :
    (readRetainedScalarPrefix table permission i readable).cost = 4 := rfl

/-- Append a supplied scalar register into the next unread cell. Capacity safety
is a structural proof; callers that test it dynamically must count that guard.
The new cursor is the actual returned wordAdd result, not a ghost length. -/
@[inline] def appendRetainedScalarPrefix {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (_permission : ScalarPrefixOwnership live table) (value : α) (room : table.written < reserved) :
    Comp (RetainedScalarPrefix capacity α reserved) := by
  let base := Comp.emit .wordAdd (table.span.payload + 0)
  let address := Comp.emit .wordAdd (base.val + table.written)
  let offset := Comp.emit .wordSub (address.val - base.val)
  have he : offset.val = table.written := Nat.add_sub_cancel_left _ _
  have hi : offset.val < table.cells.size := by rw [he,table.size_eq];exact room
  let stored := Comp.emit .arrayWrite (address.val, table.cells.set offset.val value hi)
  let next := Comp.emit .wordAdd (table.written + 1)
  have hs : stored.val.2.size = reserved := by
    change (table.cells.set offset.val value hi).size = reserved
    simpa only [Array.size_set] using table.size_eq
  have hw : next.val ≤ reserved := by change table.written+1≤reserved;omega
  exact {
    val := {
      span := table.span
      span_length_eq := table.span_length_eq
      cells := stored.val.2
      size_eq := hs
      scalar := table.scalar
      written := next.val
      written_le := hw
      initialized := by
        refine ⟨by simp, by simpa only [Array.length_toList,hs] using hw, ?_⟩
        intro i readable
        simp only [Array.getElem_toList] }
    trace := base.trace ++ address.trace ++ offset.trace ++ stored.trace ++ next.trace }

@[simp] theorem appendRetainedScalarPrefix_span {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (permission : ScalarPrefixOwnership live table) (value : α) (room : table.written < reserved) :
    (appendRetainedScalarPrefix table permission value room).val.span = table.span := rfl

@[simp] theorem appendRetainedScalarPrefix_written {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (permission : ScalarPrefixOwnership live table) (value : α) (room : table.written < reserved) :
    (appendRetainedScalarPrefix table permission value room).val.written = table.written + 1 := rfl

theorem appendRetainedScalarPrefix_cells {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (permission : ScalarPrefixOwnership live table) (value : α) (room : table.written < reserved) :
    (appendRetainedScalarPrefix table permission value room).val.cells =
      table.cells.set table.written value (by rw [table.size_eq]; exact room) := by
  simp only [appendRetainedScalarPrefix,Comp.emit_val,Nat.add_sub_cancel_left]

theorem appendRetainedScalarPrefix_owned {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (permission : ScalarPrefixOwnership live table) (value : α) (room : table.written < reserved) :
    ScalarPrefixOwnership live (appendRetainedScalarPrefix table permission value room).val := permission

theorem appendRetainedScalarPrefix_cost {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (permission : ScalarPrefixOwnership live table) (value : α) (room : table.written < reserved) :
    (appendRetainedScalarPrefix table permission value room).cost = 5 := rfl

theorem appendRetainedScalarPrefix_at {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (permission : ScalarPrefixOwnership live table) (value : α) (room : table.written < reserved) :
    (appendRetainedScalarPrefix table permission value room).val.cells[table.written]'
      (by rw [(appendRetainedScalarPrefix table permission value room).val.size_eq];exact room) = value := by
  simp only [appendRetainedScalarPrefix_cells,Array.getElem_set_self]

theorem appendRetainedScalarPrefix_previous {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (permission : ScalarPrefixOwnership live table) (value : α) (room : table.written < reserved)
    (i : Fin reserved) (readable : i.val < table.written) :
    (appendRetainedScalarPrefix table permission value room).val.cells[i.val]'
      (by rw [(appendRetainedScalarPrefix table permission value room).val.size_eq];exact i.isLt) =
      table.cells[i.val]'(by rw [table.size_eq];exact i.isLt) := by
  have he : table.written ≠ i.val := by omega
  simp only [appendRetainedScalarPrefix_cells,Array.getElem_set,he,ite_false]

end SSSP.Primitives
