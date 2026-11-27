import SSSP.Primitives.RetainedScalarPrefix

/-! A mutable scalar stack in one owned span. Only the live prefix is readable;
popping retracts that permission and the next append overwrites its old cell.
No recursive continuation stores pending runtime values outside this span. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedScalarPop {capacity reserved : ℕ} {α : Type}
    (before : RetainedScalarPrefix capacity α reserved) where
  value : α
  after : RetainedScalarPrefix capacity α reserved
  span_eq : after.span=before.span
  written_eq : after.written+1=before.written

@[inline] def popRetainedScalarPrefix {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (positive : 0<table.written) :
    Comp (RetainedScalarPop table) :=by
  let position:=Comp.wordSub table.written 1
  have inside : position.val<reserved :=by change table.written-1<reserved;have:=table.written_le;omega
  have readable : position.val<table.written :=by change table.written-1<table.written;omega
  let value:=readRetainedScalarPrefix table owned ⟨position.val,inside⟩ readable
  let after : RetainedScalarPrefix capacity α reserved := {
    span:=table.span
    span_length_eq:=table.span_length_eq
    cells:=table.cells
    size_eq:=table.size_eq
    scalar:=table.scalar
    written:=position.val
    written_le:=by change table.written-1≤reserved;have:=table.written_le;omega
    initialized:={
      size_eq:=table.initialized.size_eq
      cursor_le:=by have:=table.initialized.cursor_le;change table.written-1≤table.cells.toList.length;omega
      agrees:=by
        intro i hi
        exact table.initialized.agrees i (by have h : position.val<table.written :=readable;omega) } }
  exact ⟨⟨value.val,after,rfl,by change table.written-1+1=table.written;omega⟩,
    position.trace++value.trace⟩

@[simp] theorem popRetainedScalarPrefix_cost {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (positive : 0<table.written) :
    (popRetainedScalarPrefix table owned positive).cost=5 :=by
  unfold popRetainedScalarPrefix
  simp only [Comp.cost,List.length_append]
  change (Comp.wordSub table.written 1).cost+
    (readRetainedScalarPrefix table owned _ _).cost=5
  rw [Comp.wordSub_cost,readRetainedScalarPrefix_cost]

theorem popRetainedScalarPrefix_owned {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (positive : 0<table.written)
    (permission : ScalarPrefixOwnership live table) :
    ScalarPrefixOwnership live (popRetainedScalarPrefix table owned positive).val.after :=by
  exact permission
end SSSP.Primitives
