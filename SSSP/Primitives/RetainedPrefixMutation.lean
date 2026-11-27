import SSSP.Primitives.RetainedScalarPrefix

/-! Addressed replacement of an already initialized prefix cell. The live
prefix length and the underlying span remain unchanged. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

@[inline] def writeRetainedScalarPrefix {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (_owned : ScalarPrefixOwnership live table) (i : Fin reserved)
    (_readable : i.val<table.written) (value : α) : Comp (RetainedScalarPrefix capacity α reserved) :=by
  let base:=Comp.wordAdd table.span.payload 0
  let address:=Comp.wordAdd base.val i.val
  let offset:=Comp.wordSub address.val base.val
  have same : offset.val=i.val :=Nat.add_sub_cancel_left _ _
  have inside : offset.val<table.cells.size :=by rw [same,table.size_eq];exact i.isLt
  let store:=Comp.emit .arrayWrite (address.val,table.cells.set offset.val value inside)
  have sizeEq : store.val.2.size=reserved :=by
    change (table.cells.set offset.val value inside).size=reserved
    simpa only [Array.size_set] using table.size_eq
  let result : RetainedScalarPrefix capacity α reserved := {
    span:=table.span
    span_length_eq:=table.span_length_eq
    cells:=store.val.2
    size_eq:=sizeEq
    scalar:=table.scalar
    written:=table.written
    written_le:=table.written_le
    initialized:={
      size_eq:=by simp only [Array.length_toList]
      cursor_le:=by simp only [Array.length_toList,sizeEq];exact table.written_le
      agrees:=by intro j hj;simp only [Array.getElem_toList] } }
  exact ⟨result,base.trace++address.trace++offset.trace++store.trace⟩

@[simp] theorem writeRetainedScalarPrefix_cost {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (i : Fin reserved)
    (readable : i.val<table.written) (value : α) :
    (writeRetainedScalarPrefix table owned i readable value).cost=4 :=rfl

@[simp] theorem writeRetainedScalarPrefix_span {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (i : Fin reserved)
    (readable : i.val<table.written) (value : α) :
    (writeRetainedScalarPrefix table owned i readable value).val.span=table.span :=rfl

@[simp] theorem writeRetainedScalarPrefix_written {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (i : Fin reserved)
    (readable : i.val<table.written) (value : α) :
    (writeRetainedScalarPrefix table owned i readable value).val.written=table.written :=rfl

theorem writeRetainedScalarPrefix_cells {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (i : Fin reserved)
    (readable : i.val<table.written) (value : α) :
    (writeRetainedScalarPrefix table owned i readable value).val.cells=
      table.cells.set i.val value (by rw [table.size_eq];exact i.isLt) :=by
  simp only [writeRetainedScalarPrefix,Comp.wordAdd_val,Comp.wordSub_val,Comp.emit_val,
    Nat.add_sub_cancel_left]

theorem writeRetainedScalarPrefix_owned {capacity reserved : ℕ} {α : Type}
    {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α reserved)
    (owned : ScalarPrefixOwnership live table) (i : Fin reserved)
    (readable : i.val<table.written) (value : α) :
    ScalarPrefixOwnership live (writeRetainedScalarPrefix table owned i readable value).val :=owned
end SSSP.Primitives
