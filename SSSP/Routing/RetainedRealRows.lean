import SSSP.Primitives.RetainedScalarGeneration

/-! Variable-length real rows are stored through a scalar column of physical
header pointers. The row function is an erased logical heap view. Executed
readers first load the actual pointer, then address that row's stored header
and payload. They do not execute the row function as a lookup closure. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedRealRows (capacity B : ℕ) (live : List (ScalarSpan capacity)) where
  headers : RetainedScalarArray capacity ℕ B
  headersOwned : ScalarArrayOwnership live headers
  length : Fin B→ℕ
  row : (i : Fin B)→RetainedScalarArray capacity ℝ (length i)
  rowOwned : ∀i,ScalarArrayOwnership live (row i)
  header_eq : ∀i,headers.cells[i.val]'(by rw [headers.size_eq];exact i.isLt)=(row i).span.header

namespace RetainedRealRows
variable {capacity B : ℕ} {live : List (ScalarSpan capacity)}

/-- Adding a disjoint allocation preserves the existing pointer table and
all rows in the complete ambient inventory. -/
def extend (rows : RetainedRealRows capacity B live) {α : Type} {n : ℕ}
    {before : ScalarArena capacity} (allocation : RetainedScalarAllocation α n before live) :
    RetainedRealRows capacity B (allocation.table.span::live) where
  headers:=rows.headers
  headersOwned:=allocation.preserveOwnership rows.headers rows.headersOwned
  length:=rows.length
  row:=rows.row
  rowOwned:=fun i=>allocation.preserveOwnership (rows.row i) (rows.rowOwned i)
  header_eq:=rows.header_eq

/-- Load the stored length header at pointer+1. Descriptor/header fields of
row are ghost contents of that physical cell, justified by header_eq and the
retained allocation invariant. -/
def readSize (rows : RetainedRealRows capacity B live) (i : Fin B) : Comp ℕ :=
  let pointer:=readRetainedScalar rows.headers rows.headersOwned i
  let address:=Comp.emit .wordAdd (pointer.val+1)
  let size:=Comp.emit .arrayRead (address.val,(rows.row i).span.length)
  ⟨size.val.2,pointer.trace++address.trace++size.trace⟩

@[simp] theorem readSize_val (rows : RetainedRealRows capacity B live) (i : Fin B) :
    (rows.readSize i).val=rows.length i :=(rows.row i).span_length_eq

@[simp] theorem readSize_cost (rows : RetainedRealRows capacity B live) (i : Fin B) :
    (rows.readSize i).cost=6 :=by
  unfold readSize
  change (readRetainedScalar rows.headers rows.headersOwned i).cost+1+1=6
  rw [readRetainedScalar_cost]

/-- Load pointer, payload header, destination-relative offset and the real
cell. The actual address is retained in the read instruction descriptor. -/
def readCell (rows : RetainedRealRows capacity B live) (i : Fin B) (j : Fin (rows.length i)) : Comp ℝ :=by
  let pointer:=readRetainedScalar rows.headers rows.headersOwned i
  let payload:=Comp.emit .arrayRead (pointer.val,(rows.row i).span.payload)
  let address:=Comp.emit .wordAdd (payload.val.2+j.val)
  let offset:=Comp.emit .wordSub (address.val-payload.val.2)
  have position : offset.val=j.val :=Nat.add_sub_cancel_left _ _
  let value:=Comp.emit .arrayRead (address.val,(rows.row i).cells[offset.val]'
    (by rw [position,(rows.row i).size_eq];exact j.isLt))
  exact ⟨value.val.2,pointer.trace++payload.trace++address.trace++offset.trace++value.trace⟩

@[simp] theorem readCell_val (rows : RetainedRealRows capacity B live) (i : Fin B) (j : Fin (rows.length i)) :
    (rows.readCell i j).val=(rows.row i).cells[j.val]'(by rw [(rows.row i).size_eq];exact j.isLt) :=by
  unfold readCell
  simp only [Comp.emit_val,Nat.add_sub_cancel_left]

@[simp] theorem readCell_cost (rows : RetainedRealRows capacity B live) (i : Fin B) (j : Fin (rows.length i)) :
    (rows.readCell i j).cost=8 :=by
  unfold readCell
  change (readRetainedScalar rows.headers rows.headersOwned i).cost+1+1+1+1=8
  rw [readRetainedScalar_cost]

/-- All addressed header and payload cells exist in the same bounded arena. -/
theorem readSize_address_bound (rows : RetainedRealRows capacity B live) (i : Fin B) :
    (readRetainedScalar rows.headers rows.headersOwned i).val+1<capacity :=by
  rw [readRetainedScalar_val,rows.header_eq]
  have payload:=(rows.row i).span.payload_eq
  have limit:=(rows.row i).span.limit_eq
  have bounded:=(rows.row i).span.limit_le
  omega

theorem readCell_address_bound (rows : RetainedRealRows capacity B live) (i : Fin B) (j : Fin (rows.length i)) :
    (rows.row i).span.payload+j.val<capacity :=by
  have length:=(rows.row i).span_length_eq
  have limit:=(rows.row i).span.limit_eq
  have bounded:=(rows.row i).span.limit_le
  omega

end RetainedRealRows
end SSSP.Routing
