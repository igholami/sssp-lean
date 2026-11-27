import SSSP.Primitives.RetainedPrefixCompletion
import SSSP.Primitives.BlockRoutingArithmetic

/-! Three separate scalar columns for block IDs, within-block offsets and
block-start positions. Appending a row writes all three actual cells. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure BlockRoutingColumns (capacity n : ℕ) (live : List (ScalarSpan capacity)) where
  ids : RetainedScalarPrefix capacity ℕ n
  offsets : RetainedScalarPrefix capacity ℕ n
  starts : RetainedScalarPrefix capacity ℕ n
  ids_owned : ScalarPrefixOwnership live ids
  offsets_owned : ScalarPrefixOwnership live offsets
  starts_owned : ScalarPrefixOwnership live starts
  separate : [starts.span,offsets.span,ids.span].Pairwise ScalarSpan.Disjoint
  offsets_written : offsets.written=ids.written
  starts_written : starts.written=ids.written

namespace BlockRoutingColumns
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

abbrev used (columns : BlockRoutingColumns capacity n live) : ℕ:=columns.ids.written

/-- Proof-only row denotation. Runtime clients call `read`. -/
def row (columns : BlockRoutingColumns capacity n live) (i : Fin n) : ℕ×ℕ×ℕ :=
  (columns.ids.cells[i.val]'(by rw [columns.ids.size_eq];exact i.isLt),
   columns.offsets.cells[i.val]'(by rw [columns.offsets.size_eq];exact i.isLt),
   columns.starts.cells[i.val]'(by rw [columns.starts.size_eq];exact i.isLt))

@[inline] def read (columns : BlockRoutingColumns capacity n live) (i : Fin n)
    (written : i.val<columns.used) : Comp (ℕ×ℕ×ℕ) :=
  Comp.bind (readRetainedScalarPrefix columns.ids columns.ids_owned i written) fun id=>
  Comp.bind (readRetainedScalarPrefix columns.offsets columns.offsets_owned i (by rw [columns.offsets_written];exact written)) fun offset=>
  Comp.bind (readRetainedScalarPrefix columns.starts columns.starts_owned i (by rw [columns.starts_written];exact written)) fun start=>
    Comp.pure (id,offset,start)

@[simp] theorem read_val (columns : BlockRoutingColumns capacity n live) (i : Fin n)
    (written : i.val<columns.used) : (read columns i written).val=columns.row i :=by
  simp only [read,Comp.bind_val',readRetainedScalarPrefix_val,Comp.pure_val,row]

@[simp] theorem read_cost (columns : BlockRoutingColumns capacity n live) (i : Fin n)
    (written : i.val<columns.used) : (read columns i written).cost=12 :=by
  simp only [read,Comp.bind_cost',readRetainedScalarPrefix_cost,Comp.pure_cost]

@[inline] def append (columns : BlockRoutingColumns capacity n live) (id offset start : ℕ)
    (room : columns.used<n) : Comp (BlockRoutingColumns capacity n live) :=by
  let ids:=appendRetainedScalarPrefix columns.ids columns.ids_owned id room
  let offsets:=appendRetainedScalarPrefix columns.offsets columns.offsets_owned offset
    (by rw [columns.offsets_written];exact room)
  let starts:=appendRetainedScalarPrefix columns.starts columns.starts_owned start
    (by rw [columns.starts_written];exact room)
  let result : BlockRoutingColumns capacity n live := {
    ids:=ids.val
    offsets:=offsets.val
    starts:=starts.val
    ids_owned:=appendRetainedScalarPrefix_owned _ _ _ _
    offsets_owned:=appendRetainedScalarPrefix_owned _ _ _ _
    starts_owned:=appendRetainedScalarPrefix_owned _ _ _ _
    separate:=by simpa only [ids,offsets,starts,appendRetainedScalarPrefix_span] using columns.separate
    offsets_written:=by simp only [ids,offsets,appendRetainedScalarPrefix_written,columns.offsets_written]
    starts_written:=by simp only [ids,starts,appendRetainedScalarPrefix_written,columns.starts_written] }
  exact ⟨result,ids.trace++offsets.trace++starts.trace⟩

@[simp] theorem append_cost (columns : BlockRoutingColumns capacity n live) (id offset start : ℕ)
    (room : columns.used<n) : (append columns id offset start room).cost=15 :=by
  unfold append
  simp only [Comp.cost,List.length_append]
  change (appendRetainedScalarPrefix columns.ids columns.ids_owned id room).cost+
    (appendRetainedScalarPrefix columns.offsets columns.offsets_owned offset _).cost+
    (appendRetainedScalarPrefix columns.starts columns.starts_owned start _).cost=15
  rw [appendRetainedScalarPrefix_cost,appendRetainedScalarPrefix_cost,appendRetainedScalarPrefix_cost]

@[simp] theorem append_used (columns : BlockRoutingColumns capacity n live) (id offset start : ℕ)
    (room : columns.used<n) : (append columns id offset start room).val.used=columns.used+1 :=rfl

theorem append_spans (columns : BlockRoutingColumns capacity n live) (id offset start : ℕ)
    (room : columns.used<n) :
    (append columns id offset start room).val.ids.span=columns.ids.span ∧
    (append columns id offset start room).val.offsets.span=columns.offsets.span ∧
    (append columns id offset start room).val.starts.span=columns.starts.span :=⟨rfl,rfl,rfl⟩
theorem append_row (columns : BlockRoutingColumns capacity n live) (id offset start : ℕ)
    (room : columns.used<n) :
    (append columns id offset start room).val.row ⟨columns.used,room⟩=(id,offset,start) :=by
  simp only [append,row,appendRetainedScalarPrefix_cells,Array.getElem_set,
    columns.offsets_written,columns.starts_written,Fin.val_mk,↓reduceIte]

theorem append_previous (columns : BlockRoutingColumns capacity n live) (id offset start : ℕ)
    (room : columns.used<n) (i : Fin n) (previous : i.val<columns.used) :
    (append columns id offset start room).val.row i=columns.row i :=by
  change i.val<columns.ids.written at previous
  have different : columns.ids.written≠i.val :=by omega
  simp only [append,row,appendRetainedScalarPrefix_cells,Array.getElem_set,
    columns.offsets_written,columns.starts_written,different,↓reduceIte]

end BlockRoutingColumns
end SSSP.Primitives
