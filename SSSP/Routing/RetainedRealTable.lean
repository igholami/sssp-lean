import SSSP.Routing.RetainedRealConcatenation

/-! A retained row-offset column and one flat real payload. Both are computed
in the caller's live arena. Flattened lists occur only in erased equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedRealTable {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (before : ScalarArena capacity) where
  prefixes : RetainedRealRowPrefixData rows before
  output : RetainedScalarAllocation ℝ prefixes.total prefixes.allocation.after
    (prefixes.allocation.table.span::live)
  output_exact : ∀i : Fin prefixes.total,output.table.cells[i.val]'
    (by rw [output.table.size_eq];exact i.isLt)=(rows.flattened[i.val]?).getD 0

noncomputable def buildRetainedRealTable {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (before : ScalarArena capacity)
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+B+rows.flattened.length≤capacity) : Comp (RetainedRealTable rows before) :=by
  let prefixes:=Comp.invoke fun _=>buildRetainedRealRowPrefixes rows before bounded disjoint (by omega)
  let extended:=rows.extend prefixes.val.allocation
  have totalEq : prefixes.val.total=extended.flattened.length :=by
    rw [RetainedRealRows.flattened_length]
    exact prefixes.val.total_eq
  let payload:=Comp.invoke fun _=>buildRetainedRealConcatenation prefixes.val.allocation.after
    (prefixes.val.allocation.table.span::live) prefixes.val.allocation.live_bounded prefixes.val.allocation.owned.2
    extended prefixes.val.total totalEq (by
      have cursor:=prefixes.val.allocation.after_cursor
      have total:=prefixes.val.total_eq
      have length:=rows.flattened_length
      omega)
  exact ⟨{
    prefixes:=prefixes.val
    output:=payload.val
    output_exact:=fun i=>by
      exact buildRetainedRealConcatenation_at prefixes.val.allocation.after
        (prefixes.val.allocation.table.span::live) prefixes.val.allocation.live_bounded prefixes.val.allocation.owned.2
        extended prefixes.val.total totalEq _ i },prefixes.trace++payload.trace⟩


theorem buildRetainedRealTable_cost {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (before : ScalarArena capacity)
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+B+rows.flattened.length≤capacity) :
    (buildRetainedRealTable rows before bounded disjoint space).cost≤30*B+17*rows.flattened.length+35 :=by
  let prefixes:=buildRetainedRealRowPrefixes rows before bounded disjoint (by omega)
  let extended:=rows.extend prefixes.val.allocation
  have totalEq : prefixes.val.total=extended.flattened.length :=by
    rw [RetainedRealRows.flattened_length]
    exact prefixes.val.total_eq
  have room : prefixes.val.allocation.after.cursor+3+prefixes.val.total≤capacity :=by
    have cursor:=prefixes.val.allocation.after_cursor
    have total:=prefixes.val.total_eq
    have length:=rows.flattened_length
    omega
  have prefixCost:=buildRetainedRealRowPrefixes_cost rows before bounded disjoint (by omega)
  have payloadCost:=buildRetainedRealConcatenation_cost prefixes.val.allocation.after
    (prefixes.val.allocation.table.span::live) prefixes.val.allocation.live_bounded prefixes.val.allocation.owned.2
    extended prefixes.val.total totalEq room
  have total:=prefixes.val.total_eq
  have length:=rows.flattened_length
  unfold buildRetainedRealTable
  simp only [Comp.invoke_val,Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  dsimp only [prefixes,extended] at payloadCost total
  simp only [Comp.cost] at prefixCost payloadCost
  omega


namespace RetainedRealTable
variable {capacity B : ℕ} {live : List (ScalarSpan capacity)}
    {rows : RetainedRealRows capacity B live} {before : ScalarArena capacity}

/-- The offset and payload accesses use the returned current owned columns. -/
def readCell (table : RetainedRealTable rows before) (row : Fin B) (cell : Fin (rows.length row)) : Comp ℝ :=by
  let offset:=readRetainedScalar table.prefixes.allocation.table
    (table.output.preserveOwnership _ table.prefixes.allocation.owned) row
  have offsetEq : offset.val=realRowPrefix rows row.val :=
    (readRetainedScalar_val _ _ _).trans (table.prefixes.offsets_eq row)
  let index:=Comp.emit .wordAdd (offset.val+cell.val)
  have bound : index.val<table.prefixes.total :=by
    have rowBound:=rows.prefix_row_le_total row
    have total:=table.prefixes.total_eq
    have length:=rows.flattened_length
    change offset.val+cell.val<table.prefixes.total
    have inside:=cell.isLt
    omega
  let value:=readRetainedScalar table.output.table table.output.owned ⟨index.val,bound⟩
  exact ⟨value.val,offset.trace++index.trace++value.trace⟩

theorem readCell_cost (table : RetainedRealTable rows before) (row : Fin B) (cell : Fin (rows.length row)) :
    (table.readCell row cell).cost=9 :=by
  simp only [readCell,Comp.cost,List.length_append,readRetainedScalar,Comp.emit,
    List.length_cons,List.length_nil]

theorem readCell_val (table : RetainedRealTable rows before) (row : Fin B) (cell : Fin (rows.length row)) :
    (table.readCell row cell).val=(rows.row row).cells[cell.val]'(by rw [(rows.row row).size_eq];exact cell.isLt) :=by
  unfold readCell
  simp only [Comp.emit_val]
  rw [readRetainedScalar_val]
  rw [table.output_exact]
  simp only [Fin.val_mk]
  simp only [readRetainedScalar_val,table.prefixes.offsets_eq]
  exact rows.flattened_cell row cell

end RetainedRealTable

end SSSP.Routing
