import SSSP.Primitives.RetainedMSTPrefixExtension
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Primitives.RetainedScalarGeneration

/-! Actual per-pass MST storage: a selected-ID prefix and fully initialized
owner/selection-flag columns. Constructor allocation records are consumed by
the pass; its final return must expose only the current mutated columns. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedMSTPassStorage {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live) where
  selected : RetainedPrefixAllocation ℕ input.graph.mWord input.graph.arena live
  visited : RetainedScalarAllocation ℕ input.graph.nWord selected.after (selected.table.span::live)
  flags : RetainedScalarAllocation Bool input.graph.mWord visited.after
    (visited.table.span::selected.table.span::live)

namespace RetainedMSTPassStorage
variable {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} {input : RetainedMSTQuotient Q live}

@[simp] theorem cursor (storage : RetainedMSTPassStorage input) :
    storage.flags.after.cursor=input.graph.arena.cursor+9+input.graph.nWord+2*input.graph.mWord :=by
  rw [storage.flags.after_cursor,storage.visited.after_cursor,storage.selected.after_cursor]
  ring

@[inline] def borrow (storage : RetainedMSTPassStorage input) :
    RetainedMSTQuotient Q (storage.flags.table.span::storage.visited.table.span::storage.selected.table.span::live) :=
  ((input.extendPrefix storage.selected).extend storage.visited).extend storage.flags
end RetainedMSTPassStorage

noncomputable def allocateRetainedMSTPassStorage {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live)
    (space : input.graph.arena.cursor+9+input.graph.nWord+2*input.graph.mWord≤capacity) :
    Comp (RetainedMSTPassStorage input) :=by
  let selected:=Comp.invoke fun _=>reserveRetainedScalarPrefix .word 0 input.graph.arena live
    input.graph.bounded input.graph.disjoint input.graph.mWord (by omega)
  let visited:=Comp.invoke fun _=>initializeRetainedScalarArray .word 0 selected.val.after
    (selected.val.table.span::live) selected.val.live_bounded selected.val.owned.2 input.graph.nWord
    (by have cursor:=selected.val.after_cursor;omega)
  let flags:=Comp.invoke fun _=>initializeRetainedScalarArray .bit false visited.val.after
    (visited.val.table.span::selected.val.table.span::live) visited.val.live_bounded visited.val.owned.2
    input.graph.mWord
    (by have cursorSelected:=selected.val.after_cursor;have cursorVisited:=visited.val.after_cursor;omega)
  exact ⟨⟨selected.val,visited.val,flags.val⟩,selected.trace++visited.trace++flags.trace⟩

 theorem allocateRetainedMSTPassStorage_cost {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live)
    (space : input.graph.arena.cursor+9+input.graph.nWord+2*input.graph.mWord≤capacity) :
    (allocateRetainedMSTPassStorage input space).cost≤8*input.graph.nWord+8*input.graph.mWord+44 :=by
  unfold allocateRetainedMSTPassStorage
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.invoke_cost,reserveRetainedScalarPrefix_cost,initializeRetainedScalarArray_cost]
  omega

 theorem allocateRetainedMSTPassStorage_visited {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live)
    (space : input.graph.arena.cursor+9+input.graph.nWord+2*input.graph.mWord≤capacity)
    (vertex : Fin input.graph.nWord) :
    (allocateRetainedMSTPassStorage input space).val.visited.table.cells[vertex.val]'
      (by rw [(allocateRetainedMSTPassStorage input space).val.visited.table.size_eq];exact vertex.isLt)=0 :=by
  let output:=(allocateRetainedMSTPassStorage input space).val
  have room : output.selected.after.cursor+3+input.graph.nWord≤capacity :=by
    rw [output.selected.after_cursor]
    omega
  exact initializeRetainedScalarArray_at .word 0 output.selected.after
    (output.selected.table.span::live) output.selected.live_bounded output.selected.owned.2
    input.graph.nWord room vertex

 theorem allocateRetainedMSTPassStorage_flags {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live)
    (space : input.graph.arena.cursor+9+input.graph.nWord+2*input.graph.mWord≤capacity)
    (edge : Fin input.graph.mWord) :
    (allocateRetainedMSTPassStorage input space).val.flags.table.cells[edge.val]'
      (by rw [(allocateRetainedMSTPassStorage input space).val.flags.table.size_eq];exact edge.isLt)=false :=by
  let output:=(allocateRetainedMSTPassStorage input space).val
  have room : output.visited.after.cursor+3+input.graph.mWord≤capacity :=by
    rw [output.visited.after_cursor,output.selected.after_cursor]
    omega
  exact initializeRetainedScalarArray_at .bit false output.visited.after
    (output.visited.table.span::output.selected.table.span::live) output.visited.live_bounded output.visited.owned.2
    input.graph.mWord room edge

@[simp] theorem allocateRetainedMSTPassStorage_selected {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTQuotient Q live)
    (space : input.graph.arena.cursor+9+input.graph.nWord+2*input.graph.mWord≤capacity) :
    (allocateRetainedMSTPassStorage input space).val.selected.table.written=0 :=rfl
end SSSP.Primitives
