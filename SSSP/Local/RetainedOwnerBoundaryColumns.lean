import SSSP.Local.RetainedOwnerBoundaryStep
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Primitives.RetainedScalarGeneration

/-! Four actual initialized word columns for the two boundary-pivot slots.
All allocations advance the same ambient arena and preserve old live spans. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure BoundaryColumns (input : RetainedMSTSelectionInput G T root capacity live) where
  nodeWord : ℕ
  nodeWord_eq : nodeWord=G.n
  zeroWord : ℕ
  zeroWord_eq : zeroWord=0
  first : RetainedScalarAllocation ℕ nodeWord input.graph.arena live
  second : RetainedScalarAllocation ℕ nodeWord first.after (first.table.span::live)
  third : RetainedScalarAllocation ℕ nodeWord second.after (second.table.span::first.table.span::live)
  fourth : RetainedScalarAllocation ℕ nodeWord third.after (third.table.span::second.table.span::first.table.span::live)
  first_zero : ∀i : Fin nodeWord,first.table.cells[i.val]'(by rw [first.table.size_eq];exact i.isLt)=zeroWord
  second_zero : ∀i : Fin nodeWord,second.table.cells[i.val]'(by rw [second.table.size_eq];exact i.isLt)=zeroWord
  third_zero : ∀i : Fin nodeWord,third.table.cells[i.val]'(by rw [third.table.size_eq];exact i.isLt)=zeroWord
  fourth_zero : ∀i : Fin nodeWord,fourth.table.cells[i.val]'(by rw [fourth.table.size_eq];exact i.isLt)=zeroWord

noncomputable def reserveBoundaryColumns (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+12+4*input.graph.nWord≤capacity) : Comp (BoundaryColumns input) :=
  input.graph.readNodeCount.bindCertified fun count count_eq=>
  (Comp.emit .wordAdd (0+0)).bindCertified fun zero zero_eq=>
    have same : count=G.n:=count_eq.trans (ReadonlyGraphInput.readNodeCount_val input.graph)
    have room : input.graph.arena.cursor+12+4*count≤capacity :=by rw [same,←input.graph.nWord_eq];exact space
    (Comp.invoke fun _=>initializeRetainedScalarArray .word zero input.graph.arena live
      input.graph.bounded input.graph.disjoint count (by omega)).bindCertified fun first first_eq=>
    have room2 : first.after.cursor+3+count≤capacity :=by rw [first.after_cursor];omega
    (Comp.invoke fun _=>initializeRetainedScalarArray .word zero first.after (first.table.span::live)
      first.live_bounded first.owned.2 count room2).bindCertified fun second second_eq=>
    have room3 : second.after.cursor+3+count≤capacity :=by rw [second.after_cursor,first.after_cursor];omega
    (Comp.invoke fun _=>initializeRetainedScalarArray .word zero second.after (second.table.span::first.table.span::live)
      second.live_bounded second.owned.2 count room3).bindCertified fun third third_eq=>
    have room4 : third.after.cursor+3+count≤capacity :=by rw [third.after_cursor,second.after_cursor,first.after_cursor];omega
    (Comp.invoke fun _=>initializeRetainedScalarArray .word zero third.after
      (third.table.span::second.table.span::first.table.span::live)
      third.live_bounded third.owned.2 count room4).bindCertified fun fourth fourth_eq=>
    Comp.pure {
      nodeWord:=count
      nodeWord_eq:=same
      zeroWord:=zero
      zeroWord_eq:=by simpa only [Comp.emit_val] using zero_eq
      first:=first
      second:=second
      third:=third
      fourth:=fourth
      first_zero:=by intro i;rw [first_eq,Comp.invoke_val,initializeRetainedScalarArray_at]
      second_zero:=by intro i;rw [second_eq,Comp.invoke_val,initializeRetainedScalarArray_at]
      third_zero:=by intro i;rw [third_eq,Comp.invoke_val,initializeRetainedScalarArray_at]
      fourth_zero:=by intro i;rw [fourth_eq,Comp.invoke_val,initializeRetainedScalarArray_at] }

 theorem reserveBoundaryColumns_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+12+4*input.graph.nWord≤capacity) :
    (reserveBoundaryColumns input space).cost=32*input.graph.nWord+66 :=by
  unfold reserveBoundaryColumns
  simp only [Comp.bindCertified_cost,ReadonlyGraphInput.readNodeCount_cost,Comp.emit_cost,
    Comp.invoke_cost,initializeRetainedScalarArray_cost,Comp.pure_cost,ReadonlyGraphInput.readNodeCount_val]
  rw [input.graph.nWord_eq]
  omega

end SSSP.Local.RetainedOwnerResidual
