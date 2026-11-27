import SSSP.Local.RetainedOwnerSteinerDegrees
import SSSP.Local.RetainedOwnerSteinerDegreeRunSemantics

/-! Exact effects of the complete allocated degree stage. The initial array
zeros, source-column preservation, and full scan coverage are all derived. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem degreeContribution_extend {α : Type} {length : ℕ}
    (input : RetainedMSTSelectionInput G T root capacity live) (state : State input)
    (allocation : RetainedScalarAllocation α length input.graph.arena live) (totalMarks : ℕ) (v u : Fin G.n) :
    degreeContribution (input.extend allocation) (state.extend allocation) totalMarks v u=
      degreeContribution input state totalMarks v u :=rfl

 theorem buildSteinerDegrees_spec (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildSteinerDegrees input initial space).val.state.values.pending=initial.pending ∧
    (buildSteinerDegrees input initial space).val.state.values.marked=initial.marked ∧
      ∀u,(buildSteinerDegrees input initial space).val.state.degreeValue u=
        ((List.finRange G.n).map fun v=>degreeContribution input initial
          (buildSteinerDegrees input initial space).val.totalMarks v u).sum :=by
  let column:=(buildDegreeColumn input space).val
  let frame:=input.extend column.allocation
  let start:=DegreeState.fromAllocation initial column.allocation column.nodeWord_eq
  let total:=(readRetainedScalar start.values.pending start.values.pending_owned input.rootWord).val
  have totalEq : total=(readRetainedScalar initial.pending initial.pending_owned input.rootWord).val :=by
    have tableEq : start.values.pending=initial.pending:=rfl
    have h:=congrArg (fun table : RetainedScalarArray capacity ℕ G.n=>
      table.cells[input.rootWord.val]'(by rw [table.size_eq];exact input.rootWord.isLt)) tableEq
    simpa only [total,readRetainedScalar_val] using h
  have bound : column.nodeWord ≤ frame.graph.nWord :=by
    change column.nodeWord ≤ input.graph.nWord
    rw [column.nodeWord_eq,input.graph.nWord_eq]
  have scanned:=runSteinerDegrees_spec frame total column.nodeWord bound start
  have pendingSame:=congrArg (fun values : State frame=>values.pending) scanned.1
  have markedSame:=congrArg (fun values : State frame=>values.marked) scanned.1
  constructor
  · exact pendingSame
  constructor
  · exact markedSame
  intro u
  rw [buildSteinerDegrees_total]
  change (runSteinerDegrees frame total column.nodeWord bound start).val.degreeValue u=_
  have cells:=scanned.2 u
  have zero : start.degreeValue u=0 :=by
    change (column.allocation.table.castLength column.nodeWord_eq).cells[u.val]'_=0
    simpa only [RetainedScalarArray.castLength_cells] using
      column.initial ⟨u.val,by rw [column.nodeWord_eq];exact u.isLt⟩
  rw [zero] at cells
  have full : (List.finRange G.n).take column.nodeWord=List.finRange G.n:=List.take_of_length_le (by
    rw [List.length_finRange,column.nodeWord_eq])
  simp only [Nat.zero_add,full] at cells
  change (runSteinerDegrees frame total column.nodeWord bound start).val.degreeValue u=
    ((List.finRange G.n).map fun v=>degreeContribution (input.extend column.allocation)
      (initial.extend column.allocation) total v u).sum at cells
  simpa only [degreeContribution_extend,totalEq] using cells

end SSSP.Local.RetainedOwnerResidual
