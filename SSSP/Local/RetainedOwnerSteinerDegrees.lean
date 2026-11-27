import SSSP.Local.RetainedOwnerSteinerDegreeRun
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Primitives.RetainedScalarGeneration

/-! Allocate one actual scalar degree column after the live owner frame, then
scan parent edges using the retained subtree counts. Old count/mark arrays are
preserved; only the current degree cells and extended frame are returned. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure DegreeColumn (input : RetainedMSTSelectionInput G T root capacity live) where
  nodeWord : ℕ
  nodeWord_eq : nodeWord=G.n
  allocation : RetainedScalarAllocation ℕ nodeWord input.graph.arena live
  initial : ∀i : Fin nodeWord,allocation.table.cells[i.val]'(by rw [allocation.table.size_eq];exact i.isLt)=0

noncomputable def buildDegreeColumn (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) : Comp (DegreeColumn input) :=
  input.graph.readNodeCount.bindCertified fun count count_eq =>
  (Comp.emit .wordAdd (0+0)).bindCertified fun zero zero_eq =>
    have same : count=G.n :=count_eq.trans (ReadonlyGraphInput.readNodeCount_val input.graph)
    have enough : input.graph.arena.cursor+3+count ≤ capacity :=by
      rw [same,←input.graph.nWord_eq]
      exact space
    (Comp.invoke fun _=>initializeRetainedScalarArray .word zero input.graph.arena live
      input.graph.bounded input.graph.disjoint count enough).bindCertified fun allocation allocation_eq =>
      Comp.pure {
        nodeWord:=count
        nodeWord_eq:=same
        allocation:=allocation
        initial:=by
          intro i
          rw [allocation_eq,Comp.invoke_val,initializeRetainedScalarArray_at]
          exact zero_eq }

 theorem buildDegreeColumn_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildDegreeColumn input space).cost=8*input.graph.nWord+18 :=by
  unfold buildDegreeColumn
  simp only [Comp.bindCertified_cost,ReadonlyGraphInput.readNodeCount_cost,ReadonlyGraphInput.readNodeCount_val,
    Comp.emit_cost,Comp.emit_val,Comp.invoke_cost,Comp.invoke_val,initializeRetainedScalarArray_cost,Comp.pure_cost]
  rw [input.graph.nWord_eq]
  omega

structure DegreeOutput (input : RetainedMSTSelectionInput G T root capacity live) (column : DegreeColumn input) where
  frame : RetainedMSTSelectionInput G T root capacity (column.allocation.table.span::live)
  state : DegreeState frame
  totalMarks : ℕ
  frame_eq : frame=input.extend column.allocation

noncomputable def buildSteinerDegrees (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    Comp (DegreeOutput input (buildDegreeColumn input space).val) :=by
  let column:=Comp.invoke fun _=>buildDegreeColumn input space
  let frame:=input.extend column.val.allocation
  let state:=DegreeState.fromAllocation initial column.val.allocation column.val.nodeWord_eq
  let rootRead:=Comp.emit .wordAdd frame.rootWord
  let totalRead:=readRetainedScalar state.values.pending state.values.pending_owned rootRead.val
  have bound : column.val.nodeWord ≤ frame.graph.nWord :=by
    change column.val.nodeWord ≤ input.graph.nWord
    rw [column.val.nodeWord_eq,input.graph.nWord_eq]
  let scanned:=Comp.invoke fun _=>runSteinerDegrees frame totalRead.val column.val.nodeWord bound state
  exact {
    val:={frame:=frame,state:=scanned.val,totalMarks:=totalRead.val,frame_eq:=rfl}
    trace:=column.trace++rootRead.trace++totalRead.trace++scanned.trace }

 theorem buildSteinerDegrees_total (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildSteinerDegrees input initial space).val.totalMarks=
      (readRetainedScalar initial.pending initial.pending_owned input.rootWord).val :=by
  rfl

 theorem buildSteinerDegrees_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildSteinerDegrees input initial space).cost ≤ 46*input.graph.nWord+27 :=by
  unfold buildSteinerDegrees
  simp only [Comp.cost,List.length_append]
  change (Comp.invoke fun _=>buildDegreeColumn input space).cost+1+
    (readRetainedScalar _ _ _).cost+(Comp.invoke _).cost ≤ _
  rw [Comp.invoke_cost,buildDegreeColumn_cost,readRetainedScalar_cost,Comp.invoke_cost]
  simp only [Comp.invoke_val,Comp.emit_val]
  have rootEq : (input.extend (buildDegreeColumn input space).val.allocation).rootWord=input.rootWord:=rfl
  simp only [rootEq]
  have scanned:=runSteinerDegrees_cost (input.extend (buildDegreeColumn input space).val.allocation)
    (readRetainedScalar (DegreeState.fromAllocation initial (buildDegreeColumn input space).val.allocation
      (buildDegreeColumn input space).val.nodeWord_eq).values.pending
      (DegreeState.fromAllocation initial (buildDegreeColumn input space).val.allocation
        (buildDegreeColumn input space).val.nodeWord_eq).values.pending_owned input.rootWord).val
    (buildDegreeColumn input space).val.nodeWord (by
      change (buildDegreeColumn input space).val.nodeWord ≤ input.graph.nWord
      rw [(buildDegreeColumn input space).val.nodeWord_eq,input.graph.nWord_eq])
    (DegreeState.fromAllocation initial (buildDegreeColumn input space).val.allocation
      (buildDegreeColumn input space).val.nodeWord_eq)
  conv at scanned =>rhs;rw [(buildDegreeColumn input space).val.nodeWord_eq,←input.graph.nWord_eq]
  omega

end SSSP.Local.RetainedOwnerResidual
