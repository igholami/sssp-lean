import SSSP.Local.RetainedOwnerResidualStep
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Primitives.RetainedScalarGeneration
import SSSP.Primitives.RetainedScalarTransport

/-! Two actual owner-sweep columns, allocated after the live input. The loaded
node count drives both fills; mathematical graph cardinalities occur only in
length-transport proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure InitialColumns (input : RetainedMSTSelectionInput G T root capacity live) where
  nodeWord : ℕ
  nodeWord_eq : nodeWord=G.n
  pending : RetainedScalarAllocation ℕ nodeWord input.graph.arena live
  marked : RetainedScalarAllocation Bool nodeWord pending.after (pending.table.span::live)
  pending_initial : ∀i : Fin nodeWord,pending.table.cells[i.val]'(by rw [pending.table.size_eq];exact i.isLt)=1
  marked_initial : ∀i : Fin nodeWord,marked.table.cells[i.val]'(by rw [marked.table.size_eq];exact i.isLt)=false

noncomputable def buildInitialColumns (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+6+2*input.graph.nWord ≤ capacity) :
    Comp (InitialColumns input) :=
  input.graph.readNodeCount.bindCertified fun count count_eq =>
  (Comp.emit .wordAdd (0+1)).bindCertified fun one one_eq =>
  (Comp.emit .wordCmp (decide ((0:ℕ)=1))).bindCertified fun zero zero_eq =>
    have same : count=input.graph.nWord :=(count_eq.trans (ReadonlyGraphInput.readNodeCount_val input.graph)).trans input.graph.nWord_eq.symm
    have firstSpace : input.graph.arena.cursor+3+count ≤ capacity :=by omega
    (Comp.invoke fun _=>initializeRetainedScalarArray .word one input.graph.arena live
      input.graph.bounded input.graph.disjoint count firstSpace).bindCertified fun pending pending_eq =>
      have secondSpace : pending.after.cursor+3+count ≤ capacity :=by
        have h:=pending.after_cursor
        omega
      (Comp.invoke fun _=>initializeRetainedScalarArray .bit zero pending.after
        (pending.table.span::live) pending.live_bounded pending.owned.2 count secondSpace).bindCertified fun marked marked_eq =>
        Comp.pure {
          nodeWord:=count
          nodeWord_eq:=same.trans input.graph.nWord_eq
          pending:=pending
          marked:=marked
          pending_initial:=by
            intro i
            rw [pending_eq,Comp.invoke_val]
            rw [initializeRetainedScalarArray_at]
            simpa only [Comp.emit_val] using one_eq
          marked_initial:=by
            intro i
            rw [marked_eq,Comp.invoke_val]
            rw [initializeRetainedScalarArray_at]
            change zero=false at zero_eq
            exact zero_eq }

 theorem buildInitialColumns_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+6+2*input.graph.nWord ≤ capacity) :
    (buildInitialColumns input space).cost=16*input.graph.nWord+35 :=by
  unfold buildInitialColumns
  simp only [Comp.bindCertified_cost,Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,
    ReadonlyGraphInput.readNodeCount_cost,ReadonlyGraphInput.readNodeCount_val,
    Comp.emit_cost,Comp.emit_val,initializeRetainedScalarArray_cost,Comp.pure_cost]
  rw [input.graph.nWord_eq]
  omega

end SSSP.Local.RetainedOwnerResidual
