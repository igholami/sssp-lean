import SSSP.Local.RetainedOwnerPivotPrefixRun

/-! Reserve an unread ID column and collect the actual true pivot bits into
its initialized prefix. No pivot-set enumeration or list materialization is
performed by the implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure PivotIDReservation (input : RetainedMSTSelectionInput G T root capacity live) where
  nodeWord : ℕ
  nodeWord_eq : nodeWord=G.n
  reserved : RetainedPrefixAllocation (Fin G.n) nodeWord input.graph.arena live
  empty : reserved.table.written=0

noncomputable def reservePivotIDs (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) : Comp (PivotIDReservation input) :=
  input.graph.readNodeCount.bindCertified fun count count_eq =>
  Comp.bind (Comp.emit .wordAdd input.rootWord) fun fallback =>
    have same : count=G.n:=count_eq.trans (ReadonlyGraphInput.readNodeCount_val input.graph)
    have enough : input.graph.arena.cursor+3+count ≤ capacity :=by
      rw [same,←input.graph.nWord_eq]
      exact space
    (Comp.invoke fun _=>reserveRetainedScalarPrefix (.index G.n) fallback input.graph.arena live
      input.graph.bounded input.graph.disjoint count enough).bindCertified fun reserved reserved_eq =>
      Comp.pure {
        nodeWord:=count
        nodeWord_eq:=same
        reserved:=reserved
        empty:=by rw [reserved_eq,Comp.invoke_val];rfl }

 theorem reservePivotIDs_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) : (reservePivotIDs input space).cost=14 :=by
  unfold reservePivotIDs
  simp only [Comp.bindCertified_cost,Comp.bind_cost',ReadonlyGraphInput.readNodeCount_cost,
    Comp.emit_cost,Comp.invoke_cost,reserveRetainedScalarPrefix_cost,Comp.pure_cost]

structure PivotIDsOutput (input : RetainedMSTSelectionInput G T root capacity live)
    (reservation : PivotIDReservation input) where
  frame : RetainedMSTSelectionInput G T root capacity (reservation.reserved.table.span::live)
  state : PivotPrefixState frame
  frame_eq : frame=input.extendPrefix reservation.reserved

noncomputable def buildPivotIDs (input : RetainedMSTSelectionInput G T root capacity live)
    (source : DegreeState input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    Comp (PivotIDsOutput input (reservePivotIDs input space).val) :=by
  let reserve:=Comp.invoke fun _=>reservePivotIDs input space
  let frame:=input.extendPrefix reserve.val.reserved
  let initial:=PivotPrefixState.fromReservation source reserve.val.reserved reserve.val.nodeWord_eq
  have bound : reserve.val.nodeWord ≤ frame.graph.nWord :=by
    change reserve.val.nodeWord ≤ input.graph.nWord
    rw [reserve.val.nodeWord_eq,input.graph.nWord_eq]
  have budget : initial.table.written+reserve.val.nodeWord ≤ G.n :=by
    change (reserve.val.reserved.table.castReserved reserve.val.nodeWord_eq).written+reserve.val.nodeWord ≤ G.n
    rw [RetainedScalarPrefix.castReserved_written,reserve.val.empty,reserve.val.nodeWord_eq]
    omega
  let collected:=Comp.invoke fun _=>collectPivotPrefix frame reserve.val.nodeWord bound initial budget
  exact {
    val:={frame:=frame,state:=collected.val,frame_eq:=rfl}
    trace:=reserve.trace++collected.trace }

 theorem buildPivotIDs_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (source : DegreeState input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildPivotIDs input source space).cost ≤ 15*input.graph.nWord+18 :=by
  let reservation:=(reservePivotIDs input space).val
  let frame:=input.extendPrefix reservation.reserved
  let initial:=PivotPrefixState.fromReservation source reservation.reserved reservation.nodeWord_eq
  have bound : reservation.nodeWord ≤ frame.graph.nWord :=by
    change reservation.nodeWord ≤ input.graph.nWord
    rw [reservation.nodeWord_eq,input.graph.nWord_eq]
  have budget : initial.table.written+reservation.nodeWord ≤ G.n :=by
    change (reservation.reserved.table.castReserved reservation.nodeWord_eq).written+reservation.nodeWord ≤ G.n
    rw [RetainedScalarPrefix.castReserved_written,reservation.empty,reservation.nodeWord_eq]
    omega
  have collected:=collectPivotPrefix_cost frame reservation.nodeWord bound initial budget
  conv at collected=>rhs;rw [reservation.nodeWord_eq,←input.graph.nWord_eq]
  unfold buildPivotIDs
  simp only [Comp.cost,List.length_append]
  change (Comp.invoke fun _=>reservePivotIDs input space).cost+
    (Comp.invoke fun _=>collectPivotPrefix frame reservation.nodeWord bound initial budget).cost ≤ _
  rw [Comp.invoke_cost,reservePivotIDs_cost,Comp.invoke_cost]
  omega

end SSSP.Local.RetainedOwnerResidual
