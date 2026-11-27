import SSSP.Local.RetainedOwnerBoundaryExtension
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Primitives.RetainedScalarTransport

/-! Actual n-cell cut flags; original graph edge IDs need no m-cell table. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure OwnerCutColumn (input : RetainedMSTSelectionInput G T root capacity live) where
  nodeWord : ℕ
  nodeWord_eq : nodeWord=G.n
  allocation : RetainedScalarAllocation Bool nodeWord input.graph.arena live
  empty : ∀i : Fin nodeWord,allocation.table.cells[i.val]'(by rw [allocation.table.size_eq];exact i.isLt)=false

noncomputable def buildOwnerCutColumn (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+input.graph.nWord≤capacity) : Comp (OwnerCutColumn input) :=
  input.graph.readNodeCount.bindCertified fun count count_eq=>
  (Comp.emit .wordCmp (decide (0=1))).bindCertified fun no no_eq=>
    have same : count=G.n:=count_eq.trans (ReadonlyGraphInput.readNodeCount_val input.graph)
    have room : input.graph.arena.cursor+3+count≤capacity :=by rw [same,←input.graph.nWord_eq];exact space
    (Comp.invoke fun _=>initializeRetainedScalarArray .bit no input.graph.arena live input.graph.bounded
      input.graph.disjoint count room).bindCertified fun allocation allocation_eq=>
    Comp.pure {
      nodeWord:=count
      nodeWord_eq:=same
      allocation:=allocation
      empty:=by
        intro i
        rw [allocation_eq,Comp.invoke_val,initializeRetainedScalarArray_at,no_eq,Comp.emit_val]
        rfl }

 theorem buildOwnerCutColumn_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+input.graph.nWord≤capacity) :
    (buildOwnerCutColumn input space).cost=8*input.graph.nWord+18 :=by
  unfold buildOwnerCutColumn
  simp only [Comp.bindCertified_cost,ReadonlyGraphInput.readNodeCount_cost,Comp.emit_cost,
    Comp.invoke_cost,initializeRetainedScalarArray_cost,Comp.pure_cost,ReadonlyGraphInput.readNodeCount_val]
  rw [input.graph.nWord_eq]
  omega

structure OwnerCutState (input : RetainedMSTSelectionInput G T root capacity live) where
  boundaries : BoundaryState input
  boundaryBounds : boundaries.Bounded
  boundaryPairs : BoundaryState.PairsValid boundaries.components boundaries
  cuts : RetainedScalarArray capacity Bool G.n
  owned : ScalarArrayOwnership live cuts

@[inline] def initialOwnerCutState (input : RetainedMSTSelectionInput G T root capacity live)
    (boundaries : BoundaryState input) (bounded : boundaries.Bounded)
    (pairs : BoundaryState.PairsValid boundaries.components boundaries) (column : OwnerCutColumn input) :
    OwnerCutState (input.extend column.allocation) := {
  boundaries:=boundaries.extend column.allocation
  boundaryBounds:=boundaries.extend_bounded bounded column.allocation
  boundaryPairs:=boundaries.extend_pairs pairs column.allocation
  cuts:=column.allocation.table.castLength column.nodeWord_eq
  owned:=RetainedScalarArray.castLength_owned _ _ column.allocation.owned }

end SSSP.Local.RetainedOwnerResidual
