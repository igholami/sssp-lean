import SSSP.Local.RetainedOwnerPivotIDs
import SSSP.Local.RetainedOwnerPivotPrefixRunSemantics

/-! Exact contents of the computed initialized pivot-ID prefix. All list views
in this file occur only in erased correctness statements and proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem buildPivotIDs_contents (input : RetainedMSTSelectionInput G T root capacity live)
    (source : DegreeState input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildPivotIDs input source space).val.state.contents=
      (List.finRange G.n).reverse.filter source.values.markedValue :=by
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
  have spec:= (collectPivotPrefix_spec frame reservation.nodeWord bound initial budget).2
  have empty : initial.contents=[] :=by
    change ((reservation.reserved.table.castReserved reservation.nodeWord_eq).cells.toList.take
      (reservation.reserved.table.castReserved reservation.nodeWord_eq).written)=[]
    rw [RetainedScalarPrefix.castReserved_written,reservation.empty,List.take_zero]
  change (collectPivotPrefix frame reservation.nodeWord bound initial budget).val.contents=_
  rw [spec,empty,List.nil_append]
  change List.filter source.values.markedValue ((List.finRange G.n).take reservation.nodeWord).reverse=_
  rw [reservation.nodeWord_eq]
  rw [List.take_of_length_le (by simp only [List.length_finRange];exact le_rfl)]

 theorem buildPivotIDs_mem (input : RetainedMSTSelectionInput G T root capacity live)
    (source : DegreeState input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity)
    (v : Fin G.n) :
    v∈(buildPivotIDs input source space).val.state.contents ↔ source.values.markedValue v=true :=by
  rw [buildPivotIDs_contents]
  simp only [List.mem_filter,List.mem_reverse,List.mem_finRange,true_and]

 theorem buildPivotIDs_nodup (input : RetainedMSTSelectionInput G T root capacity live)
    (source : DegreeState input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildPivotIDs input source space).val.state.contents.Nodup :=by
  rw [buildPivotIDs_contents]
  exact (List.nodup_reverse.mpr (List.nodup_finRange G.n)).filter _

 theorem buildPivotIDs_length (input : RetainedMSTSelectionInput G T root capacity live)
    (source : DegreeState input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildPivotIDs input source space).val.state.contents.length=
      (buildPivotIDs input source space).val.state.table.written :=by
  simp only [PivotPrefixState.contents,List.length_take,Array.length_toList]
  rw [(buildPivotIDs input source space).val.state.table.size_eq]
  exact Nat.min_eq_left (buildPivotIDs input source space).val.state.table.written_le

end SSSP.Local.RetainedOwnerResidual
