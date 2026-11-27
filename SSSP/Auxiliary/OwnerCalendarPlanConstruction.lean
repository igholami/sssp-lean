import SSSP.Auxiliary.OwnerPiecePlans
import SSSP.Auxiliary.OwnerWidthRecordCost

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure OwnerCalendarPlans where
  plans : List (PieceCalendarPlan (D := D) (cert := cert))
  nodup : (plans.map PieceCalendarPlan.piece).Nodup
  complete : ∀piece, piece∈plans.map PieceCalendarPlan.piece ↔ piece∈graphPieceReps D cert

/-- Execute width-record construction, bounded-key sorting, and piece grouping.
The proof certificates describe the returned records, rather than replacing
these stages by a semantic enumeration of the occupied widths. -/
noncomputable def buildOwnerCalendarPlans
    (data : PhysicalAtomRuntime (D := D) (cert := cert)) :
    Comp (OwnerCalendarPlans (D := D) (cert := cert)) :=
  let widths := buildOwnerWidthCalendarRecords data
  Comp.bind (⟨⟨widths.val,rfl⟩,widths.trace⟩ :
    Comp {rows : List (WidthCalendarRecord D cert) // rows=widths.val}) fun returned =>
    have hn : (returned.val.map (fun row=>(row.piece,row.q))).Nodup := by
      rw [returned.property]
      exact buildOwnerWidthCalendarRecords_nodup data
    have hc : ∀piece, piece∈graphPieceReps D cert → ∀q,
        q∈occupiedWidths D cert piece ↔ ∃row∈returned.val,row.piece=piece ∧ row.q=q := by
      intro piece hp q
      rw [returned.property]
      exact buildOwnerWidthCalendarRecords_complete data piece hp q
    let plans := buildOwnerPiecePlans returned.val hn hc
    { val := { plans := plans.val
               nodup := buildOwnerPiecePlans_nodup returned.val hn hc
               complete := buildOwnerPiecePlans_complete returned.val hn hc }
      trace := plans.trace }

theorem buildOwnerCalendarPlans_cost
    (data : PhysicalAtomRuntime (D := D) (cert := cert)) :
    (buildOwnerCalendarPlans data).cost≤722*((auxGraph D cert).n+1) := by
  have hw := buildOwnerWidthCalendarRecords_cost data
  have hl := buildOwnerWidthCalendarRecords_length data
  have hp := buildOwnerPiecePlans_cost (buildOwnerWidthCalendarRecords data).val
    (buildOwnerWidthCalendarRecords_nodup data)
    (fun piece hpiece q => buildOwnerWidthCalendarRecords_complete data piece hpiece q)
  unfold buildOwnerCalendarPlans
  simp only [Comp.bind_cost']
  change (buildOwnerWidthCalendarRecords data).cost+
    (buildOwnerPiecePlans (buildOwnerWidthCalendarRecords data).val
      (buildOwnerWidthCalendarRecords_nodup data)
      (fun piece hpiece q => buildOwnerWidthCalendarRecords_complete data piece hpiece q)).cost≤_
  omega
end SSSP.Auxiliary
