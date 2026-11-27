import SSSP.Auxiliary.OwnerCompleteMarkerNetwork
import SSSP.Auxiliary.OwnerActualWidthRows
import SSSP.Auxiliary.OwnerCalendarPlanConstruction
import SSSP.Auxiliary.OwnerWidthRowBounds
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)

structure OwnerMarkerPreparation where
  markers : OwnerSchedulerMarkerData (D := D) (cert := cert)
  rows : CompleteOwnerWidthRows markers
  work_le : (markers.arrays.plans.map pieceCalendarWork).sum≤1056*G.n
  rows_size_le : rows.rows.size≤1056*G.n
  planCoverage : ∀piece∈graphPieceReps D cert,piece∈markers.arrays.plans.map PieceCalendarPlan.piece

/-- Execute all marker preprocessing: width records and piece plans, shared
numeric calendars and allocated marker IDs, retained row arrays, bounded-key
endpoint lookup, the physical edge list, and topological sorting. The chosen
renaming to paper markers appears only in correctness certificates. -/
noncomputable def prepareOwnerMarkersWithPlans
    (plans : OwnerCalendarPlans (D := D) (cert := cert)) :
    Comp (OwnerMarkerPreparation (D := D) (cert := cert)) :=
    let markerRun:=buildOwnerMarkerArrays plans.plans plans.nodup plans.complete
    let arrays:=markerRun.val
    let equiv:=Classical.choose arrays.represents
    have hlabels:=Classical.choose_spec arrays.represents
    have coverage : ∀piece∈graphPieceReps D cert,piece∈arrays.plans.map PieceCalendarPlan.piece := by
      intro piece hp
      rw [buildOwnerMarkerArrays_plans]
      exact (plans.complete piece).mpr hp
    let rowRun:=readOwnerWidthCalendarRows arrays
    have rowComplete:=readOwnerWidthCalendarRows_complete arrays coverage
    let endpoints:=buildOwnerEndpointCache data.atoms arrays equiv hlabels rowRun.val rowComplete
    let network:=buildOwnerCompleteMarkerNetwork data hmst plans.plans plans.nodup plans.complete
      equiv hlabels endpoints.val
    let completeRows : CompleteOwnerWidthRows network.val := {
      rows:=rowRun.val
      complete:=rowComplete }
    have hwork : (arrays.plans.map pieceCalendarWork).sum≤1056*G.n := by
      rw [buildOwnerMarkerArrays_plans]
      exact ownerCalendarPlans_work_le plans.plans plans.nodup
    { val := {
        markers := network.val
        rows := completeRows
        work_le := hwork
        rows_size_le := (readOwnerWidthCalendarRows_size_le arrays).trans hwork
        planCoverage := coverage }
      trace := markerRun.trace++rowRun.trace++endpoints.trace++network.trace }
noncomputable def prepareOwnerMarkers : Comp (OwnerMarkerPreparation (D := D) (cert := cert)) :=
  Comp.bind (buildOwnerCalendarPlans data.atoms) (prepareOwnerMarkersWithPlans data hmst)
end SSSP.Auxiliary
