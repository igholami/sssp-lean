import SSSP.Auxiliary.OwnerPreparedCoordinates
import SSSP.Auxiliary.OwnerWidthRowTable
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)

noncomputable def readCompleteOwnerWidthRows
    (markers : OwnerSchedulerMarkerData (D := D) (cert := cert))
    (complete : ∀piece∈graphPieceReps D cert,piece∈markers.arrays.plans.map PieceCalendarPlan.piece) :
    Comp (CompleteOwnerWidthRows markers) :=
  let run:=readOwnerWidthCalendarRows markers.arrays
  {val:=⟨run.val,readOwnerWidthCalendarRows_complete markers.arrays complete⟩,trace:=run.trace}

theorem readCompleteOwnerWidthRows_cost
    (markers : OwnerSchedulerMarkerData (D := D) (cert := cert))
    (complete : ∀piece∈graphPieceReps D cert,piece∈markers.arrays.plans.map PieceCalendarPlan.piece) :
    (readCompleteOwnerWidthRows markers complete).cost≤
      43*(markers.arrays.plans.map pieceCalendarWork).sum :=
  readOwnerWidthCalendarRows_cost markers.arrays

/-- Actual calendar row construction, request joining, and certified activation
construction, using the shared store returned by marker preprocessing. -/
noncomputable def prepareOwnerSchedulerWithReadRows
    (tables : OwnerIndexTables data hmst)
    (markers : OwnerSchedulerMarkerData (D := D) (cert := cert))
    (complete : ∀piece∈graphPieceReps D cert,piece∈markers.arrays.plans.map PieceCalendarPlan.piece) :
    Comp (CertifiedOwnerSchedulerInput D cert hmst) :=
  Comp.bind (readCompleteOwnerWidthRows markers complete) fun rows=>
    prepareOwnerSchedulerFromTables data hmst tables markers rows
end SSSP.Auxiliary
