import SSSP.Auxiliary.OwnerCoordinateComputation
import SSSP.Auxiliary.OwnerFamilyCalendarJoin
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)

structure CompleteOwnerWidthRows (markers : OwnerSchedulerMarkerData (D := D) (cert := cert)) where
  rows : Array (RetainedOwnerWidthCalendar markers.arrays)
  complete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
    ∃i : Fin rows.size,rows[i.val].piece=piece ∧ rows[i.val].q=q

/-- Run the bounded-key pointer join and actual horizon scans/bucket writes,
then return the static index carrying the computed activation array. -/
noncomputable def prepareOwnerSchedulerFromTables
    (tables : OwnerIndexTables data hmst)
    (markers : OwnerSchedulerMarkerData (D := D) (cert := cert))
    (rows : CompleteOwnerWidthRows markers) :
    Comp (CertifiedOwnerSchedulerInput D cert hmst) :=
  Comp.bind (buildOwnerJoinedActivationCalendar data hmst tables markers rows.rows rows.complete) fun calendar=>
    buildCertifiedOwnerSchedulerInput D cert hmst (tables.index data hmst markers) calendar
      (assembleOwnerSchedulerIndex_c0 data hmst tables.locals tables.natives tables.families.topology
        tables.families.headers (tables.families.gaps.get data tables.families.topology) markers)

theorem prepareOwnerSchedulerFromTables_cost
    (tables : OwnerIndexTables data hmst)
    (markers : OwnerSchedulerMarkerData (D := D) (cert := cert))
    (rows : CompleteOwnerWidthRows markers) :
    (prepareOwnerSchedulerFromTables data hmst tables markers rows).cost≤
      40*(tables.families.topology.groups.size+rows.rows.size)+
      7*((auxGraph D cert).n+(21*(auxGraph D cert).n+1))+
      8*Nat.clog 2 (21*(auxGraph D cert).n+1)+5+3196*G.n := by
  have hj:=buildOwnerJoinedActivationCalendar_cost data hmst tables markers rows.rows rows.complete
  have ha:=buildCertifiedOwnerSchedulerInput_cost D cert hmst (tables.index data hmst markers)
    (buildOwnerJoinedActivationCalendar data hmst tables markers rows.rows rows.complete).val
    (assembleOwnerSchedulerIndex_c0 data hmst tables.locals tables.natives tables.families.topology
      tables.families.headers (tables.families.gaps.get data tables.families.topology) markers)
  simp only [prepareOwnerSchedulerFromTables,Comp.bind_cost']
  omega

/-- Retain all preparation traces before executing the scheduler and copying
its computed labels to the original vertex coordinate array. -/
noncomputable def computeOwnerCoordinatesWithTables
    (tables : Comp (OwnerIndexTables data hmst))
    (markers : Comp (OwnerSchedulerMarkerData (D := D) (cert := cert)))
    (readRows : ∀markers : OwnerSchedulerMarkerData (D := D) (cert := cert),
      Comp (CompleteOwnerWidthRows markers))
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (projection_eq : ∀v,projection v=auxProj D v) :
    Comp {coordinate : Fin G.n → ℝ // ∀v,coordinate v=J D cert v} :=
  computeOwnerCoordinates D cert hmst
    (Comp.bind tables fun actualTables=>
      Comp.bind markers fun actualMarkers=>
        Comp.bind (readRows actualMarkers) fun rows=>
          prepareOwnerSchedulerFromTables data hmst actualTables actualMarkers rows)
    projection projection_eq
end SSSP.Auxiliary
