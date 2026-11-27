import SSSP.Auxiliary.OwnerCalendarPlanConstruction
import SSSP.Auxiliary.OwnerMarkerConstruction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure PreparedOwnerSharedMarkers where
  planData : OwnerCalendarPlans (D := D) (cert := cert)
  arrays : OwnerMarkerArrays (D := D) (cert := cert)
  arrays_eq : arrays=(buildOwnerMarkerArrays planData.plans planData.nodup planData.complete).val
  complete : ∀piece∈graphPieceReps D cert,piece∈arrays.plans.map PieceCalendarPlan.piece

/-- Actual width records, bounded-key piece plans, shared calendars and marker
stores, retaining the returned plan-coverage certificate for row lookup. -/
noncomputable def prepareOwnerSharedMarkers
    (data : PhysicalAtomRuntime (D := D) (cert := cert)) :
    Comp (PreparedOwnerSharedMarkers (D := D) (cert := cert)) :=
  Comp.bind (buildOwnerCalendarPlans data) fun plans=>
    let run:=buildOwnerMarkerArrays plans.plans plans.nodup plans.complete
    { val := {
        planData := plans
        arrays := run.val
        arrays_eq := rfl
        complete := fun piece hp => by
          rw [buildOwnerMarkerArrays_plans]
          exact (plans.complete piece).mpr hp }
      trace := run.trace }
theorem prepareOwnerSharedMarkers_cost
    (data : PhysicalAtomRuntime (D := D) (cert := cert)) :
    (prepareOwnerSharedMarkers data).cost≤
      722*((auxGraph D cert).n+1)+
      36*((buildOwnerCalendarPlans data).val.plans.map pieceCalendarWork).sum+
      8*(buildOwnerCalendarPlans data).val.plans.length+
      9*(sharedPieceIDs (buildSharedPieceCalendars (buildOwnerCalendarPlans data).val.plans #[]).val.1).length := by
  have hp:=buildOwnerCalendarPlans_cost data
  have hm:=buildOwnerMarkerArrays_cost (buildOwnerCalendarPlans data).val.plans
    (buildOwnerCalendarPlans data).val.nodup (buildOwnerCalendarPlans data).val.complete
  simp only [prepareOwnerSharedMarkers,Comp.bind_cost']
  change (buildOwnerCalendarPlans data).cost+
    (buildOwnerMarkerArrays (buildOwnerCalendarPlans data).val.plans
      (buildOwnerCalendarPlans data).val.nodup (buildOwnerCalendarPlans data).val.complete).cost≤_
  omega
end SSSP.Auxiliary
