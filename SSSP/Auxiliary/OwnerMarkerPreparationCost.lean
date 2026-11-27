import SSSP.Auxiliary.OwnerMarkerPreparation
import SSSP.Auxiliary.OwnerMarkerNetworkCost
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)

theorem prepareOwnerMarkersWithPlans_cost
    (plans : OwnerCalendarPlans (D := D) (cert := cert)) :
    (prepareOwnerMarkersWithPlans data hmst plans).cost≤173000*(G.n+1)+56*(auxGraph D cert).m := by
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
  have hm:=buildOwnerMarkerArrays_cost plans.plans plans.nodup plans.complete
  have hr:=readOwnerWidthCalendarRows_cost arrays
  have he:=buildOwnerEndpointCache_cost data.atoms arrays equiv hlabels rowRun.val rowComplete
  have hn:=buildOwnerCompleteMarkerNetwork_cost data hmst plans.plans plans.nodup plans.complete
    equiv hlabels endpoints.val
  have hwork:=ownerCalendarPlans_work_le plans.plans plans.nodup
  have hsize:=ownerMarkerArrays_size_le arrays
  have hids:=builtOwnerMarkerIDLength plans.plans plans.nodup plans.complete
  have hrows:=readOwnerWidthCalendarRows_size_le arrays
  have hplans : plans.plans.length≤(auxGraph D cert).n := by
    simpa only [List.length_map,Fintype.card_fin] using plans.nodup.length_le_card
  have haux : (auxGraph D cert).n≤G.n:=auxN_le_n D
  have hlog : Nat.clog 2 (21*(auxGraph D cert).n+1)≤21*(auxGraph D cert).n+1 := by
    apply Nat.clog_le_of_le_pow
    exact Nat.le_of_lt (Nat.lt_pow_self (by decide))
  rw [buildOwnerMarkerArrays_plans] at hr hrows
  rw [hids] at hm
  unfold prepareOwnerMarkersWithPlans
  change (markerRun.trace++rowRun.trace++endpoints.trace++network.trace).length≤_
  simp only [List.length_append]
  change markerRun.cost+rowRun.cost+endpoints.cost+network.cost≤_
  dsimp only [markerRun,rowRun,endpoints,network,arrays] at *
  omega
theorem prepareOwnerMarkers_cost :
    (prepareOwnerMarkers data hmst).cost≤174000*(G.n+1)+56*(auxGraph D cert).m := by
  have hp:=buildOwnerCalendarPlans_cost data.atoms
  have hs:=prepareOwnerMarkersWithPlans_cost data hmst (buildOwnerCalendarPlans data.atoms).val
  have hn : (auxGraph D cert).n≤G.n:=auxN_le_n D
  rw [prepareOwnerMarkers,Comp.bind_cost']
  omega
end SSSP.Auxiliary
