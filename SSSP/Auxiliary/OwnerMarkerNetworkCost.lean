import SSSP.Auxiliary.OwnerCompleteMarkerNetwork

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)
  (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
  (hp : (plans.map PieceCalendarPlan.piece).Nodup)
  (complete : ∀piece,piece∈plans.map PieceCalendarPlan.piece ↔ piece∈graphPieceReps D cert)
variable (equiv : Fin (((buildOwnerMarkerArrays plans hp complete).val)).size ≃ Fin (markerDAG D cert).k)
  (hlabels : ∀i,paperOwnerMarkerLabel (D := D) (cert := cert) (equiv i)=(((buildOwnerMarkerArrays plans hp complete).val)).labels i)
  (endpoints : OwnerEndpointCache ((buildOwnerMarkerArrays plans hp complete).val) equiv)

theorem builtOwnerMarkerChainLength :
    ((((buildOwnerMarkerArrays plans hp complete).val)).calendars.map (fun row => row.chain.length)).sum = (((buildOwnerMarkerArrays plans hp complete).val)).size := by
  change (((buildSharedPieceCalendars plans #[]).val.1).map (fun row => row.chain.length)).sum =
    (buildSharedPieceCalendars plans #[]).val.2.size
  rw [buildSharedPieceCalendars_size_balance]
  simp only [Array.size_empty,Nat.zero_add,sharedPieceIDs,List.length_flatMap,List.map_map,List.length_map]

theorem buildOwnerInterpieceEdgeArray_length_le :
    (buildOwnerInterpieceEdgeArray data plans hp complete equiv endpoints).val.length ≤ (auxGraph D cert).m := by
  have h := congrArg List.length (buildOwnerInterpieceEdgeArray_paper data plans hp complete equiv endpoints)
  simp only [List.length_map] at h
  rw [h]
  exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange (n := (auxGraph D cert).m))

theorem buildOwnerInterpieceEdgeArray_cost :
    (buildOwnerInterpieceEdgeArray data plans hp complete equiv endpoints).cost ≤ 41*(auxGraph D cert).m := by
  unfold buildOwnerInterpieceEdgeArray
  simpa only [List.length_finRange] using scanOwnerInterpieceEdges_cost ((buildOwnerMarkerArrays plans hp complete).val)
    (auxGraph D cert).u (auxGraph D cert).v data.exitIndex.piece data.exitIndex.upper data.exitIndex.lower
    (endpoints.upper ((buildOwnerMarkerArrays plans hp complete).val) equiv) (endpoints.lower ((buildOwnerMarkerArrays plans hp complete).val) equiv) (List.finRange (auxGraph D cert).m)

theorem buildOwnerCompleteMarkerNetwork_cost :
    (buildOwnerCompleteMarkerNetwork data hmst plans hp complete equiv hlabels endpoints).cost ≤
      30*(((buildOwnerMarkerArrays plans hp complete).val)).size+56*(auxGraph D cert).m+10 := by
  have hc := readAllOwnerChainEdges_cost ((buildOwnerMarkerArrays plans hp complete).val) (((buildOwnerMarkerArrays plans hp complete).val)).calendars (fun _ h => h)
  have hl := readAllOwnerChainEdges_length_le ((buildOwnerMarkerArrays plans hp complete).val) (((buildOwnerMarkerArrays plans hp complete).val)).calendars (fun _ h => h)
  rw [builtOwnerMarkerChainLength plans hp complete] at hc hl
  have hi := buildOwnerInterpieceEdgeArray_cost data plans hp complete equiv endpoints
  have hil := buildOwnerInterpieceEdgeArray_length_le data plans hp complete equiv endpoints
  let edgeRun := buildOwnerCompleteMarkerEdges data plans hp complete equiv endpoints
  have hecost : edgeRun.cost =
      (readAllOwnerChainEdges ((buildOwnerMarkerArrays plans hp complete).val) (((buildOwnerMarkerArrays plans hp complete).val)).calendars (fun _ h => h)).cost +
      ((buildOwnerInterpieceEdgeArray data plans hp complete equiv endpoints).cost +
       2*(readAllOwnerChainEdges ((buildOwnerMarkerArrays plans hp complete).val) (((buildOwnerMarkerArrays plans hp complete).val)).calendars (fun _ h => h)).val.length) := by
    simp only [edgeRun,buildOwnerCompleteMarkerEdges,Comp.bind_cost',Comp.bind_val',appendOwnerRowLists_cost]
  have helen : edgeRun.val.length =
      (readAllOwnerChainEdges ((buildOwnerMarkerArrays plans hp complete).val) (((buildOwnerMarkerArrays plans hp complete).val)).calendars (fun _ h => h)).val.length +
      (buildOwnerInterpieceEdgeArray data plans hp complete equiv endpoints).val.length := by
    simp only [edgeRun,buildOwnerCompleteMarkerEdges,Comp.bind_val',appendOwnerRowLists_val,List.length_append]
  have hn := buildOwnerMarkerNetwork_cost ((buildOwnerMarkerArrays plans hp complete).val) edgeRun.val
    (buildOwnerCompleteMarkerEdges_time_lt data hmst plans hp complete equiv hlabels endpoints)
  unfold buildOwnerCompleteMarkerNetwork
  simp only [Comp.cost,List.length_append]
  change edgeRun.cost + (buildOwnerMarkerNetwork ((buildOwnerMarkerArrays plans hp complete).val) edgeRun.val _).cost ≤ _
  omega

end SSSP.Auxiliary
