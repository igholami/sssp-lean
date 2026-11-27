import SSSP.Auxiliary.OwnerWidthRowTable
import SSSP.Auxiliary.OwnerCalendarWorkBound
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
theorem readOwnerWidthCalendarRows_size_le
    (arrays : OwnerMarkerArrays (D := D) (cert := cert)) :
    (readOwnerWidthCalendarRows arrays).val.size≤(arrays.plans.map pieceCalendarWork).sum := by
  have hk:=congrArg List.length (readOwnerWidthCalendarRows_keys arrays)
  simp only [List.length_map,Array.length_toList] at hk
  exact hk.le.trans (ownerPlanRowCount_le arrays.plans)
theorem ownerMarkerArrays_size_le
    (arrays : OwnerMarkerArrays (D := D) (cert := cert)) : arrays.size≤1056*G.n := by
  obtain ⟨equiv,_⟩:=arrays.represents
  have he : arrays.size=(markerDAG D cert).k:=by
    simpa only [Fintype.card_fin] using Fintype.card_congr equiv
  rw [he]
  exact allMarkersList_length_le D cert

theorem builtOwnerMarkerIDLength
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup)
    (complete : ∀piece,piece∈plans.map PieceCalendarPlan.piece ↔ piece∈graphPieceReps D cert) :
    (sharedPieceIDs (buildSharedPieceCalendars plans #[]).val.1).length=
      (buildOwnerMarkerArrays plans hp complete).val.size := by
  change (sharedPieceIDs (buildSharedPieceCalendars plans #[]).val.1).length=
    (buildSharedPieceCalendars plans #[]).val.2.size
  rw [buildSharedPieceCalendars_size_balance]
  simp only [Array.size_empty,Nat.zero_add]
end SSSP.Auxiliary
