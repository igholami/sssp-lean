import SSSP.Auxiliary.OwnerMarkerEdgesSemantics
import SSSP.Auxiliary.OwnerEndpointConstruction
import SSSP.Auxiliary.OwnerSchedulerAssembly

/-! Assemble the physical marker graph from returned merged chains and cached
endpoint IDs. Its vertex renaming is used only in the correctness proof. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)
  (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
  (hp : (plans.map PieceCalendarPlan.piece).Nodup)
  (complete : ∀piece,piece∈plans.map PieceCalendarPlan.piece ↔ piece∈graphPieceReps D cert)


variable (equiv : Fin (((buildOwnerMarkerArrays plans hp complete).val)).size ≃ Fin (markerDAG D cert).k)
  (hlabels : ∀i,paperOwnerMarkerLabel (D := D) (cert := cert) (equiv i)=(((buildOwnerMarkerArrays plans hp complete).val)).labels i)
  (endpoints : OwnerEndpointCache ((buildOwnerMarkerArrays plans hp complete).val) equiv)

noncomputable def buildOwnerInterpieceEdgeArray : Comp (List (Fin (((buildOwnerMarkerArrays plans hp complete).val)).size × Fin (((buildOwnerMarkerArrays plans hp complete).val)).size)) :=
  scanOwnerInterpieceEdges ((buildOwnerMarkerArrays plans hp complete).val) (auxGraph D cert).u (auxGraph D cert).v
    data.exitIndex.piece data.exitIndex.upper data.exitIndex.lower
    (endpoints.upper ((buildOwnerMarkerArrays plans hp complete).val) equiv) (endpoints.lower ((buildOwnerMarkerArrays plans hp complete).val) equiv)
    (List.finRange (auxGraph D cert).m)

theorem buildOwnerInterpieceEdgeArray_paper :
    (buildOwnerInterpieceEdgeArray data plans hp complete equiv endpoints).val.map (Prod.map equiv equiv) =
      (List.finRange (auxGraph D cert).m).filterMap (interpieceArcOpt D cert) := by
  exact scanOwnerInterpieceEdges_paper ((buildOwnerMarkerArrays plans hp complete).val) (auxGraph D cert).u (auxGraph D cert).v
    data.exitIndex.piece data.exitIndex.upper data.exitIndex.lower
    (endpoints.upper ((buildOwnerMarkerArrays plans hp complete).val) equiv) (endpoints.lower ((buildOwnerMarkerArrays plans hp complete).val) equiv) equiv
    (fun _ => rfl) (fun _ => rfl) data.exitIndex.piece_eq data.exitIndex.upper_eq data.exitIndex.lower_eq
    (endpoints.upper_eq ((buildOwnerMarkerArrays plans hp complete).val) equiv) (endpoints.lower_eq ((buildOwnerMarkerArrays plans hp complete).val) equiv) _

noncomputable def buildOwnerCompleteMarkerEdges : Comp (List (Fin (((buildOwnerMarkerArrays plans hp complete).val)).size × Fin (((buildOwnerMarkerArrays plans hp complete).val)).size)) :=
  Comp.bind (readAllOwnerChainEdges ((buildOwnerMarkerArrays plans hp complete).val) (((buildOwnerMarkerArrays plans hp complete).val)).calendars (fun _ h => h)) fun chain =>
  Comp.bind (buildOwnerInterpieceEdgeArray data plans hp complete equiv endpoints) fun interpiece =>
    appendOwnerRowLists chain interpiece

include hlabels in
theorem buildOwnerCompleteMarkerEdges_paper (x y : Fin (((buildOwnerMarkerArrays plans hp complete).val)).size) :
    (x,y)∈(buildOwnerCompleteMarkerEdges data plans hp complete equiv endpoints).val ↔
      equiv y∈(markerDAG D cert).adj (equiv x) := by
  simp only [buildOwnerCompleteMarkerEdges,Comp.bind_val',appendOwnerRowLists_val,List.mem_append]
  constructor
  · rintro (hc | hi)
    · obtain ⟨piece,hpiece,he⟩ := (readAllOwnerChainEdges_paper plans hp complete equiv hlabels x y).mp hc
      exact ownerPaperPieceMarkers_zip_adj piece hpiece (equiv x) (equiv y) he
    · apply (markerDAG_adj_iff (equiv x) (equiv y)).mpr
      apply Or.inr
      rw [← buildOwnerInterpieceEdgeArray_paper data plans hp complete equiv endpoints]
      exact List.mem_map.mpr ⟨(x,y),hi,rfl⟩
  · intro he
    rcases (markerDAG_adj_iff (equiv x) (equiv y)).mp he with hc | hi
    · exact Or.inl ((readAllOwnerChainEdges_paper plans hp complete equiv hlabels x y).mpr
        (ownerPaperPieceMarkers_next (equiv x) (equiv y) hc))
    · apply Or.inr
      rw [← buildOwnerInterpieceEdgeArray_paper data plans hp complete equiv endpoints] at hi
      obtain ⟨edge,hedge,heq⟩ := List.mem_map.mp hi
      have hx : edge.1=x := equiv.injective (congrArg Prod.fst heq)
      have hy : edge.2=y := equiv.injective (congrArg Prod.snd heq)
      simpa only [← hx,← hy] using hedge

include hmst hlabels in
theorem buildOwnerCompleteMarkerEdges_time_lt (edge : Fin (((buildOwnerMarkerArrays plans hp complete).val)).size × Fin (((buildOwnerMarkerArrays plans hp complete).val)).size)
    (he : edge∈(buildOwnerCompleteMarkerEdges data plans hp complete equiv endpoints).val) :
    ((((buildOwnerMarkerArrays plans hp complete).val)).labels edge.1).2 < ((((buildOwnerMarkerArrays plans hp complete).val)).labels edge.2).2 := by
  have hadj := (buildOwnerCompleteMarkerEdges_paper data plans hp complete equiv hlabels endpoints edge.1 edge.2).mp he
  have ht := markerDAG_arc_time_lt D cert hmst hadj
  simpa only [← hlabels,paperOwnerMarkerLabel] using ht

noncomputable def buildOwnerCompleteMarkerNetwork : Comp (OwnerSchedulerMarkerData (D := D) (cert := cert)) :=
  let edgeRun := buildOwnerCompleteMarkerEdges data plans hp complete equiv endpoints
  let networkRun := buildOwnerMarkerNetwork ((buildOwnerMarkerArrays plans hp complete).val) edgeRun.val
    (buildOwnerCompleteMarkerEdges_time_lt data hmst plans hp complete equiv hlabels endpoints)
  { val :=
      { arrays := ((buildOwnerMarkerArrays plans hp complete).val)
        network := networkRun.val
        markerEquiv := equiv
        labels_eq := hlabels
        adjacency_eq := fun x y => (ownerStoredMarkerGraph_adj ((buildOwnerMarkerArrays plans hp complete).val) edgeRun.val x y).trans
          (buildOwnerCompleteMarkerEdges_paper data plans hp complete equiv hlabels endpoints x y) }
    trace := edgeRun.trace ++ networkRun.trace }

end SSSP.Auxiliary
