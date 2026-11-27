import SSSP.Auxiliary.OwnerChainSemantics

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

theorem readAllOwnerChainEdges_mem
    (markers : OwnerMarkerArrays (D := D) (cert := cert))
    (rows : List (SharedPieceCalendar (D := D) (cert := cert)))
    (hr : ∀row∈rows,row∈markers.calendars) (edge : Fin markers.size × Fin markers.size) :
    edge ∈ (readAllOwnerChainEdges markers rows hr).val ↔
      ∃row, ∃hrow : row∈rows,
        edge∈(readOwnerChainEdges markers row (hr row hrow) row.chain (fun _ h => h)).val := by
  induction rows with
  | nil => simp [readAllOwnerChainEdges,Comp.pure_val]
  | cons row rows ih =>
    simp only [readAllOwnerChainEdges,Comp.bind_val',appendOwnerRowLists_val,List.mem_append]
    constructor
    · rintro (hfirst | htail)
      · exact ⟨row,List.mem_cons_self ..,hfirst⟩
      · obtain ⟨r,hr,h⟩ := (ih _).mp htail
        exact ⟨r,List.mem_cons_of_mem _ hr,h⟩
    · rintro ⟨r,hr,h⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl h
      · exact Or.inr ((ih _).mpr ⟨r,hr,h⟩)

theorem readOwnerChainEdges_paper
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup)
    (complete : ∀piece,piece∈plans.map PieceCalendarPlan.piece ↔ piece∈graphPieceReps D cert)
    (row : SharedPieceCalendar (D := D) (cert := cert))
    (hr : row ∈ (buildOwnerMarkerArrays plans hp complete).val.calendars)
    (equiv : Fin (buildOwnerMarkerArrays plans hp complete).val.size ≃ Fin (markerDAG D cert).k)
    (hlabels : ∀ i,paperOwnerMarkerLabel (D := D) (cert := cert) (equiv i) =
      (buildOwnerMarkerArrays plans hp complete).val.labels i)
    (hpiece : row.piece ∈ graphPieceReps D cert) :
    (readOwnerChainEdges (buildOwnerMarkerArrays plans hp complete).val row hr row.chain (fun _ h => h)).val.map
      (Prod.map equiv equiv) =
      (ownerPaperPieceMarkers row.piece hpiece).zip (ownerPaperPieceMarkers row.piece hpiece).tail := by
  rw [readOwnerChainEdges_val,← List.zip_map,List.map_tail,
    ownerRetainedChainIDs_paper plans hp complete row hr equiv hlabels hpiece]
  rfl

theorem markerDAG_adj_iff
    (i j : Fin (allMarkersList D cert).length) :
    j ∈ (markerDAG D cert).adj i ↔ chainNextOpt D cert i = some j ∨
      (i,j) ∈ (List.finRange (auxGraph D cert).m).filterMap (interpieceArcOpt D cert) := by
  change j ∈ (match chainNextOpt D cert i with | none => [] | some k => [k]) ++
    ((List.finRange (auxGraph D cert).m).filterMap fun e =>
      match interpieceArcOpt D cert e with
      | none => none
      | some (s,t) => if s=i then some t else none) ↔ _
  rw [List.mem_append]
  apply or_congr
  · cases h : chainNextOpt D cert i <;> simp [eq_comm]
  · simp only [List.mem_filterMap]
    constructor
    · rintro ⟨e,he,h⟩
      cases hn : interpieceArcOpt D cert e with
      | none => simp [hn] at h
      | some edge =>
        rcases edge with ⟨s,t⟩
        by_cases hs : s=i
        · simp only [hn,hs,ite_true,Option.some.injEq] at h
          exact ⟨e,he,by rw [hn,hs,h]⟩
        · simp [hn,hs] at h
    · rintro ⟨e,he,h⟩
      exact ⟨e,he,by simp only [h,ite_true]⟩

theorem readAllOwnerChainEdges_paper
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup)
    (complete : ∀piece,piece∈plans.map PieceCalendarPlan.piece ↔ piece∈graphPieceReps D cert)
    (equiv : Fin (buildOwnerMarkerArrays plans hp complete).val.size ≃ Fin (markerDAG D cert).k)
    (hlabels : ∀ i,paperOwnerMarkerLabel (D := D) (cert := cert) (equiv i) =
      (buildOwnerMarkerArrays plans hp complete).val.labels i)
    (x y : Fin (buildOwnerMarkerArrays plans hp complete).val.size) :
    (x,y) ∈ (readAllOwnerChainEdges (buildOwnerMarkerArrays plans hp complete).val
      (buildOwnerMarkerArrays plans hp complete).val.calendars (fun _ h => h)).val ↔
    ∃piece, ∃hpiece : piece∈graphPieceReps D cert,
      (equiv x,equiv y) ∈ (ownerPaperPieceMarkers piece hpiece).zip (ownerPaperPieceMarkers piece hpiece).tail := by
  rw [readAllOwnerChainEdges_mem]
  constructor
  · rintro ⟨row,hr,he⟩
    obtain ⟨plan,_,hv⟩ := ownerMarkerRow_valid (buildOwnerMarkerArrays plans hp complete).val row hr
    have hpiece : row.piece ∈ graphPieceReps D cert := hv.piece ▸ plan.piece_mem
    refine ⟨row.piece,hpiece,?_⟩
    rw [← readOwnerChainEdges_paper plans hp complete row hr equiv hlabels hpiece]
    exact List.mem_map.mpr ⟨(x,y),he,rfl⟩
  · rintro ⟨piece,hpiece,he⟩
    have hm := (complete piece).mpr hpiece
    rw [← buildSharedPieceCalendars_pieces plans #[]] at hm
    obtain ⟨row,hr,hrow⟩ := List.mem_map.mp hm
    have hr' : row∈(buildOwnerMarkerArrays plans hp complete).val.calendars := hr
    have hpiece' : row.piece ∈ graphPieceReps D cert := hrow ▸ hpiece
    have he' : (equiv x,equiv y) ∈ (ownerPaperPieceMarkers row.piece hpiece').zip
        (ownerPaperPieceMarkers row.piece hpiece').tail := by simpa only [hrow] using he
    rw [← readOwnerChainEdges_paper plans hp complete row hr' equiv hlabels hpiece'] at he'
    obtain ⟨edge,hedge,heq⟩ := List.mem_map.mp he'
    have hex : edge.1=x := equiv.injective (congrArg Prod.fst heq)
    have hey : edge.2=y := equiv.injective (congrArg Prod.snd heq)
    exact ⟨row,hr',by simpa only [← hex,← hey] using hedge⟩

end SSSP.Auxiliary
