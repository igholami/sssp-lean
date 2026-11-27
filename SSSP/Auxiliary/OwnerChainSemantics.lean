import SSSP.Auxiliary.OwnerChainEdges
import SSSP.Auxiliary.Chronology

/-! The retained merged chains have exactly the paper's sorted marker times. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

theorem buildSharedPieceCalendars_chain_times_paper
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ)
    (row : SharedPieceCalendar (D := D) (cert := cert))
    (hr : row ∈ (buildSharedPieceCalendars plans store).val.1) (time : ℝ) :
    time ∈ row.chain.map Prod.fst ↔ ∃coordinate∈pieceMarkerCoords D cert row.piece,
      time = (coordinate : ℝ)*gridOrigin D cert row.piece := by
  induction plans generalizing store with
  | nil => simp only [buildSharedPieceCalendars,Comp.pure_val,List.not_mem_nil] at hr
  | cons plan rest ih =>
    simp only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val,List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact planMarkerTimes_paper plan store time
    · exact ih _ hr

theorem buildSharedPieceCalendars_chain_times_eq
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ)
    (row : SharedPieceCalendar (D := D) (cert := cert))
    (hr : row ∈ (buildSharedPieceCalendars plans store).val.1) :
    row.chain.map Prod.fst = (pieceChain D cert row.piece).map
      (fun coordinate : ℕ => (coordinate : ℝ)*gridOrigin D cert row.piece) := by
  obtain ⟨plan,_,hv⟩ := buildSharedPieceCalendars_valid_rows plans store row hr
  have hp : row.piece ∈ graphPieceReps D cert := hv.piece ▸ plan.piece_mem
  have hn := (mem_nonRootVerts_iff D cert row.piece).mp (graphPieceReps_subset_nonRoot D cert hp)
  have hpos := gridOrigin_pos D cert hn
  apply hv.sorted.eq_of_mem_iff
  · apply (List.pairwise_map (f := fun coordinate : ℕ =>
      (coordinate : ℝ)*gridOrigin D cert row.piece)).mpr
    apply (pieceChain_strictMono D cert row.piece).imp
    intro a c hac
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hac) hpos
  · intro time
    rw [buildSharedPieceCalendars_chain_times_paper plans store row hr time,List.mem_map]
    constructor
    · rintro ⟨coordinate,hc,ht⟩
      exact ⟨coordinate,(Finset.mem_sort (· ≤ ·)).mpr hc,ht.symm⟩
    · rintro ⟨coordinate,hc,ht⟩
      exact ⟨coordinate,(Finset.mem_sort (· ≤ ·)).mp hc,ht.symm⟩

def ownerRetainedChainIDs (markers : OwnerMarkerArrays (D := D) (cert := cert))
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hr : row ∈ markers.calendars) :
    List (Fin markers.size) :=
  row.chain.attach.map (fun node => ownerChainNodeID markers row hr node.val node.property)

theorem ownerRetainedChainIDs_labels (markers : OwnerMarkerArrays (D := D) (cert := cert))
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hr : row ∈ markers.calendars) :
    (ownerRetainedChainIDs markers row hr).map markers.labels =
      row.chain.map (fun node => (row.piece,node.1)) := by
  simp only [ownerRetainedChainIDs,List.map_map,Function.comp_def,ownerChainNodeID_label,
    List.attach_map_val]
  exact List.attach_map_val (f := fun node : CalendarMarker => (row.piece,node.1))

noncomputable def ownerPaperPieceMarkers (piece : Fin (auxGraph D cert).n)
    (hp : piece ∈ graphPieceReps D cert) : List (Fin (allMarkersList D cert).length) :=
  (pieceChain D cert piece).attach.map (fun coordinate => markerIdx D cert piece coordinate.val
    ⟨hp,(Finset.mem_sort (· ≤ ·)).mp coordinate.property⟩)

theorem ownerPaperPieceMarkers_labels (piece : Fin (auxGraph D cert).n)
    (hp : piece ∈ graphPieceReps D cert) :
    (ownerPaperPieceMarkers piece hp).map (paperOwnerMarkerLabel (D := D) (cert := cert)) =
      (pieceChain D cert piece).map (fun coordinate : ℕ => (piece,(coordinate : ℝ)*gridOrigin D cert piece)) := by
  change List.map (fun i : Fin (allMarkersList D cert).length =>
    paperOwnerMarkerLabel (D := D) (cert := cert) i) (ownerPaperPieceMarkers piece hp) = _
  rw [ownerPaperPieceMarkers,List.map_map]
  have he : ∀ coordinate : {n // n ∈ pieceChain D cert piece},
      paperOwnerMarkerLabel (D := D) (cert := cert)
        (markerIdx D cert piece coordinate.val ⟨hp,(Finset.mem_sort (· ≤ ·)).mp coordinate.property⟩) =
        (piece,(coordinate.val : ℝ)*gridOrigin D cert piece) := by
    intro coordinate
    apply Prod.ext
    · simp only [paperOwnerMarkerLabel,markerIdx,List.getElem_idxOf]
    · exact markerTime_markerIdx D cert piece coordinate.val _
  exact (List.map_congr_left (fun coordinate _ => he coordinate)).trans
    (List.attach_map_val (f := fun coordinate : ℕ => (piece,(coordinate : ℝ)*gridOrigin D cert piece)))

theorem ownerRetainedChainIDs_paper
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup)
    (complete : ∀piece,piece∈plans.map PieceCalendarPlan.piece ↔ piece∈graphPieceReps D cert)
    (row : SharedPieceCalendar (D := D) (cert := cert))
    (hr : row ∈ (buildOwnerMarkerArrays plans hp complete).val.calendars)
    (equiv : Fin (buildOwnerMarkerArrays plans hp complete).val.size ≃ Fin (markerDAG D cert).k)
    (hlabels : ∀ i,paperOwnerMarkerLabel (D := D) (cert := cert) (equiv i) =
      (buildOwnerMarkerArrays plans hp complete).val.labels i)
    (hpiece : row.piece ∈ graphPieceReps D cert) :
    (ownerRetainedChainIDs (buildOwnerMarkerArrays plans hp complete).val row hr).map equiv =
      ownerPaperPieceMarkers row.piece hpiece := by
  apply List.map_injective_iff.mpr (paperOwnerMarkerLabel_injective (D := D) (cert := cert))
  simp only [List.map_map,Function.comp_def,hlabels]
  rw [ownerRetainedChainIDs_labels,ownerPaperPieceMarkers_labels]
  have ht := buildSharedPieceCalendars_chain_times_eq plans #[] row hr
  have hh := congrArg (List.map (fun time => (row.piece,time))) ht
  simpa only [List.map_map,Function.comp_def] using hh

theorem readOwnerChainEdges_val (markers : OwnerMarkerArrays (D := D) (cert := cert))
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hr : row ∈ markers.calendars) :
    (readOwnerChainEdges markers row hr row.chain (fun _ h => h)).val =
      (ownerRetainedChainIDs markers row hr).zip (ownerRetainedChainIDs markers row hr).tail := by
  have hinj : Function.Injective (fun e : Fin markers.size × Fin markers.size =>
      (markers.labels e.1,markers.labels e.2)) := by
    intro a c he
    exact Prod.ext (ownerMarkerLabels_injective markers (congrArg Prod.fst he))
      (ownerMarkerLabels_injective markers (congrArg Prod.snd he))
  apply List.map_injective_iff.mpr hinj
  rw [readOwnerChainEdges_labels]
  change _ = ((ownerRetainedChainIDs markers row hr).zip
    (ownerRetainedChainIDs markers row hr).tail).map (Prod.map markers.labels markers.labels)
  rw [← List.zip_map, List.map_tail,ownerRetainedChainIDs_labels,← List.map_tail,List.zip_map]
  rfl

theorem ownerPaperPieceMarkers_get
    (piece : Fin (auxGraph D cert).n) (hp : piece ∈ graphPieceReps D cert)
    (i : ℕ) (hi : i < (pieceChain D cert piece).length) :
    (ownerPaperPieceMarkers piece hp)[i]'(by simpa only
      [ownerPaperPieceMarkers,List.length_map,List.length_attach] using hi) =
    markerIdx D cert piece (pieceChain D cert piece)[i]
      ⟨hp,(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)⟩ := by
  simp only [ownerPaperPieceMarkers,List.getElem_map,List.getElem_attach]

theorem markerIdx_allMarkers_get (i : Fin (allMarkersList D cert).length) :
    markerIdx D cert (allMarkersList D cert)[i.val].1 (allMarkersList D cert)[i.val].2
      ((mem_allMarkersList_iff D cert _ _).mp (List.getElem_mem i.isLt)) = i := by
  apply Fin.ext
  exact (allMarkersList_nodup D cert).idxOf_getElem i.val i.isLt

theorem ownerPaperPieceMarkers_zip_adj
    (piece : Fin (auxGraph D cert).n) (hp : piece ∈ graphPieceReps D cert)
    (i j : Fin (allMarkersList D cert).length)
    (he : (i,j) ∈ (ownerPaperPieceMarkers piece hp).zip (ownerPaperPieceMarkers piece hp).tail) :
    j ∈ (markerDAG D cert).adj i := by
  obtain ⟨r,hr,hget⟩ := List.mem_iff_getElem.mp he
  have hh := hr
  simp only [List.length_zip,List.length_tail,ownerPaperPieceMarkers,List.length_map,List.length_attach] at hh
  have h0 : r < (pieceChain D cert piece).length := by omega
  have h1 : r+1 < (pieceChain D cert piece).length := by omega
  have hi := congrArg Prod.fst hget
  have hj := congrArg Prod.snd hget
  simp only [List.getElem_zip,List.getElem_tail,ownerPaperPieceMarkers_get] at hi hj
  rw [← hi,← hj]
  erw [ownerPaperPieceMarkers_get,ownerPaperPieceMarkers_get]
  exact chainNextOpt_of_pieceChain D cert hp r h1

theorem ownerPaperPieceMarkers_next
    (i j : Fin (allMarkersList D cert).length) (hnext : chainNextOpt D cert i = some j) :
    ∃piece, ∃hp : piece ∈ graphPieceReps D cert,
      (i,j) ∈ (ownerPaperPieceMarkers piece hp).zip (ownerPaperPieceMarkers piece hp).tail := by
  unfold chainNextOpt at hnext
  dsimp only at hnext
  split_ifs at hnext with hlt
  · cases hnext
    let piece := (allMarkersList D cert)[i.val].1
    have hp : piece ∈ graphPieceReps D cert :=
      ((mem_allMarkersList_iff D cert _ _).mp (List.getElem_mem i.isLt)).1
    let pos := (pieceChain D cert piece).idxOf (allMarkersList D cert)[i.val].2
    have h0 : pos < (pieceChain D cert piece).length := by dsimp only [pos,piece];omega
    refine ⟨piece,hp,List.mem_iff_getElem.mpr ⟨pos,?_,?_⟩⟩
    · simp only [List.length_zip,List.length_tail,ownerPaperPieceMarkers,List.length_map,List.length_attach]
      dsimp only [pos,piece] at *
      omega
    · apply Prod.ext
      · simp only [List.getElem_zip,ownerPaperPieceMarkers_get]
        erw [ownerPaperPieceMarkers_get]
        have hm := List.getElem_idxOf h0
        apply Fin.ext
        change (allMarkersList D cert).idxOf (piece,(pieceChain D cert piece)[pos]) = i.val
        rw [hm]
        exact (allMarkersList_nodup D cert).idxOf_getElem i.val i.isLt
      · simp only [List.getElem_zip,List.getElem_tail,ownerPaperPieceMarkers_get]
        erw [ownerPaperPieceMarkers_get]

end SSSP.Auxiliary
