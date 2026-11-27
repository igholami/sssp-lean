import SSSP.Auxiliary.OwnerMarkerConstruction
import SSSP.Primitives.CountedStorage

/-! Retained typed width-calendar rows. IDs are copied from the actual shared
calendar output; numeric clocks and paper labels are certificates about those
returned IDs, not searches in the paper's semantic marker list. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

def packOwnerMarkerIDList {size : ℕ} (raw : List ℕ) (hbound : ∀ id ∈ raw, id < size) :
    Comp (List (Fin size)) :=
  match raw with
  | [] => Comp.pure []
  | id :: rest =>
    Comp.bind (Comp.emit .arrayRead (⟨id,rfl⟩ : {stored : ℕ // stored = id})) fun stored =>
    Comp.bind (packOwnerMarkerIDList rest (fun j hj => hbound j (List.mem_cons_of_mem _ hj))) fun tail =>
      Comp.emit .arrayWrite (⟨stored.val,stored.property.symm ▸ hbound id (List.mem_cons_self ..)⟩ :: tail)

theorem packOwnerMarkerIDList_values {size : ℕ} (raw : List ℕ) (hbound : ∀ id ∈ raw, id < size) :
    (packOwnerMarkerIDList raw hbound).val.map Fin.val = raw := by
  induction raw with
  | nil => rfl
  | cons id rest ih =>
    simp only [packOwnerMarkerIDList,Comp.bind_val',Comp.emit_val,List.map_cons,ih]

theorem packOwnerMarkerIDList_cost {size : ℕ} (raw : List ℕ) (hbound : ∀ id ∈ raw, id < size) :
    (packOwnerMarkerIDList raw hbound).cost = 2 * raw.length := by
  induction raw with
  | nil => rfl
  | cons id rest ih =>
    simp only [packOwnerMarkerIDList,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost,ih,List.length_cons]
    omega

def packOwnerMarkerIDs {size : ℕ} (raw : List ℕ) (hbound : ∀ id ∈ raw, id < size) :
    Comp (Array (Fin size)) :=
  Comp.bind (packOwnerMarkerIDList raw hbound) fun ids =>
    copyScalarListWithoutFallback (.index size) ids

theorem packOwnerMarkerIDs_values {size : ℕ} (raw : List ℕ) (hbound : ∀ id ∈ raw, id < size) :
    (packOwnerMarkerIDs raw hbound).val.toList.map Fin.val = raw := by
  simp only [packOwnerMarkerIDs,Comp.bind_val',copyScalarListWithoutFallback_toList,packOwnerMarkerIDList_values]

theorem packOwnerMarkerIDs_size {size : ℕ} (raw : List ℕ) (hbound : ∀ id ∈ raw, id < size) :
    (packOwnerMarkerIDs raw hbound).val.size = raw.length := by
  have h := congrArg List.length (packOwnerMarkerIDs_values raw hbound)
  simpa only [List.length_map,Array.length_toList] using h

theorem packOwnerMarkerIDs_at {size : ℕ} (raw : List ℕ) (hbound : ∀ id ∈ raw, id < size)
    (i : Fin (packOwnerMarkerIDs raw hbound).val.size) :
    ((packOwnerMarkerIDs raw hbound).val[i.val]).val =
      raw[i.val]'(by rw [← packOwnerMarkerIDs_size raw hbound];exact i.isLt) := by
  have hi : i.val < raw.length := by rw [← packOwnerMarkerIDs_size raw hbound];exact i.isLt
  have h := congrArg (fun xs : List ℕ => xs[i.val]?) (packOwnerMarkerIDs_values raw hbound)
  rw [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem packOwnerMarkerIDs_cost {size : ℕ} (raw : List ℕ) (hbound : ∀ id ∈ raw, id < size) :
    (packOwnerMarkerIDs raw hbound).cost ≤18*raw.length+17 :=by
  have hl : (packOwnerMarkerIDList raw hbound).val.length=raw.length :=by
    simpa only [List.length_map] using congrArg List.length (packOwnerMarkerIDList_values raw hbound)
  have hc:=copyScalarListWithoutFallback_cost (.index size) (packOwnerMarkerIDList raw hbound).val
  simp only [packOwnerMarkerIDs,Comp.bind_cost',packOwnerMarkerIDList_cost]
  omega

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (markers : OwnerMarkerArrays (D := D) (cert := cert))

structure RetainedOwnerWidthCalendar where
  piece : Fin (auxGraph D cert).n
  piece_mem : piece ∈ graphPieceReps D cert
  q : ℕ
  occupied : q ∈ occupiedWidths D cert piece
  width : ℝ
  width_eq : width = gridVal D cert piece q
  count : ℕ
  count_eq : count = cellCount D cert piece q
  ids : Array (Fin markers.size)
  ids_size : ids.size = count + 1
  labels_correct : ∀ i : Fin ids.size, markers.labels ids[i.val] = (piece,(i.val : ℝ) * width)

theorem RetainedOwnerWidthCalendar.marker_at
    (row : RetainedOwnerWidthCalendar markers)
    (equiv : Fin markers.size ≃ Fin (markerDAG D cert).k)
    (hlabels : ∀ id, paperOwnerMarkerLabel (D := D) (cert := cert) (equiv id) = markers.labels id)
    (i : Fin row.ids.size) :
    (allMarkersList D cert)[(equiv row.ids[i.val]).val] = (row.piece,i.val * 2 ^ row.q) := by
  have hi : i.val < cellCount D cert row.piece row.q + 1 := by
    have hs := row.ids_size.trans (congrArg (fun n : ℕ => n+1) row.count_eq)
    omega
  have hc : i.val * 2 ^ row.q ∈ pieceMarkerCoords D cert row.piece :=
    Finset.mem_biUnion.mpr ⟨row.q,row.occupied,Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr hi,rfl⟩⟩
  let target := markerIdx D cert row.piece (i.val * 2 ^ row.q) ⟨row.piece_mem,hc⟩
  have ht : paperOwnerMarkerLabel (D := D) (cert := cert) target = (row.piece,(i.val : ℝ)*row.width) := by
    apply Prod.ext
    · simp only [paperOwnerMarkerLabel,target,markerIdx,List.getElem_idxOf]
    · change markerTime D cert target = (i.val : ℝ)*row.width
      rw [markerTime_markerIdx,row.width_eq,gridVal,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring
  have he : equiv row.ids[i.val] = target :=
    paperOwnerMarkerLabel_injective ((hlabels _).trans ((row.labels_correct i).trans ht.symm))
  rw [he]
  simp only [target,markerIdx,List.getElem_idxOf]

noncomputable def readRetainedOwnerWidthCalendar
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hrow : row ∈ markers.calendars)
    (plan : PieceCalendarPlan (D := D) (cert := cert))
    (hvalid : SharedPieceCalendarValid markers.times plan row)
    (level : WidthCalendarRecord D cert) (hlevel : level ∈ plan.levels)
    (entry : SharedWidthCalendar) (hentry : entry ∈ row.calendars)
    (hentryValid : SharedCalendarEntryValid markers.times (level.width,level.count) entry) :
    Comp (RetainedOwnerWidthCalendar markers) := by
  let metadata := Comp.emitN .arrayRead 4 (row.piece,level.q,entry.width,entry.count)
  have hpiece : row.piece = level.piece := hvalid.piece.trans (plan.level_piece level hlevel).symm
  have hbound : ∀ id ∈ entry.ids, id < markers.size := by
    intro id hid
    obtain ⟨node,hnode,hid⟩ := List.mem_map.mp (markers.widths_internal row hrow entry hentry hid)
    obtain ⟨hb,_⟩ := markers.calendars_labels row hrow node hnode
    exact hid ▸ hb
  let packed := packOwnerMarkerIDs entry.ids hbound
  have hlength : entry.ids.length = entry.count + 1 := by
    have h := hentryValid.2.2.length_eq
    rw [buildUniformCalendarPoints_val,List.length_ofFn] at h
    exact h.trans (congrArg (fun n : ℕ => n+1) hentryValid.2.1.symm)
  let output : RetainedOwnerWidthCalendar markers :=
    { piece := metadata.val.1
      piece_mem := by change row.piece ∈ graphPieceReps D cert;rw [hpiece];exact level.piece_mem
      q := metadata.val.2.1
      occupied := by change level.q ∈ occupiedWidths D cert row.piece;rw [hpiece];exact level.occupied
      width := metadata.val.2.2.1
      width_eq := by change entry.width = gridVal D cert row.piece level.q;rw [hentryValid.1,level.width_eq,hpiece]
      count := metadata.val.2.2.2
      count_eq := by change entry.count = cellCount D cert row.piece level.q;rw [hentryValid.2.1,level.count_eq,hpiece]
      ids := packed.val
      ids_size := (packOwnerMarkerIDs_size entry.ids hbound).trans hlength
      labels_correct := by
        intro i
        have hi : i.val < entry.ids.length := by rw [← packOwnerMarkerIDs_size entry.ids hbound];exact i.isLt
        have ht : i.val < (buildUniformCalendarPoints level.width (level.count+1)).val.length := by
          rw [← hentryValid.2.2.length_eq]
          exact hi
        have hclock := hentryValid.2.2.get hi ht
        have hclock' : CalendarReads markers.times entry.ids[i.val] ((i.val : ℝ) * level.width) := by
          simpa only [List.get_eq_getElem,buildUniformCalendarPoints_val,List.getElem_ofFn] using hclock
        obtain ⟨node,hnode,hid⟩ := List.mem_map.mp
          (markers.widths_internal row hrow entry hentry (List.getElem_mem hi))
        obtain ⟨hb,hlabel⟩ := markers.calendars_labels row hrow node hnode
        have hnTime : node.1 = (i.val : ℝ) * level.width := by
          apply (hvalid.valid node hnode).unique
          simpa only [hid] using hclock'
        have hfin : packed.val[i.val] = (⟨node.2,hb⟩ : Fin markers.size) := by
          apply Fin.ext
          exact (packOwnerMarkerIDs_at entry.ids hbound i).trans hid.symm
        change markers.labels packed.val[i.val] = (row.piece,(i.val : ℝ) * entry.width)
        rw [hfin,hlabel,hnTime,hentryValid.1] }
  exact {val := output,trace := metadata.trace ++ packed.trace}

theorem readRetainedOwnerWidthCalendar_cost
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hrow : row ∈ markers.calendars)
    (plan : PieceCalendarPlan (D := D) (cert := cert))
    (hvalid : SharedPieceCalendarValid markers.times plan row)
    (level : WidthCalendarRecord D cert) (hlevel : level ∈ plan.levels)
    (entry : SharedWidthCalendar) (hentry : entry ∈ row.calendars)
    (hentryValid : SharedCalendarEntryValid markers.times (level.width,level.count) entry) :
    (readRetainedOwnerWidthCalendar markers row hrow plan hvalid level hlevel entry hentry hentryValid).cost ≤
      18*entry.ids.length+21 := by
  have hbound : ∀ id ∈ entry.ids, id < markers.size :=by
    intro id hid
    obtain ⟨node,hnode,hid⟩:=List.mem_map.mp (markers.widths_internal row hrow entry hentry hid)
    obtain ⟨hb,_⟩:=markers.calendars_labels row hrow node hnode
    exact hid ▸hb
  have bound:=packOwnerMarkerIDs_cost entry.ids hbound
  unfold readRetainedOwnerWidthCalendar
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change 4+(packOwnerMarkerIDs entry.ids hbound).cost≤_
  omega

end SSSP.Auxiliary
