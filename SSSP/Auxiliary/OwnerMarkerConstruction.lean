import SSSP.Auxiliary.PieceCalendarIdentifiers
import SSSP.Auxiliary.CalendarMarkerMembership
import SSSP.Auxiliary.Calendars
import SSSP.Primitives.ArrayScatter

/-!
# Physical marker arrays and their paper labels

Runtime markers carry an allocated small integer ID, a piece ID, and a real
time register. The potentially enormous integer coordinates of `pieceChain`
are used only in theorems identifying these arrays with the paper's graph;
the construction does not calculate or store such coordinates.
-/

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure StoredOwnerMarker (n : ℕ) where
  piece : Fin n
  time : ℝ
  id : ℕ

def storedOwnerMarkers (rows : List (SharedPieceCalendar (D := D) (cert := cert))) :
    List (StoredOwnerMarker (auxGraph D cert).n) :=
  rows.flatMap fun row => row.chain.map fun marker => ⟨row.piece, marker.1, marker.2⟩

/-- Copy the actual retained marker entries, with no search for a semantic
integer coordinate or a position in `allMarkersList`. -/
noncomputable def copyOwnerMarkerChain (piece : Fin (auxGraph D cert).n) :
    List CalendarMarker → List (StoredOwnerMarker (auxGraph D cert).n) →
      Comp (List (StoredOwnerMarker (auxGraph D cert).n))
  | [], tail => Comp.pure tail
  | node :: rest, tail =>
      Comp.bind (Comp.emitN .arrayRead 2 node) fun fields =>
      Comp.bind (copyOwnerMarkerChain piece rest tail) fun remaining =>
        Comp.emitN .arrayWrite 3 (⟨piece, fields.1, fields.2⟩ :: remaining)

theorem copyOwnerMarkerChain_val (piece : Fin (auxGraph D cert).n)
    (chain : List CalendarMarker) (tail : List (StoredOwnerMarker (auxGraph D cert).n)) :
    (copyOwnerMarkerChain (D := D) (cert := cert) piece chain tail).val =
      (chain.map fun node => (⟨piece,node.1,node.2⟩ : StoredOwnerMarker _)) ++ tail := by
  induction chain with
  | nil => rfl
  | cons node rest ih =>
      simp only [copyOwnerMarkerChain,Comp.bind_val',Comp.emitN_val,ih,List.map_cons,List.cons_append]

theorem copyOwnerMarkerChain_cost (piece : Fin (auxGraph D cert).n)
    (chain : List CalendarMarker) (tail : List (StoredOwnerMarker (auxGraph D cert).n)) :
    (copyOwnerMarkerChain (D := D) (cert := cert) piece chain tail).cost = 5 * chain.length := by
  induction chain with
  | nil => rfl
  | cons node rest ih =>
      simp only [copyOwnerMarkerChain,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,ih,List.length_cons]
      omega

noncomputable def copyOwnerMarkers :
    List (SharedPieceCalendar (D := D) (cert := cert)) →
      Comp (List (StoredOwnerMarker (auxGraph D cert).n))
  | [] => Comp.pure []
  | row :: rest =>
      Comp.bind (copyOwnerMarkers rest) fun tail => copyOwnerMarkerChain row.piece row.chain tail

theorem copyOwnerMarkers_val (rows : List (SharedPieceCalendar (D := D) (cert := cert))) :
    (copyOwnerMarkers rows).val = storedOwnerMarkers rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp only [copyOwnerMarkers,Comp.bind_val',copyOwnerMarkerChain_val,ih,storedOwnerMarkers,List.flatMap_cons]

theorem copyOwnerMarkers_cost (rows : List (SharedPieceCalendar (D := D) (cert := cert))) :
    (copyOwnerMarkers rows).cost = 5 * (storedOwnerMarkers rows).length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp only [copyOwnerMarkers,Comp.bind_cost',copyOwnerMarkerChain_cost,ih,storedOwnerMarkers,
        List.flatMap_cons,List.length_append,List.length_map]
      omega

theorem storedOwnerMarkers_ids (rows : List (SharedPieceCalendar (D := D) (cert := cert))) :
    (storedOwnerMarkers rows).map StoredOwnerMarker.id = sharedPieceIDs rows := by
  simp only [storedOwnerMarkers,sharedPieceIDs,List.map_flatMap,List.map_map,Function.comp_def]

theorem builtOwnerMarkers_ids_nodup (plans : List (PieceCalendarPlan (D := D) (cert := cert))) :
    ((copyOwnerMarkers (buildSharedPieceCalendars plans #[]).val.1).val.map StoredOwnerMarker.id).Nodup := by
  rw [copyOwnerMarkers_val,storedOwnerMarkers_ids]
  exact buildSharedPieceCalendars_ids_nodup plans #[]

theorem builtOwnerMarkers_ids_exact (plans : List (PieceCalendarPlan (D := D) (cert := cert))) :
    ((copyOwnerMarkers (buildSharedPieceCalendars plans #[]).val.1).val.map StoredOwnerMarker.id).toFinset =
      Finset.range (buildSharedPieceCalendars plans #[]).val.2.size := by
  rw [copyOwnerMarkers_val,storedOwnerMarkers_ids,buildSharedPieceCalendars_ids_exact]
  simp only [Array.size_empty,Nat.Ico_zero_eq_range]

/-- Membership in the generated physical chain, expressed using the bounded
per-width cell number. Powers of two appear only in its mathematical spec. -/
theorem planMarkerTimes_mem (plan : PieceCalendarPlan (D := D) (cert := cert))
    (store : Array ℝ) (time : ℝ) :
    time ∈ (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val.2.1.map Prod.fst ↔
      ∃ q ∈ occupiedWidths D cert plan.piece, ∃ j : ℕ,
        j ≤ cellCount D cert plan.piece q ∧ time = (j : ℝ) * gridVal D cert plan.piece q := by
  rw [buildSharedWidthCalendars_times_mem]
  simp only [List.map_nil,List.not_mem_nil,false_or,readWidthCalendarLevels_val]
  constructor
  · rintro ⟨level,hlevel,htime⟩
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hlevel
    rw [buildUniformCalendarPoints_val] at htime
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp htime
    have hp := plan.level_piece row hrow
    refine ⟨row.q,?_,j.val,?_,?_⟩
    · simpa only [hp] using row.occupied
    · have hb := j.isLt
      have hc : row.count = cellCount D cert plan.piece row.q := by rw [row.count_eq,hp]
      omega
    · rw [← hj,row.width_eq,hp]
  · rintro ⟨q,hq,j,hj,ht⟩
    obtain ⟨row,hrow,heq⟩ := (plan.complete q).mp hq
    have hp := plan.level_piece row hrow
    refine ⟨(row.width,row.count),List.mem_map.mpr ⟨row,hrow,rfl⟩,?_⟩
    rw [buildUniformCalendarPoints_val]
    apply List.mem_ofFn.mpr
    have hb : j < row.count + 1 := by rw [row.count_eq,hp,heq];omega
    refine ⟨⟨j,hb⟩,?_⟩
    simpa only [row.width_eq,hp,heq] using ht.symm

theorem pieceMarkerTime_mem_iff (piece : Fin (auxGraph D cert).n) (time : ℝ) :
    (∃ q ∈ occupiedWidths D cert piece, ∃ j : ℕ,
      j ≤ cellCount D cert piece q ∧ time = (j : ℝ) * gridVal D cert piece q) ↔
    ∃ coordinate ∈ pieceMarkerCoords D cert piece,
      time = (coordinate : ℝ) * gridOrigin D cert piece := by
  constructor
  · rintro ⟨q,hq,j,hj,ht⟩
    refine ⟨j * 2 ^ q,Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr
      ⟨j,Finset.mem_range.mpr (by omega),rfl⟩⟩,?_⟩
    rw [ht,gridVal,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rintro ⟨coordinate,hc,ht⟩
    obtain ⟨q,hq,hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    refine ⟨q,hq,j,by have := Finset.mem_range.mp hj;omega,?_⟩
    rw [ht,gridVal,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

theorem planMarkerTimes_paper (plan : PieceCalendarPlan (D := D) (cert := cert))
    (store : Array ℝ) (time : ℝ) :
    time ∈ (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val.2.1.map Prod.fst ↔
      ∃ coordinate ∈ pieceMarkerCoords D cert plan.piece,
        time = (coordinate : ℝ) * gridOrigin D cert plan.piece := by
  exact (planMarkerTimes_mem plan store time).trans (pieceMarkerTime_mem_iff plan.piece time)

def ownerMarkerLabel (marker : StoredOwnerMarker (auxGraph D cert).n) :
    Fin (auxGraph D cert).n × ℝ := (marker.piece,marker.time)

theorem buildSharedPieceCalendars_pieces
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    ((buildSharedPieceCalendars plans store).val.1.map SharedPieceCalendar.piece) =
      plans.map PieceCalendarPlan.piece := by
  induction plans generalizing store with
  | nil => rfl
  | cons plan rest ih =>
      simp only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val,List.map_cons,ih]

theorem storedOwnerMarkers_labels_mem
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ)
    (piece : Fin (auxGraph D cert).n) (time : ℝ) :
    (piece,time) ∈ (storedOwnerMarkers (buildSharedPieceCalendars plans store).val.1).map ownerMarkerLabel ↔
      ∃ plan ∈ plans, plan.piece = piece ∧
        ∃ coordinate ∈ pieceMarkerCoords D cert piece,
          time = (coordinate : ℝ) * gridOrigin D cert piece := by
  induction plans generalizing store with
  | nil => simp [buildSharedPieceCalendars,storedOwnerMarkers]
  | cons plan rest ih =>
      let merged := (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val
      have hhead := planMarkerTimes_paper plan store time
      have hrest := ih merged.2.2
      simp only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val,
        storedOwnerMarkers,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,
        List.mem_append,List.mem_map,List.mem_cons,exists_eq_or_imp]
      constructor
      · rintro (⟨marker,hm,heq⟩ | htail)
        · have hp : plan.piece = piece := congrArg Prod.fst heq
          have ht : marker.1 = time := congrArg Prod.snd heq
          refine Or.inl ⟨hp,?_⟩
          rw [← hp]
          apply hhead.mp
          exact List.mem_map.mpr ⟨marker,hm,ht⟩
        · exact Or.inr (hrest.mp (List.mem_map.mpr htail))
      · rintro (⟨hp,hc⟩ | htail)
        · apply Or.inl
          rw [← hp] at hc
          obtain ⟨marker,hm,ht⟩ := List.mem_map.mp (hhead.mpr hc)
          exact ⟨marker,hm,Prod.ext hp ht⟩
        · exact Or.inr (List.mem_map.mp (hrest.mpr htail))

theorem builtOwnerMarkers_labels_nodup
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup) (store : Array ℝ) :
    ((storedOwnerMarkers (buildSharedPieceCalendars plans store).val.1).map ownerMarkerLabel).Nodup := by
  let rows := (buildSharedPieceCalendars plans store).val.1
  have hpieces : (rows.map SharedPieceCalendar.piece).Nodup := by
    rw [buildSharedPieceCalendars_pieces]
    exact hp
  have hv := buildSharedPieceCalendars_valid_rows plans store
  simp only [storedOwnerMarkers,List.map_flatMap,List.map_map,Function.comp_def,ownerMarkerLabel]
  rw [List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro row hr
    obtain ⟨plan,hplan,valid⟩ := hv row hr
    have hn : (row.chain.map Prod.fst).Nodup :=
      List.nodup_iff_pairwise_ne.mpr (valid.sorted.imp (fun h => ne_of_lt h))
    have hm := hn.map (f := fun time => (row.piece,time)) (fun _ _ h => congrArg Prod.snd h)
    simpa only [List.map_map,Function.comp_def] using hm
  · have hpair := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hpieces)
    apply hpair.imp
    intro left right hne
    apply List.disjoint_left.mpr
    intro label hl hr
    obtain ⟨a,ha,heqa⟩ := List.mem_map.mp hl
    obtain ⟨c,hc,heqc⟩ := List.mem_map.mp hr
    exact hne (congrArg Prod.fst (heqa.trans heqc.symm))

/-- The canonical graph's labels are mathematical specifications, not addresses
calculated by converting a real timestamp to an integer. -/
noncomputable def paperOwnerMarkerLabel (i : Fin (markerDAG D cert).k) :
    Fin (auxGraph D cert).n × ℝ :=
  ((allMarkersList D cert)[i.val].1,markerTime D cert i)

theorem paperOwnerMarkerLabel_injective :
    Function.Injective (paperOwnerMarkerLabel (D := D) (cert := cert)) := by
  intro i j heq
  change Fin (allMarkersList D cert).length at i
  change Fin (allMarkersList D cert).length at j
  have hp := congrArg Prod.fst heq
  have ht := congrArg Prod.snd heq
  change (allMarkersList D cert)[i.val].1 = (allMarkersList D cert)[j.val].1 at hp
  change markerTime D cert i = markerTime D cert j at ht
  have hm := (mem_allMarkersList_iff D cert _ _).mp (List.getElem_mem i.isLt)
  have hn : (allMarkersList D cert)[i.val].1 ≠ auxRoot D cert :=
    (mem_nonRootVerts_iff D cert _).mp (graphPieceReps_subset_nonRoot D cert hm.1)
  have ho := gridOrigin_pos D cert hn
  dsimp only [markerTime] at ht
  rw [← hp] at ht
  have hc : (allMarkersList D cert)[i.val].2 = (allMarkersList D cert)[j.val].2 := by
    exact_mod_cast (mul_right_cancel₀ (ne_of_gt ho) ht)
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff (allMarkersList_nodup D cert)).mp (Prod.ext hp hc)

theorem paperOwnerMarkerLabel_mem (piece : Fin (auxGraph D cert).n) (time : ℝ) :
    (∃ i, paperOwnerMarkerLabel (D := D) (cert := cert) i = (piece,time)) ↔
      piece ∈ graphPieceReps D cert ∧ ∃ coordinate ∈ pieceMarkerCoords D cert piece,
        time = (coordinate : ℝ) * gridOrigin D cert piece := by
  constructor
  · rintro ⟨i,hi⟩
    have hp := congrArg Prod.fst hi
    have ht := congrArg Prod.snd hi
    change (allMarkersList D cert)[i.val].1 = piece at hp
    change markerTime D cert i = time at ht
    have hm := (mem_allMarkersList_iff D cert _ _).mp (List.getElem_mem i.isLt)
    refine ⟨hp ▸ hm.1,(allMarkersList D cert)[i.val].2,hp ▸ hm.2,?_⟩
    rw [← ht]
    dsimp only [markerTime]
    rw [hp]
  · rintro ⟨hp,coordinate,hc,ht⟩
    refine ⟨markerIdx D cert piece coordinate ⟨hp,hc⟩,?_⟩
    apply Prod.ext
    · simp only [paperOwnerMarkerLabel,markerIdx,List.getElem_idxOf]
    · change markerTime D cert (markerIdx D cert piece coordinate ⟨hp,hc⟩) = time
      exact (markerTime_markerIdx D cert piece coordinate ⟨hp,hc⟩).trans ht.symm

/-- A general finite relabeling lemma. Label matching is proof data; it does
not introduce an operation which extracts an address from a real register. -/
theorem finiteLabelEquivalence {ι κ α : Type} (left : ι → α) (right : κ → α)
    (hl : Function.Injective left) (hr : Function.Injective right)
    (hcover : ∀ label, (∃ i, left i = label) ↔ ∃ j, right j = label) :
    ∃ e : ι ≃ κ, ∀ i, right (e i) = left i := by
  classical
  have hex : ∀ i, ∃ j, right j = left i := fun i => (hcover (left i)).mp ⟨i,rfl⟩
  let f : ι → κ := fun i => (hex i).choose
  have hf : ∀ i, right (f i) = left i := fun i => (hex i).choose_spec
  have hinj : Function.Injective f := fun i j hij => hl ((hf i).symm.trans
    ((congrArg right hij).trans (hf j)))
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := (hcover (right j)).mpr ⟨j,rfl⟩
    exact ⟨i,hr ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,hf⟩

theorem builtOwnerMarkers_paper_equivalence
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup)
    (hcomplete : ∀ piece, piece ∈ plans.map PieceCalendarPlan.piece ↔ piece ∈ graphPieceReps D cert) :
    let nodes := (copyOwnerMarkers (buildSharedPieceCalendars plans #[]).val.1).val
    ∃ e : Fin nodes.length ≃ Fin (markerDAG D cert).k,
      ∀ i, paperOwnerMarkerLabel (D := D) (cert := cert) (e i) = ownerMarkerLabel nodes[i.val] := by
  classical
  let nodes := (copyOwnerMarkers (buildSharedPieceCalendars plans #[]).val.1).val
  have hnodup : (nodes.map ownerMarkerLabel).Nodup := by
    dsimp only [nodes]
    rw [copyOwnerMarkers_val]
    exact builtOwnerMarkers_labels_nodup plans hp #[]
  apply finiteLabelEquivalence (fun i : Fin nodes.length => ownerMarkerLabel nodes[i.val])
    (paperOwnerMarkerLabel (D := D) (cert := cert))
  · intro i j he
    apply Fin.ext
    have he' : (nodes.map ownerMarkerLabel)[i.val] = (nodes.map ownerMarkerLabel)[j.val] := by
      simpa only [List.getElem_map] using he
    exact (List.Nodup.getElem_inj_iff hnodup).mp he'
  · exact paperOwnerMarkerLabel_injective
  · rintro ⟨piece,time⟩
    rw [paperOwnerMarkerLabel_mem]
    have hmem : (∃ i : Fin nodes.length, ownerMarkerLabel nodes[i.val] = (piece,time)) ↔
        (piece,time) ∈ nodes.map ownerMarkerLabel := by
      constructor
      · rintro ⟨i,hi⟩
        exact List.mem_map.mpr ⟨nodes[i.val],List.getElem_mem i.isLt,hi⟩
      · intro hm
        obtain ⟨node,hnode,he⟩ := List.mem_map.mp hm
        obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hnode
        exact ⟨⟨i,hi⟩,hei ▸ he⟩
    rw [hmem]
    change (piece,time) ∈ ((copyOwnerMarkers (buildSharedPieceCalendars plans #[]).val.1).val.map ownerMarkerLabel) ↔ _
    rw [copyOwnerMarkers_val,storedOwnerMarkers_labels_mem]
    constructor
    · rintro ⟨plan,hplan,hpiece,hcoord⟩
      exact ⟨(hcomplete piece).mp (List.mem_map.mpr ⟨plan,hplan,hpiece⟩),hcoord⟩
    · rintro ⟨hpiece,hcoord⟩
      obtain ⟨plan,hplan,hp⟩ := List.mem_map.mp ((hcomplete piece).mpr hpiece)
      exact ⟨plan,hplan,hp,hcoord⟩

theorem storedMarkerID_bijective {n size : ℕ} (nodes : List (StoredOwnerMarker n))
    (hbound : ∀ node ∈ nodes, node.id < size)
    (hn : (nodes.map StoredOwnerMarker.id).Nodup)
    (he : (nodes.map StoredOwnerMarker.id).toFinset = Finset.range size) :
    Function.Bijective (fun i : Fin nodes.length =>
      (⟨nodes[i.val].id,hbound _ (List.getElem_mem i.isLt)⟩ : Fin size)) := by
  constructor
  · intro i j hij
    apply Fin.ext
    have hid := congrArg Fin.val hij
    have hmap : (nodes.map StoredOwnerMarker.id)[i.val] =
        (nodes.map StoredOwnerMarker.id)[j.val] := by
      rw [List.getElem_map,List.getElem_map]
      exact hid
    exact (List.Nodup.getElem_inj_iff hn).mp hmap
  · intro id
    have hm : id.val ∈ (nodes.map StoredOwnerMarker.id).toFinset := by
      rw [he]
      exact Finset.mem_range.mpr id.isLt
    obtain ⟨node,hnode,hid⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hnode
    refine ⟨⟨i,hi⟩,?_⟩
    apply Fin.ext
    change nodes[i].id = id.val
    rw [hei,hid]

/-- Small runtime IDs index these arrays directly. The semantic bijection is
only a representation certificate; executable lookups read `labels`. -/
structure OwnerMarkerArrays where
  size : ℕ
  plans : List (PieceCalendarPlan (D := D) (cert := cert))
  calendars : List (SharedPieceCalendar (D := D) (cert := cert))
  times : Array ℝ
  times_size : times.size = size
  calendars_valid : List.Forall₂ (SharedPieceCalendarValid times) plans calendars
  widths_internal : ∀ row ∈ calendars, ∀ entry ∈ row.calendars, entry.ids ⊆ row.chain.map Prod.snd
  labels : Fin size → Fin (auxGraph D cert).n × ℝ
  calendars_labels : ∀ row ∈ calendars, ∀ node ∈ row.chain,
    ∃ h : node.2 < size, labels ⟨node.2,h⟩ = (row.piece,node.1)
  represents : ∃ e : Fin size ≃ Fin (markerDAG D cert).k,
    ∀ i, paperOwnerMarkerLabel (D := D) (cert := cert) (e i) = labels i

noncomputable def scatterOwnerMarkerLabels {n size : ℕ} (key : Fin n ≃ Fin size)
    (values : Fin n → Fin (auxGraph D cert).n × ℝ) :
    Comp (Fin size → Fin (auxGraph D cert).n × ℝ) :=
  Comp.bind (Comp.emitN .arrayWrite size (fun _ => (auxRoot D cert,0))) fun initial =>
    scatterArray key values (List.finRange n) initial

theorem scatterOwnerMarkerLabels_cost {n size : ℕ} (key : Fin n ≃ Fin size)
    (values : Fin n → Fin (auxGraph D cert).n × ℝ) :
    (scatterOwnerMarkerLabels key values).cost = size + 3 * n := by
  simp only [scatterOwnerMarkerLabels,Comp.bind_cost',Comp.emitN_cost,scatterArray_cost,List.length_finRange]

theorem scatterOwnerMarkerLabels_val {n size : ℕ} (key : Fin n ≃ Fin size)
    (values : Fin n → Fin (auxGraph D cert).n × ℝ) (i : Fin n) :
    (scatterOwnerMarkerLabels key values).val (key i) = values i :=
  scatterArray_member key values (List.finRange n) (fun _ => (auxRoot D cert,0))
    (List.nodup_finRange _) key.injective i (List.mem_finRange i)

noncomputable def buildOwnerMarkerArrays
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup)
    (hcomplete : ∀ piece, piece ∈ plans.map PieceCalendarPlan.piece ↔ piece ∈ graphPieceReps D cert) :
    Comp (OwnerMarkerArrays (D := D) (cert := cert)) := by
  classical
  let calendarRun := buildSharedPieceCalendars plans #[]
  let nodeRun := copyOwnerMarkers calendarRun.val.1
  let nodes := nodeRun.val
  let size := calendarRun.val.2.size
  have hbound : ∀ node ∈ nodes, node.id < size := by
    intro node hn
    have hid : node.id ∈ sharedPieceIDs calendarRun.val.1 := by
      rw [← storedOwnerMarkers_ids,← copyOwnerMarkers_val]
      exact List.mem_map.mpr ⟨node,hn,rfl⟩
    exact (buildSharedPieceCalendars_ids_bounds plans #[] node.id hid).2
  have hnd : (nodes.map StoredOwnerMarker.id).Nodup := builtOwnerMarkers_ids_nodup plans
  have he : (nodes.map StoredOwnerMarker.id).toFinset = Finset.range size := builtOwnerMarkers_ids_exact plans
  let idEquiv : Fin nodes.length ≃ Fin size := Equiv.ofBijective _ (storedMarkerID_bijective nodes hbound hnd he)
  let store := scatterOwnerMarkerLabels idEquiv (fun i : Fin nodes.length => ownerMarkerLabel nodes[i.val])
  have hstore : ∀ i : Fin nodes.length, store.val (idEquiv i) = ownerMarkerLabel nodes[i.val] := by
    intro i
    exact scatterOwnerMarkerLabels_val idEquiv _ i
  let paperEquiv := (builtOwnerMarkers_paper_equivalence plans hp hcomplete).choose
  have hpaper := (builtOwnerMarkers_paper_equivalence plans hp hcomplete).choose_spec
  let output : OwnerMarkerArrays (D := D) (cert := cert) :=
    { size := size
      plans := plans
      calendars := calendarRun.val.1
      times := calendarRun.val.2
      times_size := rfl
      calendars_valid := buildSharedPieceCalendars_correct plans #[]
      widths_internal := buildSharedPieceCalendars_width_ids_internal plans #[]
      labels := store.val
      calendars_labels := by
        intro row hrow node hnode
        let entry : StoredOwnerMarker (auxGraph D cert).n := ⟨row.piece,node.1,node.2⟩
        have hentry : entry ∈ nodes := by
          dsimp only [nodes,nodeRun]
          rw [copyOwnerMarkers_val]
          exact List.mem_flatMap.mpr ⟨row,hrow,List.mem_map.mpr ⟨node,hnode,rfl⟩⟩
        have hentryBound := hbound entry hentry
        obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hentry
        refine ⟨hentryBound,?_⟩
        have hid : idEquiv ⟨i,hi⟩ = (⟨node.2,hentryBound⟩ : Fin size) := by
          apply Fin.ext
          change nodes[i].id = node.2
          rw [hei]
        have hs := hstore ⟨i,hi⟩
        rw [hid] at hs
        exact hs.trans (congrArg ownerMarkerLabel hei)
      represents := by
        refine ⟨idEquiv.symm.trans paperEquiv,?_⟩
        intro i
        change paperOwnerMarkerLabel (paperEquiv (idEquiv.symm i)) = store.val i
        rw [hpaper]
        exact (hstore (idEquiv.symm i)).symm.trans (congrArg store.val (idEquiv.apply_symm_apply i)) }
  exact {val := output,trace := calendarRun.trace ++ nodeRun.trace ++ store.trace}

@[simp] theorem buildOwnerMarkerArrays_plans
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup)
    (hcomplete : ∀ piece, piece ∈ plans.map PieceCalendarPlan.piece ↔ piece ∈ graphPieceReps D cert) :
    (buildOwnerMarkerArrays plans hp hcomplete).val.plans = plans := rfl

@[simp] theorem buildOwnerMarkerArrays_calendars
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup)
    (hcomplete : ∀ piece, piece ∈ plans.map PieceCalendarPlan.piece ↔ piece ∈ graphPieceReps D cert) :
    (buildOwnerMarkerArrays plans hp hcomplete).val.calendars =
      (buildSharedPieceCalendars plans #[]).val.1 := rfl

theorem buildOwnerMarkerArrays_cost
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hp : (plans.map PieceCalendarPlan.piece).Nodup)
    (hcomplete : ∀ piece, piece ∈ plans.map PieceCalendarPlan.piece ↔ piece ∈ graphPieceReps D cert) :
    (buildOwnerMarkerArrays plans hp hcomplete).cost ≤
      36 * (plans.map pieceCalendarWork).sum + 8 * plans.length +
        9 * (sharedPieceIDs (buildSharedPieceCalendars plans #[]).val.1).length := by
  have hc := buildSharedPieceCalendars_cost plans #[]
  have hb := buildSharedPieceCalendars_size_balance plans #[]
  have hnodes : (storedOwnerMarkers (buildSharedPieceCalendars plans #[]).val.1).length =
      (sharedPieceIDs (buildSharedPieceCalendars plans #[]).val.1).length := by
    rw [← storedOwnerMarkers_ids,List.length_map]
  simp only [Array.size_empty,Nat.zero_add] at hb
  unfold buildOwnerMarkerArrays
  simp only [Comp.cost,List.length_append]
  change (buildSharedPieceCalendars plans #[]).cost +
    (copyOwnerMarkers (buildSharedPieceCalendars plans #[]).val.1).cost +
    (scatterOwnerMarkerLabels _ _).cost ≤ _
  rw [scatterOwnerMarkerLabels_cost,copyOwnerMarkers_cost]
  simp only [copyOwnerMarkers_val,hnodes]
  omega

end SSSP.Auxiliary
