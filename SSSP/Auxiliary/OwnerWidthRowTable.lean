import SSSP.Auxiliary.OwnerWidthRows

/-! Copy the width-row headers and retain the shared ID arrays returned by the
calendar construction. The recursion follows the returned piece and width
lists, rather than enumerating the semantic occupied-width set. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (markers : OwnerMarkerArrays (D := D) (cert := cert))

noncomputable def readOwnerPieceWidthRows
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hrow : row ∈ markers.calendars)
    (plan : PieceCalendarPlan (D := D) (cert := cert))
    (hvalid : SharedPieceCalendarValid markers.times plan row) :
    (levels : List (WidthCalendarRecord D cert)) → (entries : List SharedWidthCalendar) →
    (∀ l ∈ levels, l ∈ plan.levels) → (∀ e ∈ entries, e ∈ row.calendars) →
    List.Forall₂ (fun l e => SharedCalendarEntryValid markers.times (l.width,l.count) e) levels entries →
    Comp (List (RetainedOwnerWidthCalendar markers))
  | [], [], _, _, _ => Comp.pure []
  | l::ls, e::es, hl, he, hv =>
    Comp.bind (readRetainedOwnerWidthCalendar markers row hrow plan hvalid l
      (hl l (List.mem_cons_self ..)) e (he e (List.mem_cons_self ..)) (List.forall₂_cons.mp hv).1) fun first =>
    Comp.bind (readOwnerPieceWidthRows row hrow plan hvalid ls es
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x hx => he x (List.mem_cons_of_mem _ hx)) (List.forall₂_cons.mp hv).2) fun rest =>
      Comp.emit .arrayWrite (first::rest)
  | [], _::_, _, _, hv => False.elim (by cases hv)
  | _::_, [], _, _, hv => False.elim (by cases hv)

theorem readOwnerPieceWidthRows_keys
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hrow : row ∈ markers.calendars)
    (plan : PieceCalendarPlan (D := D) (cert := cert))
    (hvalid : SharedPieceCalendarValid markers.times plan row)
    (levels : List (WidthCalendarRecord D cert)) (entries : List SharedWidthCalendar)
    (hl : ∀ l ∈ levels, l ∈ plan.levels) (he : ∀ e ∈ entries, e ∈ row.calendars)
    (hv : List.Forall₂ (fun l e => SharedCalendarEntryValid markers.times (l.width,l.count) e) levels entries) :
    ((readOwnerPieceWidthRows markers row hrow plan hvalid levels entries hl he hv).val.map
      (fun r => (r.piece,r.q))) = levels.map (fun l => (row.piece,l.q)) := by
  induction levels generalizing entries with
  | nil => cases entries with
    | nil => rfl
    | cons e es => cases hv
  | cons l ls ih => cases entries with
    | nil => cases hv
    | cons e es =>
      simp only [readOwnerPieceWidthRows,Comp.bind_val',Comp.emit_val,List.map_cons]
      rw [ih]
      rfl

theorem readOwnerPieceWidthRows_cost
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hrow : row ∈ markers.calendars)
    (plan : PieceCalendarPlan (D := D) (cert := cert))
    (hvalid : SharedPieceCalendarValid markers.times plan row)
    (levels : List (WidthCalendarRecord D cert)) (entries : List SharedWidthCalendar)
    (hl : ∀ l ∈ levels, l ∈ plan.levels) (he : ∀ e ∈ entries, e ∈ row.calendars)
    (hv : List.Forall₂ (fun l e => SharedCalendarEntryValid markers.times (l.width,l.count) e) levels entries) :
    (readOwnerPieceWidthRows markers row hrow plan hvalid levels entries hl he hv).cost ≤
      22*levels.length + 18*(entries.map (fun e => e.ids.length)).sum := by
  induction levels generalizing entries with
  | nil => cases entries with
    | nil => rfl
    | cons e es => cases hv
  | cons l ls ih => cases entries with
    | nil => cases hv
    | cons e es =>
      have headBound:=readRetainedOwnerWidthCalendar_cost markers row hrow plan hvalid l
        (hl l (List.mem_cons_self ..)) e (he e (List.mem_cons_self ..)) (List.forall₂_cons.mp hv).1
      have tailBound:=ih es (fun x hx=>hl x (List.mem_cons_of_mem _ hx))
        (fun x hx=>he x (List.mem_cons_of_mem _ hx)) (List.forall₂_cons.mp hv).2
      simp only [readOwnerPieceWidthRows,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,
        List.length_cons,List.map_cons,List.sum_cons]
      omega

def appendOwnerRowLists {α : Type} : List α → List α → Comp (List α)
  | [], ys => Comp.pure ys
  | x::xs, ys => Comp.bind (Comp.emit .arrayRead x) fun first =>
      Comp.bind (appendOwnerRowLists xs ys) fun tail =>
        Comp.emit .arrayWrite (first::tail)

theorem appendOwnerRowLists_val {α : Type} (xs ys : List α) :
    (appendOwnerRowLists xs ys).val = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [appendOwnerRowLists,Comp.bind_val',Comp.emit_val,ih,List.cons_append]

theorem appendOwnerRowLists_cost {α : Type} (xs ys : List α) :
    (appendOwnerRowLists xs ys).cost = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [appendOwnerRowLists,Comp.bind_cost',Comp.emit_cost,ih,List.length_cons]
    omega

theorem ownerWidthEntryLengths
    (levels : List (WidthCalendarRecord D cert)) (entries : List SharedWidthCalendar)
    (hv : List.Forall₂ (fun l e => SharedCalendarEntryValid markers.times (l.width,l.count) e) levels entries) :
    (entries.map (fun e => e.ids.length)).sum = (levels.map (fun l => l.count+1)).sum := by
  induction hv with
  | nil => rfl
  | @cons l e ls es h ht ih =>
    have hn : e.ids.length = l.count+1 := by
      simpa only [buildUniformCalendarPoints_val,List.length_ofFn] using h.2.2.length_eq
    simp only [List.map_cons,List.sum_cons,hn,ih]

noncomputable def readOwnerWidthRowsAux :
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) →
    (rows : List (SharedPieceCalendar (D := D) (cert := cert))) →
    (∀ row ∈ rows, row ∈ markers.calendars) →
    List.Forall₂ (SharedPieceCalendarValid markers.times) plans rows →
    Comp (List (RetainedOwnerWidthCalendar markers))
  | [], [], _, _ => Comp.pure []
  | plan::plans, row::rows, hr, hv =>
    Comp.bind (readOwnerPieceWidthRows markers row (hr row (List.mem_cons_self ..)) plan
      (List.forall₂_cons.mp hv).1 plan.levels row.calendars (fun _ h => h) (fun _ h => h)
      (List.forall₂_map_left_iff.mp (List.forall₂_cons.mp hv).1.calendars)) fun first =>
    Comp.bind (readOwnerWidthRowsAux plans rows
      (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (List.forall₂_cons.mp hv).2) fun rest =>
      appendOwnerRowLists first rest
  | [], _::_, _, hv => False.elim (by cases hv)
  | _::_, [], _, hv => False.elim (by cases hv)

theorem readOwnerWidthRowsAux_keys
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (rows : List (SharedPieceCalendar (D := D) (cert := cert)))
    (hr : ∀ row ∈ rows, row ∈ markers.calendars)
    (hv : List.Forall₂ (SharedPieceCalendarValid markers.times) plans rows) :
    ((readOwnerWidthRowsAux markers plans rows hr hv).val.map (fun r => (r.piece,r.q))) =
      plans.flatMap (fun p => p.levels.map (fun l => (p.piece,l.q))) := by
  induction plans generalizing rows with
  | nil => cases rows with
    | nil => rfl
    | cons r rs => cases hv
  | cons p ps ih => cases rows with
    | nil => cases hv
    | cons r rs =>
      simp only [readOwnerWidthRowsAux,Comp.bind_val',appendOwnerRowLists_val,List.map_append,
        readOwnerPieceWidthRows_keys,ih,List.flatMap_cons]
      rw [(List.forall₂_cons.mp hv).1.piece]

theorem readOwnerWidthRowsAux_cost
    (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (rows : List (SharedPieceCalendar (D := D) (cert := cert)))
    (hr : ∀ row ∈ rows, row ∈ markers.calendars)
    (hv : List.Forall₂ (SharedPieceCalendarValid markers.times) plans rows) :
    (readOwnerWidthRowsAux markers plans rows hr hv).cost ≤
      42*(plans.map pieceCalendarWork).sum := by
  induction plans generalizing rows with
  | nil => cases rows with
    | nil => exact Nat.le_refl 0
    | cons r rs => cases hv
  | cons p ps ih => cases rows with
    | nil => cases hv
    | cons r rs =>
      have he := List.forall₂_map_left_iff.mp (List.forall₂_cons.mp hv).1.calendars
      have hn := ownerWidthEntryLengths markers p.levels r.calendars he
      have hk := congrArg List.length (readOwnerPieceWidthRows_keys markers r
        (hr r (List.mem_cons_self ..)) p (List.forall₂_cons.mp hv).1 p.levels r.calendars
        (fun _ h => h) (fun _ h => h) he)
      simp only [List.length_map] at hk
      have ht := ih rs (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (List.forall₂_cons.mp hv).2
      have hl := pieceCalendarWork_ge_length p
      have firstBound:=readOwnerPieceWidthRows_cost markers r (hr r (List.mem_cons_self ..)) p
        (List.forall₂_cons.mp hv).1 p.levels r.calendars (fun _ h=>h) (fun _ h=>h) he
      rw [hn] at firstBound
      change (readOwnerPieceWidthRows markers r (hr r (List.mem_cons_self ..)) p
        (List.forall₂_cons.mp hv).1 p.levels r.calendars (fun _ h=>h) (fun _ h=>h) he).cost≤
          22*p.levels.length+18*pieceCalendarWork p at firstBound
      simp only [readOwnerWidthRowsAux,Comp.bind_cost',Comp.bind_val',appendOwnerRowLists_cost,
        List.map_cons,List.sum_cons]
      rw [hk]

      omega

noncomputable def readOwnerWidthCalendarRows : Comp (Array (RetainedOwnerWidthCalendar markers)) :=
  Comp.bind (readOwnerWidthRowsAux markers markers.plans markers.calendars (fun _ h => h)
    markers.calendars_valid) fun rows =>
      Comp.emitN .arrayWrite rows.length rows.toArray

theorem readOwnerWidthCalendarRows_keys :
    (readOwnerWidthCalendarRows markers).val.toList.map (fun r => (r.piece,r.q)) =
      markers.plans.flatMap (fun p => p.levels.map (fun l => (p.piece,l.q))) := by
  simp only [readOwnerWidthCalendarRows,Comp.bind_val',Comp.emitN_val,List.toList_toArray]
  exact readOwnerWidthRowsAux_keys markers _ _ _ _

theorem readOwnerWidthCalendarRows_complete
    (complete : ∀piece∈graphPieceReps D cert, piece ∈ markers.plans.map PieceCalendarPlan.piece)
    (piece : Fin (auxGraph D cert).n) (hp : piece ∈ graphPieceReps D cert)
    (q : ℕ) (hq : q ∈ occupiedWidths D cert piece) :
    ∃ i : Fin (readOwnerWidthCalendarRows markers).val.size,
      (readOwnerWidthCalendarRows markers).val[i.val].piece = piece ∧
      (readOwnerWidthCalendarRows markers).val[i.val].q = q := by
  obtain ⟨plan,hplan,hpiece⟩ := List.mem_map.mp (complete piece hp)
  obtain ⟨level,hlevel,hq⟩ := (plan.complete q).mp (hpiece ▸ hq)
  have hkey : (piece,q) ∈ (readOwnerWidthCalendarRows markers).val.toList.map (fun r => (r.piece,r.q)) := by
    rw [readOwnerWidthCalendarRows_keys]
    exact List.mem_flatMap.mpr ⟨plan,hplan,List.mem_map.mpr ⟨level,hlevel,by rw [hpiece,hq]⟩⟩
  obtain ⟨row,hrow,hkey⟩ := List.mem_map.mp hkey
  obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hrow
  refine ⟨⟨i,by simpa only [Array.length_toList] using hi⟩,?_,?_⟩
  · simpa only [Array.getElem_toList] using
      (congrArg (fun r : RetainedOwnerWidthCalendar markers => r.piece) hei).trans (congrArg Prod.fst hkey)
  · simpa only [Array.getElem_toList] using
      (congrArg (fun r : RetainedOwnerWidthCalendar markers => r.q) hei).trans (congrArg Prod.snd hkey)

theorem ownerPlanRowCount_le (plans : List (PieceCalendarPlan (D := D) (cert := cert))) :
    (plans.flatMap (fun p => p.levels.map (fun l => (p.piece,l.q)))).length ≤
      (plans.map pieceCalendarWork).sum := by
  induction plans with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    have hl := pieceCalendarWork_ge_length p
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.map_cons,List.sum_cons]
    omega

theorem readOwnerWidthCalendarRows_cost :
    (readOwnerWidthCalendarRows markers).cost ≤ 43*(markers.plans.map pieceCalendarWork).sum := by
  have hc := readOwnerWidthRowsAux_cost markers markers.plans markers.calendars
    (fun _ h => h) markers.calendars_valid
  have hk := congrArg List.length (readOwnerWidthRowsAux_keys markers markers.plans markers.calendars
    (fun _ h => h) markers.calendars_valid)
  simp only [List.length_map] at hk
  have hl := ownerPlanRowCount_le markers.plans
  simp only [readOwnerWidthCalendarRows,Comp.bind_cost',Comp.emitN_cost]
  rw [hk]
  omega

end SSSP.Auxiliary
