import SSSP.Auxiliary.PieceCalendarIdentifiers

/-! Identifier membership, complementing the numeric-store certificates for
shared calendars. Every retained width-cell ID belongs to its own piece chain. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model

theorem mergeCalendarMarkers_id_subsets (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ) :
    old.map Prod.snd ⊆ (mergeCalendarMarkers old times store).val.1.map Prod.snd ∧
      (mergeCalendarMarkers old times store).val.2.1 ⊆ (mergeCalendarMarkers old times store).val.1.map Prod.snd := by
  generalize hn : old.length + times.length = n
  induction n using Nat.strong_induction_on generalizing old times store with
  | h n ih =>
    cases times with
    | nil =>
        simp only [mergeCalendarMarkers,Comp.pure_val]
        exact ⟨fun _ h => h,by simp⟩
    | cons time rest =>
      cases old with
      | nil =>
        have hh := ih rest.length (by simp only [List.length_nil,List.length_cons] at hn;omega)
          [] rest (store.push time) (by simp)
        simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.emitN_val,List.map_cons]
        refine ⟨by simp,?_⟩
        intro id hid
        rcases List.mem_cons.mp hid with rfl | hid
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hh.2 hid)
      | cons node tail =>
        by_cases h1 : node.1 < time
        · have hh := ih (tail.length + (time :: rest).length)
            (by simp only [List.length_cons] at hn ⊢;omega) tail (time :: rest) store rfl
          simp only [mergeCalendarMarkers,Comp.bind_val',Comp.realLt,Comp.emit_val,h1,decide_true,↓reduceIte,
            Comp.emitN_val,List.map_cons]
          constructor
          · intro id hid
            rcases List.mem_cons.mp hid with rfl | hid
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hh.1 hid)
          · intro id hid
            exact List.mem_cons_of_mem _ (hh.2 hid)
        · by_cases h2 : time < node.1
          · have hh := ih ((node :: tail).length + rest.length)
              (by simp only [List.length_cons] at hn ⊢;omega) (node :: tail) rest (store.push time) rfl
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.realLt,Comp.emit_val,h1,h2,decide_false,
              decide_true,Bool.false_eq_true,↓reduceIte,Comp.emitN_val,List.map_cons]
            constructor
            · intro id hid
              exact List.mem_cons_of_mem _ (hh.1 hid)
            · intro id hid
              rcases List.mem_cons.mp hid with rfl | hid
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (hh.2 hid)
          · have hh := ih (tail.length + rest.length)
              (by simp only [List.length_cons] at hn ⊢;omega) tail rest store rfl
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.realLt,Comp.emit_val,h1,h2,decide_false,
              Bool.false_eq_true,↓reduceIte,Comp.emitN_val,List.map_cons]
            constructor
            · intro id hid
              rcases List.mem_cons.mp hid with rfl | hid
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (hh.1 hid)
            · intro id hid
              rcases List.mem_cons.mp hid with rfl | hid
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (hh.2 hid)

theorem buildSharedWidthCalendars_id_subsets (levels : List CalendarLevel)
    (old : List CalendarMarker) (store : Array ℝ) :
    old.map Prod.snd ⊆ (buildSharedWidthCalendars levels old store).val.2.1.map Prod.snd ∧
      ∀ entry ∈ (buildSharedWidthCalendars levels old store).val.1,
        entry.ids ⊆ (buildSharedWidthCalendars levels old store).val.2.1.map Prod.snd := by
  induction levels generalizing old store with
  | nil => simp [buildSharedWidthCalendars]
  | cons level rest ih =>
      let merged := (mergeCalendarMarkers old (buildUniformCalendarPoints level.1 (level.2+1)).val store).val
      have hm := mergeCalendarMarkers_id_subsets old
        (buildUniformCalendarPoints level.1 (level.2+1)).val store
      have hr := ih merged.1 merged.2.2
      simp only [buildSharedWidthCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val]
      refine ⟨fun _ hid => hr.1 (hm.1 hid),?_⟩
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact fun _ hid => hr.1 (hm.2 hid)
      · exact hr.2 entry he

theorem buildSharedPieceCalendars_width_ids_internal
    {G : SSSP.Local.PosGraph} {T : SSSP.Primitives.SpanningTree G.toMultigraph} {b : ℕ}
    {D : SSSP.Local.OwnerDecomp G T b}
    {cert : SSSP.Routing.RouteCertificate (projectedPivotGraph D)}
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    ∀ row ∈ (buildSharedPieceCalendars plans store).val.1,
      ∀ entry ∈ row.calendars, entry.ids ⊆ row.chain.map Prod.snd := by
  induction plans generalizing store with
  | nil => simp [buildSharedPieceCalendars]
  | cons plan rest ih =>
      have hh := (buildSharedWidthCalendars_id_subsets (readWidthCalendarLevels plan.levels).val [] store).2
      have hr := ih (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val.2.2
      simp only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val]
      intro row hrow entry he
      rcases List.mem_cons.mp hrow with rfl | hrow
      · exact hh entry he
      · exact hr row hrow entry he

end SSSP.Auxiliary
