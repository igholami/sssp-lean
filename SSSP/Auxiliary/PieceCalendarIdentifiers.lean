import SSSP.Auxiliary.SharedPieceCalendarConstruction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

theorem buildSharedPieceCalendars_first_ge
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    ∀row∈(buildSharedPieceCalendars plans store).val.1,store.size≤row.firstID := by
  induction plans generalizing store with
  | nil => simp [buildSharedPieceCalendars]
  | cons plan rest ih =>
    let merged := (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val
    have hp := buildSharedWidthCalendars_store_prefix (readWidthCalendarLevels plan.levels).val [] store
    have hs : store.size≤merged.2.2.size := by
      have h := hp.length_le
      simpa only [Array.length_toList,merged] using h
    have hr := ih merged.2.2
    simp only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val,List.mem_cons]
    intro row hrow
    rcases hrow with rfl|hrow
    · exact Nat.le_refl _
    · exact hs.trans (hr row hrow)

theorem buildSharedPieceCalendars_interval_order
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    ((buildSharedPieceCalendars plans store).val.1).Pairwise (fun a b=>a.stopID≤b.firstID) := by
  induction plans generalizing store with
  | nil => exact List.Pairwise.nil
  | cons plan rest ih =>
    let merged := (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val
    have hr := ih merged.2.2
    have hf := buildSharedPieceCalendars_first_ge rest merged.2.2
    simpa only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val,List.pairwise_cons,merged]
      using And.intro hf hr

theorem buildSharedPieceCalendars_stop_le
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    ∀row∈(buildSharedPieceCalendars plans store).val.1,
      row.stopID≤(buildSharedPieceCalendars plans store).val.2.size := by
  induction plans generalizing store with
  | nil => simp [buildSharedPieceCalendars]
  | cons plan rest ih =>
    let merged := (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val
    have hp := buildSharedPieceCalendars_store_prefix rest merged.2.2
    have hs : merged.2.2.size≤(buildSharedPieceCalendars rest merged.2.2).val.2.size := by
      have h := hp.length_le
      simpa only [Array.length_toList] using h
    have hr := ih merged.2.2
    simp only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val,List.mem_cons]
    intro row hrow
    rcases hrow with rfl|hrow
    · exact hs
    · exact hr row hrow

theorem buildSharedPieceCalendars_valid_rows
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    ∀row∈(buildSharedPieceCalendars plans store).val.1,
      ∃plan∈plans,SharedPieceCalendarValid (buildSharedPieceCalendars plans store).val.2 plan row := by
  have h := buildSharedPieceCalendars_correct plans store
  generalize hxs : (buildSharedPieceCalendars plans store).val.1=xs at h ⊢
  generalize hout : (buildSharedPieceCalendars plans store).val.2=after at h ⊢
  clear hxs hout
  induction h with
  | nil => simp
  | cons head tail ih =>
    intro row hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨_,List.mem_cons_self,head⟩
    · obtain ⟨plan,hp,hv⟩ := ih row hr
      exact ⟨plan,List.mem_cons_of_mem _ hp,hv⟩

def sharedPieceIDs (rows : List (SharedPieceCalendar (D := D) (cert := cert))) : List ℕ :=
  rows.flatMap (fun row=>row.chain.map Prod.snd)

theorem buildSharedPieceCalendars_ids_nodup
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    (sharedPieceIDs (buildSharedPieceCalendars plans store).val.1).Nodup := by
  have hv := buildSharedPieceCalendars_valid_rows plans store
  have ho := buildSharedPieceCalendars_interval_order plans store
  unfold sharedPieceIDs
  rw [List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro row hr
    obtain ⟨plan,hp,hh⟩ := hv row hr
    exact calendarMarkerIDs_nodup row.chain _ hh.valid hh.sorted
  · apply ho.imp_of_mem
    intro a b ha hb hab
    apply List.disjoint_left.mpr
    intro id hia hib
    obtain ⟨na,hna,hida⟩ := List.mem_map.mp hia
    obtain ⟨nb,hnb,hidb⟩ := List.mem_map.mp hib
    obtain ⟨pa,hpa,hva⟩ := hv a ha
    obtain ⟨pb,hpb,hvb⟩ := hv b hb
    have hu := hva.upper na hna
    have hl := hvb.lower nb hnb
    omega

theorem buildSharedPieceCalendars_ids_bounds
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    ∀id∈sharedPieceIDs (buildSharedPieceCalendars plans store).val.1,
      store.size ≤ id ∧ id < (buildSharedPieceCalendars plans store).val.2.size := by
  intro id hid
  obtain ⟨row,hr,hid⟩ := List.mem_flatMap.mp hid
  obtain ⟨node,hn,rfl⟩ := List.mem_map.mp hid
  obtain ⟨plan,hp,hv⟩ := buildSharedPieceCalendars_valid_rows plans store row hr
  have hl := buildSharedPieceCalendars_first_ge plans store row hr
  have hu := buildSharedPieceCalendars_stop_le plans store row hr
  exact ⟨hl.trans (hv.lower node hn),(hv.upper node hn).trans_le hu⟩

theorem buildSharedPieceCalendars_size_balance
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    (buildSharedPieceCalendars plans store).val.2.size =
      store.size+(sharedPieceIDs (buildSharedPieceCalendars plans store).val.1).length := by
  induction plans generalizing store with
  | nil => simp only [buildSharedPieceCalendars,Comp.pure_val,sharedPieceIDs,List.flatMap_nil,List.length_nil,Nat.add_zero]
  | cons plan rest ih =>
    let merged := (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val
    have hm := buildSharedWidthCalendars_correct (readWidthCalendarLevels plan.levels).val [] store
      plan.levels_pos List.Pairwise.nil (by intro node hn;cases hn)
    have hb : merged.2.2.size=store.size+merged.2.1.length := by
      simpa only [List.length_nil,Nat.add_zero,merged] using hm.2.2.2
    have hr := ih merged.2.2
    simp only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val,
      sharedPieceIDs,List.flatMap_cons,List.length_append,List.length_map]
    change (buildSharedPieceCalendars rest merged.2.2).val.2.size =
      store.size + (merged.2.1.length+
        ((buildSharedPieceCalendars rest merged.2.2).val.1.flatMap (fun row=>row.chain.map Prod.snd)).length)
    unfold sharedPieceIDs at hr
    omega

theorem buildSharedPieceCalendars_ids_exact
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    (sharedPieceIDs (buildSharedPieceCalendars plans store).val.1).toFinset =
      Finset.Ico store.size (buildSharedPieceCalendars plans store).val.2.size := by
  classical
  have hb := buildSharedPieceCalendars_ids_bounds plans store
  have hn := buildSharedPieceCalendars_ids_nodup plans store
  have he := buildSharedPieceCalendars_size_balance plans store
  have hs : (sharedPieceIDs (buildSharedPieceCalendars plans store).val.1).toFinset ⊆
      Finset.Ico store.size (buildSharedPieceCalendars plans store).val.2.size := by
    intro id hi
    exact Finset.mem_Ico.mpr (hb id (List.mem_toFinset.mp hi))
  apply Finset.eq_of_subset_of_card_le hs
  rw [List.toFinset_card_of_nodup hn,Nat.card_Ico]
  omega
end SSSP.Auxiliary
