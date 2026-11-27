import SSSP.Auxiliary.SharedCalendarMerge
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model

theorem calendar_push_prefix (store : Array ℝ) (time : ℝ) : store.toList.IsPrefix (store.push time).toList := by
  simpa only [Array.toList_push] using List.prefix_append store.toList [time]

theorem mergeCalendarMarkers_store_prefix (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ) :
    store.toList.IsPrefix (mergeCalendarMarkers old times store).val.2.2.toList := by
  generalize hn : old.length + times.length = n
  induction n using Nat.strong_induction_on generalizing old times store with
  | h n ih =>
    cases times with
    | nil => simp only [mergeCalendarMarkers,Comp.pure_val]; exact List.prefix_refl _
    | cons time rest =>
      cases old with
      | nil =>
        have hh := ih rest.length (by simp only [List.length_nil,List.length_cons] at hn; omega)
          [] rest (store.push time) (by simp)
        have hp := (calendar_push_prefix store time).trans hh
        simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.emitN_val] using hp
      | cons node old =>
        by_cases h1 : node.1 < time
        · have hh := ih (old.length + (time::rest).length) (by simp only [List.length_cons] at hn ⊢; omega)
            old (time::rest) store rfl
          simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,decide_true,↓reduceIte,Comp.emitN_val] using hh
        · by_cases h2 : time < node.1
          · have hh := ih ((node::old).length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              (node::old) rest (store.push time) rfl
            have hp := (calendar_push_prefix store time).trans hh
            simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_true,decide_false,
              Bool.false_eq_true,↓reduceIte,Comp.emitN_val] using hp
          · have hh := ih (old.length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              old rest store rfl
            simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_false,Bool.false_eq_true,
              ↓reduceIte,Comp.emitN_val] using hh

def CalendarReads (store : Array ℝ) (id : ℕ) (time : ℝ) : Prop := ∃ h : id < store.size, store[id] = time

def CalendarStoreValid (store : Array ℝ) (chain : List CalendarMarker) : Prop :=
  ∀ node ∈ chain, CalendarReads store node.2 node.1

theorem CalendarReads.mono {store after : Array ℝ} (he : store.toList.IsPrefix after.toList)
    (id : ℕ) (time : ℝ) (h : CalendarReads store id time) : CalendarReads after id time := by
  obtain ⟨hi,hr⟩ := h
  have hs : store.size ≤ after.size := by simpa only [Array.length_toList] using he.length_le
  refine ⟨hi.trans_le hs,?_⟩
  have hh := he.getElem (by simpa only [Array.length_toList] using hi)
  simpa only [Array.getElem_toList] using hh.symm.trans hr

theorem CalendarStoreValid.mono {store after : Array ℝ} (he : store.toList.IsPrefix after.toList)
    (chain : List CalendarMarker) (h : CalendarStoreValid store chain) : CalendarStoreValid after chain :=
  fun node hn => CalendarReads.mono he node.2 node.1 (h node hn)

theorem calendarReads_push (store : Array ℝ) (time : ℝ) : CalendarReads (store.push time) store.size time :=
  ⟨by simp,Array.getElem_push_eq⟩
theorem mergeCalendarMarkers_store_valid (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ) :
    CalendarStoreValid store old →
    let out := (mergeCalendarMarkers old times store).val
    CalendarStoreValid out.2.2 out.1 ∧ List.Forall₂ (CalendarReads out.2.2) out.2.1 times := by
  generalize hn : old.length + times.length = n
  induction n using Nat.strong_induction_on generalizing old times store with
  | h n ih =>
    intro hs
    cases times with
    | nil =>
      simp only [mergeCalendarMarkers,Comp.pure_val]
      exact ⟨hs,List.Forall₂.nil⟩
    | cons time rest =>
      cases old with
      | nil =>
        have hh := ih rest.length (by simp only [List.length_nil,List.length_cons] at hn; omega)
          [] rest (store.push time) (by simp) (fun node h => by cases h)
        have hnew := CalendarReads.mono (mergeCalendarMarkers_store_prefix [] rest (store.push time)) store.size time
          (calendarReads_push store time)
        simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.emitN_val]
        refine ⟨?_,List.Forall₂.cons hnew hh.2⟩
        intro node hm
        rcases List.mem_cons.mp hm with he | he
        · cases he; exact hnew
        · exact hh.1 node he
      | cons node old =>
        have htail : CalendarStoreValid store old := fun n hn => hs n (List.mem_cons_of_mem _ hn)
        by_cases h1 : node.1 < time
        · have hh := ih (old.length + (time::rest).length) (by simp only [List.length_cons] at hn ⊢; omega)
            old (time::rest) store rfl htail
          have hnode := CalendarReads.mono (mergeCalendarMarkers_store_prefix old (time::rest) store) node.2 node.1
            (hs node (List.mem_cons_self ..))
          simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,decide_true,↓reduceIte,Comp.emitN_val]
          refine ⟨?_,hh.2⟩
          intro n hm
          rcases List.mem_cons.mp hm with he | he
          · cases he; exact hnode
          · exact hh.1 n he
        · by_cases h2 : time < node.1
          · have hpush := CalendarStoreValid.mono (calendar_push_prefix store time) (node::old) hs
            have hh := ih ((node::old).length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              (node::old) rest (store.push time) rfl hpush
            have hnew := CalendarReads.mono (mergeCalendarMarkers_store_prefix (node::old) rest (store.push time)) store.size time
              (calendarReads_push store time)
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_true,decide_false,
              Bool.false_eq_true,↓reduceIte,Comp.emitN_val]
            refine ⟨?_,List.Forall₂.cons hnew hh.2⟩
            intro n hm
            rcases List.mem_cons.mp hm with he | he
            · cases he; exact hnew
            · exact hh.1 n he
          · have hh := ih (old.length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              old rest store rfl htail
            have hnode := CalendarReads.mono (mergeCalendarMarkers_store_prefix old rest store) node.2 node.1
              (hs node (List.mem_cons_self ..))
            have heq : node.1 = time := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_false,
              Bool.false_eq_true,↓reduceIte,Comp.emitN_val]
            refine ⟨?_,List.Forall₂.cons (by simpa only [heq] using hnode) hh.2⟩
            intro n hm
            rcases List.mem_cons.mp hm with he | he
            · cases he; exact hnode
            · exact hh.1 n he
theorem mergeCalendarMarkers_size_balance (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ) :
    (mergeCalendarMarkers old times store).val.2.2.size + old.length =
      store.size + (mergeCalendarMarkers old times store).val.1.length := by
  generalize hn : old.length + times.length = n
  induction n using Nat.strong_induction_on generalizing old times store with
  | h n ih =>
    cases times with
    | nil => simp only [mergeCalendarMarkers,Comp.pure_val]
    | cons time rest =>
      cases old with
      | nil =>
        have hh := ih rest.length (by simp only [List.length_nil,List.length_cons] at hn; omega)
          [] rest (store.push time) (by simp)
        simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.emitN_val,List.length_cons,List.length_nil,Array.size_push] at hh ⊢
        omega
      | cons node old =>
        by_cases h1 : node.1 < time
        · have hh := ih (old.length + (time::rest).length) (by simp only [List.length_cons] at hn ⊢; omega)
            old (time::rest) store rfl
          simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,decide_true,↓reduceIte,Comp.emitN_val,List.length_cons]
          omega
        · by_cases h2 : time < node.1
          · have hh := ih ((node::old).length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              (node::old) rest (store.push time) rfl
            simp only [List.length_cons,Array.size_push] at hh
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_true,decide_false,
              Bool.false_eq_true,↓reduceIte,Comp.emitN_val,List.length_cons]
            omega
          · have hh := ih (old.length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              old rest store rfl
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_false,Bool.false_eq_true,
              ↓reduceIte,Comp.emitN_val,List.length_cons]
            omega
end SSSP.Auxiliary
