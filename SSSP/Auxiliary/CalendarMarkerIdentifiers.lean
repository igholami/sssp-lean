import SSSP.Auxiliary.SharedWidthCalendars
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model

theorem mergeCalendarMarkers_ids_ge (base : ℕ) (old : List CalendarMarker)
    (times : List ℝ) (store : Array ℝ) (hbase : base≤store.size)
    (hold : ∀node∈old,base≤node.2) :
    ∀node∈(mergeCalendarMarkers old times store).val.1,base≤node.2 := by
  generalize he : old.length+times.length=n
  induction n using Nat.strong_induction_on generalizing old times store with
  | h n ih =>
    cases times with
    | nil => simpa only [mergeCalendarMarkers,Comp.pure_val] using hold
    | cons time rest =>
      cases old with
      | nil =>
        have hh := ih rest.length (by simp only [List.length_nil,List.length_cons] at he;omega)
          [] rest (store.push time) (by simpa only [Array.size_push] using Nat.le_succ_of_le hbase)
          (by simp) (by simp)
        simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.emitN_val,List.mem_cons]
        intro node hn
        rcases hn with rfl|hn
        · exact hbase
        · exact hh node hn
      | cons head tail =>
        have hhead := hold head List.mem_cons_self
        have htail : ∀node∈tail,base≤node.2 := fun node hn=>hold node (List.mem_cons_of_mem _ hn)
        by_cases h1 : head.1<time
        · have hh := ih (tail.length+(time::rest).length)
            (by simp only [List.length_cons] at he ⊢;omega) tail (time::rest) store hbase htail rfl
          simp only [mergeCalendarMarkers,Comp.bind_val',Comp.realLt,Comp.emit_val,h1,decide_true,↓reduceIte,Comp.emitN_val,List.mem_cons]
          intro node hn
          rcases hn with rfl|hn
          · exact hhead
          · exact hh node hn
        · by_cases h2 : time<head.1
          · have hh := ih ((head::tail).length+rest.length)
              (by simp only [List.length_cons] at he ⊢;omega) (head::tail) rest (store.push time)
              (by simpa only [Array.size_push] using Nat.le_succ_of_le hbase) hold rfl
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.realLt,Comp.emit_val,h1,h2,decide_false,decide_true,Bool.false_eq_true,↓reduceIte,Comp.emitN_val,List.mem_cons]
            intro node hn
            rcases hn with rfl|hn
            · exact hbase
            · exact hh node hn
          · have hh := ih (tail.length+rest.length)
              (by simp only [List.length_cons] at he ⊢;omega) tail rest store hbase htail rfl
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.realLt,Comp.emit_val,h1,h2,decide_false,Bool.false_eq_true,↓reduceIte,Comp.emitN_val,List.mem_cons]
            intro node hn
            rcases hn with rfl|hn
            · exact hhead
            · exact hh node hn

theorem buildSharedWidthCalendars_ids_ge (levels : List CalendarLevel)
    (old : List CalendarMarker) (store : Array ℝ) (base : ℕ)
    (hbase : base≤store.size) (hold : ∀node∈old,base≤node.2) :
    ∀node∈(buildSharedWidthCalendars levels old store).val.2.1,base≤node.2 := by
  induction levels generalizing old store with
  | nil => simpa only [buildSharedWidthCalendars,Comp.pure_val] using hold
  | cons level rest ih =>
    have hm := mergeCalendarMarkers_ids_ge base old
      (buildUniformCalendarPoints level.1 (level.2+1)).val store hbase hold
    have hp := mergeCalendarMarkers_store_prefix old
      (buildUniformCalendarPoints level.1 (level.2+1)).val store
    have hb : base≤(mergeCalendarMarkers old
        (buildUniformCalendarPoints level.1 (level.2+1)).val store).val.2.2.size := by
      have hs := hp.length_le
      simp only [Array.length_toList] at hs
      omega
    simpa only [buildSharedWidthCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val] using
      ih _ _ hb hm

theorem CalendarReads.unique {store : Array ℝ} {id : ℕ} {a b : ℝ}
    (ha : CalendarReads store id a) (hb : CalendarReads store id b) : a=b := by
  obtain ⟨ha,hva⟩ := ha
  obtain ⟨hb,hvb⟩ := hb
  exact hva.symm.trans hvb

theorem calendarMarkerIDs_nodup (chain : List CalendarMarker) (store : Array ℝ)
    (hv : CalendarStoreValid store chain) (hs : (chain.map Prod.fst).Pairwise (· < ·)) :
    (chain.map Prod.snd).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  have hp := List.pairwise_map.mp hs
  exact hp.imp_of_mem (fun ha hb hlt hid =>
    (ne_of_lt hlt) ((hv _ ha).unique (by simpa only [hid] using hv _ hb)))
end SSSP.Auxiliary
