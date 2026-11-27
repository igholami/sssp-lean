import SSSP.Auxiliary.SharedCalendarMergeStorage
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model

theorem mergeCalendarMarkers_times_mem (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ) :
    ∀ t, t ∈ (mergeCalendarMarkers old times store).val.1.map Prod.fst ↔ t ∈ old.map Prod.fst ∨ t ∈ times := by
  generalize hn : old.length + times.length = n
  induction n using Nat.strong_induction_on generalizing old times store with
  | h n ih =>
    intro t
    cases times with
    | nil => simp only [mergeCalendarMarkers,Comp.pure_val,List.not_mem_nil,or_false]
    | cons time rest =>
      cases old with
      | nil =>
        have hh := ih rest.length (by simp only [List.length_nil,List.length_cons] at hn; omega)
          [] rest (store.push time) (by simp) t
        simp only [List.map_nil,List.not_mem_nil,false_or] at hh
        simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.emitN_val,List.map_cons,List.mem_cons,
          List.map_nil,List.not_mem_nil,false_or,hh]
      | cons node old =>
        by_cases h1 : node.1 < time
        · have hh := ih (old.length + (time::rest).length) (by simp only [List.length_cons] at hn ⊢; omega)
            old (time::rest) store rfl t
          simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,decide_true,↓reduceIte,Comp.emitN_val,
            List.map_cons,List.mem_cons,hh,or_assoc]
        · by_cases h2 : time < node.1
          · have hh := ih ((node::old).length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              (node::old) rest (store.push time) rfl t
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_true,decide_false,
              Bool.false_eq_true,↓reduceIte,Comp.emitN_val,List.map_cons,List.mem_cons,hh]
            tauto
          · have hh := ih (old.length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              old rest store rfl t
            have heq : node.1 = time := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
            simp only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_false,Bool.false_eq_true,
              ↓reduceIte,Comp.emitN_val,List.map_cons,List.mem_cons,hh]
            rw [heq]
            tauto

theorem mergeCalendarMarkers_all_gt (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ)
    (lower : ℝ) (ho : ∀ t ∈ old.map Prod.fst, lower < t) (hn : ∀ t ∈ times, lower < t) :
    ∀ t ∈ (mergeCalendarMarkers old times store).val.1.map Prod.fst, lower < t := by
  intro t ht
  rcases (mergeCalendarMarkers_times_mem old times store t).mp ht with h | h
  · exact ho t h
  · exact hn t h
theorem mergeCalendarMarkers_sorted (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ) :
    (old.map Prod.fst).Pairwise (· < ·) → times.Pairwise (· < ·) →
    ((mergeCalendarMarkers old times store).val.1.map Prod.fst).Pairwise (· < ·) := by
  generalize hsize : old.length + times.length = n
  induction n using Nat.strong_induction_on generalizing old times store with
  | h n ih =>
    intro ho ht
    cases times with
    | nil => simpa only [mergeCalendarMarkers,Comp.pure_val] using ho
    | cons time rest =>
      have hnew := List.pairwise_cons.mp ht
      cases old with
      | nil =>
        have hh := ih rest.length (by simp only [List.length_nil,List.length_cons] at hsize; omega)
          [] rest (store.push time) (by simp) (by simp) hnew.2
        have hhead := mergeCalendarMarkers_all_gt [] rest (store.push time) time
          (fun t h => by cases h) hnew.1
        simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.emitN_val,List.map_cons,List.pairwise_cons] using And.intro hhead hh
      | cons node old =>
        have hold : (∀ t ∈ old.map Prod.fst, node.1 < t) ∧ (old.map Prod.fst).Pairwise (· < ·) :=
          List.pairwise_cons.mp (by simpa only [List.map_cons] using ho)
        by_cases h1 : node.1 < time
        · have hh := ih (old.length + (time::rest).length) (by simp only [List.length_cons] at hsize ⊢; omega)
            old (time::rest) store rfl hold.2 ht
          have hnewlower : ∀ t ∈ time::rest, node.1 < t := by
            intro t hm
            rcases List.mem_cons.mp hm with he | he
            · subst t; exact h1
            · exact h1.trans (hnew.1 t he)
          have hhead := mergeCalendarMarkers_all_gt old (time::rest) store node.1 hold.1 hnewlower
          simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,decide_true,↓reduceIte,Comp.emitN_val,
            List.map_cons,List.pairwise_cons] using And.intro hhead hh
        · by_cases h2 : time < node.1
          · have hh := ih ((node::old).length + rest.length) (by simp only [List.length_cons] at hsize ⊢; omega)
              (node::old) rest (store.push time) rfl ho hnew.2
            have holdlower : ∀ t ∈ (node::old).map Prod.fst, time < t := by
              intro t hm
              rcases List.mem_cons.mp hm with he | he
              · subst t; exact h2
              · exact h2.trans (hold.1 t he)
            have hhead := mergeCalendarMarkers_all_gt (node::old) rest (store.push time) time holdlower hnew.1
            simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_true,decide_false,
              Bool.false_eq_true,↓reduceIte,Comp.emitN_val,List.map_cons,List.pairwise_cons] using And.intro hhead hh
          · have hh := ih (old.length + rest.length) (by simp only [List.length_cons] at hsize ⊢; omega)
              old rest store rfl hold.2 hnew.2
            have heq : node.1 = time := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
            have hhead := mergeCalendarMarkers_all_gt old rest store node.1 hold.1 (by rw [heq]; exact hnew.1)
            simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_false,Bool.false_eq_true,
              ↓reduceIte,Comp.emitN_val,List.map_cons,List.pairwise_cons] using And.intro hhead hh
end SSSP.Auxiliary
