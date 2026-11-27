import SSSP.Model.CostModel
import Mathlib.Data.List.TakeWhile
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model

/-- Stable marker IDs paired with their retained physical-time registers. -/
abbrev CalendarMarker := ℝ × ℕ
abbrev CalendarMergeResult := List CalendarMarker × List ℕ × Array ℝ

/-- Merge a finer width-calendar into the already shared marker chain. The
untouched old suffix is returned directly once the new calendar ends. New
identifiers are allocated only for genuinely new marker times. -/
noncomputable def mergeCalendarMarkers : List CalendarMarker → List ℝ → Array ℝ → Comp CalendarMergeResult
  | old, [], store => Comp.pure (old,[],store)
  | [], time :: rest, store =>
    Comp.bind (Comp.emit .arrayRead store.size) fun id =>
    Comp.bind (Comp.emit .arrayWrite (store.push time)) fun store' =>
    Comp.bind (mergeCalendarMarkers [] rest store') fun out =>
      Comp.emitN .arrayWrite 3 ((time,id) :: out.1,id :: out.2.1,out.2.2)
  | node :: old, time :: rest, store =>
    Comp.bind (Comp.realLt node.1 time) fun oldFirst =>
    if oldFirst then
      Comp.bind (mergeCalendarMarkers old (time :: rest) store) fun out =>
        Comp.emitN .arrayWrite 2 (node :: out.1,out.2.1,out.2.2)
    else
      Comp.bind (Comp.realLt time node.1) fun newFirst =>
      if newFirst then
        Comp.bind (Comp.emit .arrayRead store.size) fun id =>
        Comp.bind (Comp.emit .arrayWrite (store.push time)) fun store' =>
        Comp.bind (mergeCalendarMarkers (node :: old) rest store') fun out =>
          Comp.emitN .arrayWrite 3 ((time,id) :: out.1,id :: out.2.1,out.2.2)
      else
        Comp.bind (mergeCalendarMarkers old rest store) fun out =>
          Comp.emitN .arrayWrite 3 (node :: out.1,node.2 :: out.2.1,out.2.2)
termination_by old new _ => old.length + new.length

theorem mergeCalendarMarkers_calendar_length (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ) :
    (mergeCalendarMarkers old times store).val.2.1.length = times.length := by
  generalize hn : old.length + times.length = n
  induction n using Nat.strong_induction_on generalizing old times store with
  | h n ih =>
    cases times with
    | nil => simp only [mergeCalendarMarkers,Comp.pure_val,List.length_nil]
    | cons time rest =>
      cases old with
      | nil =>
        have hh := ih rest.length (by simp only [List.length_nil,List.length_cons] at hn; omega)
          [] rest (store.push time) (by simp)
        simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.emitN_val,List.length_cons] using congrArg Nat.succ hh
      | cons node old =>
        by_cases h1 : node.1 < time
        · have hh := ih (old.length + (time::rest).length) (by simp only [List.length_cons] at hn ⊢; omega)
            old (time::rest) store rfl
          simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,decide_true,↓reduceIte,Comp.emitN_val] using hh
        · by_cases h2 : time < node.1
          · have hh := ih ((node::old).length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              (node::old) rest (store.push time) rfl
            simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
              Comp.emitN_val,List.length_cons] using congrArg Nat.succ hh
          · have hh := ih (old.length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              old rest store rfl
            simpa only [mergeCalendarMarkers,Comp.bind_val',Comp.emit_val,Comp.realLt,h1,h2,decide_false,Bool.false_eq_true,↓reduceIte,
              Comp.emitN_val,List.length_cons] using congrArg Nat.succ hh
theorem mergeCalendarMarkers_cost (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ)
    (upper : ℝ) (hupper : ∀ t ∈ times, t ≤ upper) :
    (mergeCalendarMarkers old times store).cost ≤
      8 * (times.length + (old.takeWhile (fun node => decide (node.1 ≤ upper))).length) := by
  generalize hn : old.length + times.length = n
  induction n using Nat.strong_induction_on generalizing old times store with
  | h n ih =>
    cases times with
    | nil => simp only [mergeCalendarMarkers,Comp.pure_cost]; omega
    | cons time rest =>
      have ht := hupper time (List.mem_cons_self ..)
      have hr : ∀ t ∈ rest, t ≤ upper := fun t h => hupper t (List.mem_cons_of_mem _ h)
      cases old with
      | nil =>
        have hh := ih rest.length (by simp only [List.length_nil,List.length_cons] at hn; omega)
          [] rest (store.push time) hr (by simp)
        simp only [mergeCalendarMarkers,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,
          List.length_cons,List.takeWhile_nil,List.length_nil] at hh ⊢
        omega
      | cons node old =>
        by_cases h1 : node.1 < time
        · have hh := ih (old.length + (time::rest).length) (by simp only [List.length_cons] at hn ⊢; omega)
            old (time::rest) store hupper rfl
          simp only [List.length_cons] at hh
          have hnode : node.1 ≤ upper := h1.le.trans ht
          simp only [mergeCalendarMarkers,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,
            Comp.realLt,h1,decide_true,↓reduceIte,List.takeWhile_cons,hnode,List.length_cons] at ⊢
          omega
        · by_cases h2 : time < node.1
          · have hh := ih ((node::old).length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              (node::old) rest (store.push time) hr rfl
            simp only [mergeCalendarMarkers,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,
              Comp.realLt,h1,h2,decide_false,decide_true,Bool.false_eq_true,↓reduceIte,List.length_cons]
            omega
          · have hh := ih (old.length + rest.length) (by simp only [List.length_cons] at hn ⊢; omega)
              old rest store hr rfl
            have hnode : node.1 ≤ upper := (le_of_not_gt h2).trans ht
            simp only [mergeCalendarMarkers,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,
              Comp.realLt,h1,h2,decide_false,Bool.false_eq_true,↓reduceIte,List.takeWhile_cons,hnode,decide_true,List.length_cons]
            omega

theorem calendar_aligned_prefix_length (old : List CalendarMarker) (width : ℝ) (count : ℕ)
    (hw : 0 < width) (hn : (old.map Prod.fst).Nodup)
    (ha : ∀ node ∈ old, ∃ j : ℕ, node.1 = (j : ℝ) * width) :
    (old.takeWhile (fun node => decide (node.1 ≤ (count : ℝ) * width))).length ≤ count + 1 := by
  classical
  let pre := old.takeWhile (fun node => decide (node.1 ≤ (count : ℝ) * width))
  have hmem : ∀ i : Fin pre.length, pre[i.val] ∈ pre := fun i => List.getElem_mem i.isLt
  have hcoord : ∀ i : Fin pre.length, ∃ j : ℕ, (pre[i.val]).1 = (j : ℝ) * width := by
    intro i
    exact ha _ ((List.takeWhile_subset _) (hmem i))
  let coord (i : Fin pre.length) : ℕ := (hcoord i).choose
  have hcoord_eq (i : Fin pre.length) : (pre[i.val]).1 = (coord i : ℝ) * width := (hcoord i).choose_spec
  have hbound (i : Fin pre.length) : coord i < count + 1 := by
    have ht : (pre[i.val]).1 ≤ (count : ℝ) * width := of_decide_eq_true (List.mem_takeWhile_imp (p := fun node : CalendarMarker => decide (node.1 ≤ (count : ℝ) * width)) (hmem i))
    rw [hcoord_eq] at ht
    have hj : (coord i : ℝ) ≤ (count : ℝ) := by
      by_contra h
      exact not_lt_of_ge ht (mul_lt_mul_of_pos_right (lt_of_not_ge h) hw)
    have hjN : coord i ≤ count := by exact_mod_cast hj
    omega
  let tag : Fin pre.length → Fin (count+1) := fun i => ⟨coord i,hbound i⟩
  have hnpre : (pre.map Prod.fst).Nodup := hn.sublist ((List.takeWhile_sublist _).map _)
  have hinj : Function.Injective tag := by
    intro i j hij
    have hidx : coord i = coord j := congrArg Fin.val hij
    have ht : (pre[i.val]).1 = (pre[j.val]).1 := by rw [hcoord_eq,hcoord_eq,hidx]
    have hlist : (pre.map Prod.fst)[i.val] = (pre.map Prod.fst)[j.val] := by
      simpa only [List.getElem_map] using ht
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnpre).mp hlist)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective tag hinj

/-- Coarser dyadic marker chains aligned with the finer calendar cost only a
constant per new calendar point, regardless of the old chain's untouched tail. -/
theorem mergeCalendarMarkers_aligned_cost (old : List CalendarMarker) (times : List ℝ) (store : Array ℝ)
    (width : ℝ) (count : ℕ) (hw : 0 < width) (hn : (old.map Prod.fst).Nodup)
    (ha : ∀ node ∈ old, ∃ j : ℕ, node.1 = (j : ℝ) * width)
    (hlen : times.length = count+1) (ht : ∀ t ∈ times, t ≤ (count : ℝ) * width) :
    (mergeCalendarMarkers old times store).cost ≤ 16 * times.length := by
  have hc := mergeCalendarMarkers_cost old times store ((count : ℝ) * width) ht
  have hp := calendar_aligned_prefix_length old width count hw hn ha
  omega

end SSSP.Auxiliary
