import SSSP.Primitives.PairCountingSort
import SSSP.Primitives.ConsecutiveGroups
import SSSP.Primitives.WordClog
import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

def pairKeyCode {α : Type} {k l : ℕ} (first : α → Fin k) (second : α → Fin l)
    (shift : ℕ) (a : α) : ℕ := ((first a).val <<< shift)+(second a).val

theorem pairKeyCode_eq_iff {α : Type} {k l : ℕ} (first : α → Fin k) (second : α → Fin l)
    (shift : ℕ) (hbase : l ≤ 2^shift) (a b : α) :
    pairKeyCode first second shift a = pairKeyCode first second shift b ↔
      first a = first b ∧ second a = second b := by
  have ha : (second a).val < 2^shift := (second a).isLt.trans_le hbase
  have hb : (second b).val < 2^shift := (second b).isLt.trans_le hbase
  constructor
  · intro h
    have hs := congrArg (fun n => n % 2^shift) h
    have moda : pairKeyCode first second shift a % 2^shift = (second a).val := by
      unfold pairKeyCode
      rw [Nat.shiftLeft_eq,Nat.add_mod,Nat.mul_mod_left]
      simp only [Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt ha]
    have modb : pairKeyCode first second shift b % 2^shift = (second b).val := by
      unfold pairKeyCode
      rw [Nat.shiftLeft_eq,Nat.add_mod,Nat.mul_mod_left]
      simp only [Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hb]
    rw [moda,modb] at hs
    have hm : (first a).val*2^shift = (first b).val*2^shift := by
      simp only [pairKeyCode,Nat.shiftLeft_eq] at h
      omega
    exact ⟨Fin.ext (mul_right_cancel₀ (by positivity) hm),Fin.ext hs⟩
  · rintro ⟨h1,h2⟩
    simp only [pairKeyCode,h1,h2]

theorem pairKeyCode_le {α : Type} {k l : ℕ} (first : α → Fin k) (second : α → Fin l)
    (shift : ℕ) (hbase : l ≤ 2^shift) (a b : α)
    (h : first a ≤ first b ∧ (first a = first b → second a ≤ second b)) :
    pairKeyCode first second shift a ≤ pairKeyCode first second shift b := by
  by_cases hf : first a = first b
  · have hs := h.2 hf
    exact Nat.add_le_add (by simp [hf]) hs
  · have hf' : (first a).val+1 ≤ (first b).val := by
      have hh : (first a).val ≤ (first b).val := h.1
      have hn : (first a).val ≠ (first b).val := fun hh => hf (Fin.ext hh)
      omega
    have hm := Nat.mul_le_mul_right (2^shift) hf'
    have hs := (second a).isLt.trans_le hbase
    simp only [pairKeyCode,Nat.shiftLeft_eq]
    nlinarith only [hm,hs,Nat.zero_le (second b).val]

def attachPairKeyCodes {α : Type} {k l : ℕ} (first : α → Fin k) (second : α → Fin l)
    (shift : ℕ) : List α → Comp (List (ℕ × α))
  | [] => Comp.pure []
  | a :: rest => Comp.bind (attachPairKeyCodes first second shift rest) fun tail =>
      Comp.bind (Comp.emitN .arrayRead 2 ((first a).val,(second a).val)) fun keys =>
        Comp.bind (Comp.emit .wordShift (keys.1 <<< shift)) fun high =>
          Comp.bind (Comp.emit .wordAdd (high+keys.2)) fun code =>
            Comp.emitN .arrayWrite 3 ((code,a)::tail)

theorem attachPairKeyCodes_val {α : Type} {k l : ℕ} (first : α → Fin k) (second : α → Fin l)
    (shift : ℕ) (xs : List α) :
    (attachPairKeyCodes first second shift xs).val = xs.map fun a => (pairKeyCode first second shift a,a) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp [attachPairKeyCodes,pairKeyCode,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih]

theorem attachPairKeyCodes_cost {α : Type} {k l : ℕ} (first : α → Fin k) (second : α → Fin l)
    (shift : ℕ) (xs : List α) : (attachPairKeyCodes first second shift xs).cost = 7*xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp [attachPairKeyCodes,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,ih]
    omega

theorem attachSortedPairKeyCodes_sorted {α : Type} {k l : ℕ}
    (first : α → Fin k) (second : α → Fin l) (shift : ℕ) (hbase : l ≤ 2^shift)
    (xs : List α) :
    (attachPairKeyCodes first second shift (pairCountingSort first second xs).val).val.Pairwise
      (fun a b => a.1 ≤ b.1) := by
  rw [attachPairKeyCodes_val]
  apply List.pairwise_map.mpr
  apply (pairCountingSort_sorted first second xs).imp
  intro a b h
  exact pairKeyCode_le first second shift hbase a b h

/-- Two bounded counting-sort passes followed by stable adjacent grouping.
The larger combined key is built with a shift and is never a counting-sort
array address. -/
noncomputable def groupPairKeys {α : Type} {k l : ℕ}
    (first : α → Fin k) (second : α → Fin l) (xs : List α) : Comp (List (ℕ × List α)) :=
  Comp.bind (wordClog l) fun shift =>
    Comp.bind (pairCountingSort first second xs) fun ordered =>
      Comp.bind (attachPairKeyCodes first second shift ordered) stableSortedGroups

theorem groupPairKeys_cost {α : Type} {k l : ℕ}
    (first : α → Fin k) (second : α → Fin l) (xs : List α) :
    (groupPairKeys first second xs).cost ≤ 27*xs.length+7*(k+l)+8*Nat.clog 2 l+5 := by
  let shift := (wordClog l).val
  let sorted := (pairCountingSort first second xs).val
  let rows := (attachPairKeyCodes first second shift sorted).val
  have hd := wordClog_cost l
  have hs := pairCountingSort_cost first second xs
  have hl : sorted.length = xs.length := (pairCountingSort_perm first second xs).length_eq
  have ha := attachPairKeyCodes_cost first second shift sorted
  have hb : l ≤ 2^shift := by
    rw [show shift = Nat.clog 2 l from wordClog_correct l]
    exact Nat.le_pow_clog (by decide) l
  have hg := stableSortedGroups_cost rows
    (attachSortedPairKeyCodes_sorted first second shift hb xs)
  have hr : rows.length = xs.length := by
    simp only [rows,attachPairKeyCodes_val,List.length_map,hl]
  rw [hr] at hg
  rw [hl] at ha
  simp only [groupPairKeys,Comp.bind_cost']
  change (wordClog l).cost+((pairCountingSort first second xs).cost+
    ((attachPairKeyCodes first second shift sorted).cost+(stableSortedGroups rows).cost)) ≤ _
  omega

theorem groupPairKeys_flatten {α : Type} {k l : ℕ}
    (first : α → Fin k) (second : α → Fin l) (xs : List α) :
    (groupPairKeys first second xs).val.flatMap Prod.snd = (pairCountingSort first second xs).val := by
  let shift := (wordClog l).val
  let sorted := (pairCountingSort first second xs).val
  let rows := (attachPairKeyCodes first second shift sorted).val
  have h := congrArg (List.map Prod.snd) (stableSortedGroups_contents rows)
  dsimp only [rows] at h
  rw [attachPairKeyCodes_val] at h
  change (stableSortedGroups rows).val.flatMap Prod.snd = sorted
  dsimp only [rows]
  rw [attachPairKeyCodes_val]
  simpa only [List.map_flatMap,List.map_map,Function.comp_def,List.map_id,List.map_id'] using h

theorem groupPairKeys_keys {α : Type} {k l : ℕ}
    (first : α → Fin k) (second : α → Fin l) (xs : List α) :
    ((groupPairKeys first second xs).val.map Prod.fst).Nodup := by
  let shift := (wordClog l).val
  have hb : l ≤ 2^shift := by
    rw [show shift = Nat.clog 2 l from wordClog_correct l]
    exact Nat.le_pow_clog (by decide) l
  exact stableSortedGroups_keys _ (attachSortedPairKeyCodes_sorted first second shift hb xs)

/-- Sorting does not disturb a joint key's input order, and grouping does
not disturb the sorted subsequence. Thus members retain the supplied
preorder, without sorting each family independently. -/
theorem groupPairKeys_members {α : Type} {k l : ℕ}
    (first : α → Fin k) (second : α → Fin l) (xs : List α)
    (group : ℕ × List α) (hg : group ∈ (groupPairKeys first second xs).val)
    (representative : α)
    (hkey : group.1 = pairKeyCode first second (Nat.clog 2 l) representative) :
    group.2 = (xs.filter fun a => decide (first a = first representative)).filter
      (fun a => decide (second a = second representative)) := by
  let shift := (wordClog l).val
  let sorted := (pairCountingSort first second xs).val
  let rows := (attachPairKeyCodes first second shift sorted).val
  have hb : l ≤ 2^shift := by
    rw [show shift = Nat.clog 2 l from wordClog_correct l]
    exact Nat.le_pow_clog (by decide) l
  have hg' : group ∈ (stableSortedGroups rows).val := hg
  have hm := stableSortedGroups_members rows
    (attachSortedPairKeyCodes_sorted first second shift hb xs) group hg'
  have hkey' : group.1 = pairKeyCode first second shift representative := by
    rw [show shift = Nat.clog 2 l from wordClog_correct l]
    exact hkey
  change group.2 = (rows.filter fun a => decide (a.1=group.1)).map Prod.snd at hm
  dsimp only [rows] at hm
  rw [attachPairKeyCodes_val] at hm
  simp only [List.filter_map,List.map_map,Function.comp_def,List.map_id,List.map_id'] at hm
  rw [hkey'] at hm
  have hfilter : sorted.filter (fun a => decide
      (pairKeyCode first second shift a = pairKeyCode first second shift representative)) =
      (sorted.filter fun a => decide (first a = first representative)).filter
        (fun a => decide (second a = second representative)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a ha
    simp only [pairKeyCode_eq_iff first second shift hb a representative]
    by_cases h1 : first a = first representative <;>
      by_cases h2 : second a = second representative <;> simp [h1,h2]
  rw [hfilter] at hm
  exact hm.trans (pairCountingSort_stable first second xs (first representative) (second representative))

theorem groupPairKeys_nonempty {α : Type} {k l : ℕ}
    (first : α → Fin k) (second : α → Fin l) (xs : List α)
    (group : ℕ × List α) (hg : group ∈ (groupPairKeys first second xs).val) :
    group.2 ≠ [] := stableSortedGroups_nonempty _ group hg

theorem groupPairKeys_code_of_mem {α : Type} {k l : ℕ}
    (first : α → Fin k) (second : α → Fin l) (xs : List α)
    (group : ℕ × List α) (hg : group ∈ (groupPairKeys first second xs).val)
    (representative : α) (hr : representative ∈ group.2) :
    group.1 = pairKeyCode first second (Nat.clog 2 l) representative := by
  let shift := (wordClog l).val
  let sorted := (pairCountingSort first second xs).val
  let rows := (attachPairKeyCodes first second shift sorted).val
  have hb : l ≤ 2^shift := by
    rw [show shift = Nat.clog 2 l from wordClog_correct l]
    exact Nat.le_pow_clog (by decide) l
  have hm := stableSortedGroups_members rows
    (attachSortedPairKeyCodes_sorted first second shift hb xs) group hg
  rw [hm] at hr
  obtain ⟨row,hrow,he⟩ := List.mem_map.mp hr
  obtain ⟨hrow,hkey⟩ := List.mem_filter.mp hrow
  dsimp only [rows] at hrow
  rw [attachPairKeyCodes_val] at hrow
  obtain ⟨a,ha,hea⟩ := List.mem_map.mp hrow
  rw [← hea] at hkey he
  dsimp only at he
  subst a
  have hk : pairKeyCode first second shift representative = group.1 := of_decide_eq_true hkey
  rw [show shift = Nat.clog 2 l from wordClog_correct l] at hk
  exact hk.symm

end SSSP.Primitives
