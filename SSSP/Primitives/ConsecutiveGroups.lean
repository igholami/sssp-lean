import SSSP.Model.CostModel
import SSSP.Primitives.SearchSelect
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

def groupSortedAux {Key α : Type} [DecidableEq Key] :
    List (Key × α) → Option (Key × List α) → List (Key × List α) → Comp (List (Key × List α))
  | [], none, acc => Comp.pure acc
  | [], some g, acc => Comp.emit .arrayWrite (g :: acc)
  | (k, x) :: rest, none, acc =>
    Comp.bind (Comp.emit .arrayWrite (some (k,[x]))) fun current =>
      groupSortedAux rest current acc
  | (k, x) :: rest, some (curK, curXs), acc =>
    Comp.bind (Comp.emit .wordCmp (decide (curK = k))) fun same =>
      Comp.bind (Comp.emit .branch same) fun same =>
        if same then
          Comp.bind (Comp.emit .arrayWrite (some (curK,x :: curXs))) fun current =>
            groupSortedAux rest current acc
        else
          Comp.bind (Comp.emitN .arrayWrite 2 (some (k,[x]),(curK,curXs)::acc)) fun state =>
            groupSortedAux rest state.1 state.2

theorem groupSortedAux_spec {Key : Type} [LinearOrder Key] {α : Type} :
    ∀ (xs : List (Key × α)) (cur : Option (Key × List α)) (acc : List (Key × List α)),
      xs.Pairwise (fun a b => a.1 ≤ b.1) →
      (acc.map Prod.fst).Nodup →
      (∀ g ∈ acc, ∀ p ∈ xs, g.1 < p.1) →
      (match cur with
        | none => True
        | some (ck, _) => (∀ g ∈ acc, g.1 < ck) ∧ (∀ p ∈ xs, ck ≤ p.1)) →
      let res := (groupSortedAux xs cur acc).val
      (res.map Prod.fst).Nodup ∧
      (res.map (fun g => g.2.length)).sum =
        (acc.map (fun g => g.2.length)).sum +
        (match cur with | none => 0 | some (_, c) => c.length) + xs.length ∧
      (∀ p : Key × α,
        (∃ g ∈ res, g.1 = p.1 ∧ p.2 ∈ g.2) ↔
        p ∈ xs ∨ (∃ g ∈ acc, g.1 = p.1 ∧ p.2 ∈ g.2) ∨
        (match cur with | none => False | some (ck, c) => ck = p.1 ∧ p.2 ∈ c)) ∧
      (groupSortedAux xs cur acc).cost ≤ 4*xs.length+1 := by
  intro xs
  induction xs with
  | nil =>
    intro cur acc _ hnd _ hcur
    cases cur with
    | none =>
      simp only [groupSortedAux, Comp.pure_val, Comp.pure_cost, Comp.emit_val,Comp.emit_cost,List.length_nil]
      exact ⟨hnd, by simp, fun p => by simp, by omega⟩
    | some g =>
      rcases g with ⟨ck, c⟩
      simp only [groupSortedAux, Comp.pure_val, Comp.pure_cost, Comp.emit_val,Comp.emit_cost,List.length_nil]
      have hnd' : ((ck, c) :: acc |>.map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem
        obtain ⟨g', hg', hgeq⟩ := List.mem_map.mp hmem
        dsimp only at hgeq
        have hlt := hcur.1 g' hg'
        rw [hgeq] at hlt
        exact lt_irrefl ck hlt
      refine ⟨hnd', ?_, fun p => ?_, by omega⟩
      · simp [add_comm]
      · simp only [List.not_mem_nil, false_or, List.mem_cons]
        constructor
        · rintro ⟨g', rfl | hg', h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl ⟨g', hg', h1, h2⟩
        · rintro (⟨g', hg', h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨g', Or.inr hg', h1, h2⟩
          · exact ⟨(ck, c), Or.inl rfl, h1, h2⟩
  | cons q rest ih =>
    intro cur acc hpair hnd hacc_lt hcur
    rcases q with ⟨qk, qx⟩
    obtain ⟨hq_le, hrest_pair⟩ := List.pairwise_cons.mp hpair
    cases cur with
    | none =>
      unfold groupSortedAux
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, Comp.emitN_cost,Comp.emitN_val,decide_eq_true_eq,List.length_cons]
      have hih := ih (some (qk, [qx])) acc hrest_pair hnd
        (fun g hg p hp => hacc_lt g hg p (List.mem_cons_of_mem _ hp))
        ⟨fun g hg => hacc_lt g hg (qk, qx) (List.mem_cons_self ..), hq_le⟩
      refine ⟨hih.1, ?_, fun p => ?_, by omega⟩
      · have hs := hih.2.1; simp only [List.length_singleton] at hs; omega
      · rw [hih.2.2.1 p]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (hr | ha | ⟨h1, h2⟩)
          · exact Or.inl (Or.inr hr)
          · exact Or.inr ha
          · exact Or.inl (Or.inl (Prod.ext h1.symm h2))
        · rintro ((rfl | hr) | ha)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl hr
          · exact Or.inr (Or.inl ha)
    | some g =>
      rcases g with ⟨ck, c⟩
      unfold groupSortedAux
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, Comp.emitN_cost,Comp.emitN_val,decide_eq_true_eq,List.length_cons]
      by_cases hsame : ck = qk
      · rw [if_pos hsame]
        simp only [Comp.bind_val',Comp.bind_cost',Comp.emit_val,Comp.emit_cost,Comp.emitN_val,Comp.emitN_cost]
        have hih := ih (some (ck, qx :: c)) acc hrest_pair hnd
          (fun g hg p hp => hacc_lt g hg p (List.mem_cons_of_mem _ hp))
          ⟨hcur.1, fun p hp => hsame ▸ hq_le p hp⟩
        refine ⟨hih.1, ?_, fun p => ?_, by omega⟩
        · have hs := hih.2.1; simp only [List.length_cons] at hs; omega
        · rw [hih.2.2.1 p]
          simp only [List.mem_cons]
          constructor
          · rintro (hr | ha | ⟨h1, rfl | h2⟩)
            · exact Or.inl (Or.inr hr)
            · exact Or.inr (Or.inl ha)
            · exact Or.inl (Or.inl (Prod.ext (h1.symm.trans hsame) rfl))
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · rintro ((rfl | hr) | ha | ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨hsame, Or.inl rfl⟩)
            · exact Or.inl hr
            · exact Or.inr (Or.inl ha)
            · exact Or.inr (Or.inr ⟨h1, Or.inr h2⟩)
      · rw [if_neg hsame]
        simp only [Comp.bind_val',Comp.bind_cost',Comp.emit_val,Comp.emit_cost,Comp.emitN_val,Comp.emitN_cost]
        have hck_lt : ck < qk := lt_of_le_of_ne (hcur.2 (qk, qx) (List.mem_cons_self ..)) hsame
        have hnd' : (((ck, c) :: acc).map Prod.fst).Nodup := by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          intro hmem
          obtain ⟨g', hg', hgeq⟩ := List.mem_map.mp hmem
          dsimp only at hgeq
          have hlt := hcur.1 g' hg'
          rw [hgeq] at hlt
          exact lt_irrefl ck hlt
        have hih := ih (some (qk, [qx])) ((ck, c) :: acc) hrest_pair hnd'
          (fun g hg p hp => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact lt_of_lt_of_le hck_lt (hq_le p hp)
            · exact hacc_lt g hg' p (List.mem_cons_of_mem _ hp))
          ⟨fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact hck_lt
            · exact lt_trans (hcur.1 g hg') hck_lt,
           hq_le⟩
        refine ⟨hih.1, ?_, fun p => ?_, by omega⟩
        · have hs := hih.2.1; simp only [List.map_cons, List.sum_cons, List.length_singleton] at hs; omega
        · rw [hih.2.2.1 p]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (hr | ⟨g', rfl | hg', h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl (Or.inr hr)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
            · exact Or.inr (Or.inl ⟨g', hg', h1, h2⟩)
            · exact Or.inl (Or.inl (Prod.ext h1.symm h2))
          · rintro ((rfl | hr) | ⟨g', hg', h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inl hr
            · exact Or.inr (Or.inl ⟨g', Or.inr hg', h1, h2⟩)
            · exact Or.inr (Or.inl ⟨(ck, c), Or.inl rfl, h1, h2⟩)


def groupedContents {Key α : Type} (groups : List (Key × List α)) : List (Key × α) :=
  groups.reverse.flatMap fun g => g.2.reverse.map fun a => (g.1,a)

def currentContents {Key α : Type} : Option (Key × List α) → List (Key × α)
  | none => []
  | some (key,values) => values.reverse.map fun a => (key,a)

theorem groupSortedAux_contents {Key α : Type} [DecidableEq Key]
    (xs : List (Key × α)) (cur : Option (Key × List α)) (acc : List (Key × List α)) :
    groupedContents (groupSortedAux xs cur acc).val =
      groupedContents acc ++ currentContents cur ++ xs := by
  induction xs generalizing cur acc with
  | nil =>
    cases cur with
    | none => simp [groupSortedAux,currentContents]
    | some g =>
      rcases g with ⟨key,values⟩
      simp [groupSortedAux,Comp.emit_val,groupedContents,currentContents,List.flatMap_append]
  | cons item xs ih =>
    rcases item with ⟨key,value⟩
    cases cur with
    | none =>
      simp [groupSortedAux,Comp.bind_val',Comp.emit_val,ih,currentContents,List.append_assoc]
    | some g =>
      rcases g with ⟨ck,values⟩
      simp only [groupSortedAux,Comp.bind_val',Comp.emit_val,Comp.emitN_val,decide_eq_true_eq]
      split_ifs with hk
      · simp only [Comp.bind_val',Comp.emit_val]
        rw [ih]
        simp [hk,currentContents,List.append_assoc]
      · simp only [Comp.bind_val',Comp.emitN_val]
        rw [ih]
        simp [groupedContents,currentContents,List.flatMap_append,List.append_assoc]

theorem groupSortedAux_length {Key α : Type} [DecidableEq Key]
    (xs : List (Key × α)) (cur : Option (Key × List α)) (acc : List (Key × List α)) :
    (groupSortedAux xs cur acc).val.length ≤
      acc.length+(match cur with | none => 0 | some _ => 1)+xs.length := by
  induction xs generalizing cur acc with
  | nil => cases cur <;> simp [groupSortedAux]
  | cons item xs ih =>
    rcases item with ⟨key,value⟩
    cases cur with
    | none =>
      have h := ih (some (key,[value])) acc
      simp only [groupSortedAux,Comp.bind_val',Comp.emit_val,List.length_cons]
      dsimp only at h
      omega
    | some g =>
      rcases g with ⟨ck,values⟩
      by_cases hk : ck = key
      · subst ck
        have h := ih (some (key,value::values)) acc
        simp [groupSortedAux,Comp.bind_val',Comp.emit_val]
        dsimp only at h
        omega
      · have h := ih (some (key,[value])) ((ck,values)::acc)
        simp only [groupSortedAux,Comp.bind_val',Comp.emit_val,Comp.emitN_val,decide_eq_true_eq,hk,ite_false,List.length_cons]
        dsimp only [List.length_cons] at h
        omega

def restoreGroupedMembers {Key α : Type} :
    List (Key × List α) → List (Key × List α) → Comp (List (Key × List α))
  | [], acc => Comp.pure acc
  | (key,members) :: rest, acc =>
    Comp.bind (reverseComp members) fun ordered =>
      Comp.bind (Comp.emit .arrayWrite ((key,ordered)::acc)) fun next =>
        restoreGroupedMembers rest next

theorem restoreGroupedMembers_val {Key α : Type}
    (groups acc : List (Key × List α)) :
    (restoreGroupedMembers groups acc).val =
      (groups.map fun g => (g.1,g.2.reverse)).reverse ++ acc := by
  induction groups generalizing acc with
  | nil => rfl
  | cons g groups ih =>
    rcases g with ⟨key,members⟩
    simp [restoreGroupedMembers,Comp.bind_val',Comp.emit_val,reverseComp,ih,List.append_assoc]

theorem restoreGroupedMembers_cost {Key α : Type}
    (groups acc : List (Key × List α)) :
    (restoreGroupedMembers groups acc).cost =
      (groups.map fun g => g.2.length).sum+groups.length := by
  induction groups generalizing acc with
  | nil => rfl
  | cons g groups ih =>
    rcases g with ⟨key,members⟩
    simp [restoreGroupedMembers,Comp.bind_cost',Comp.emit_cost,reverseComp,ih]
    omega

theorem restoreGroupedMembers_contents {Key α : Type}
    (groups acc : List (Key × List α)) :
    (restoreGroupedMembers groups acc).val.flatMap
      (fun g => g.2.map fun a => (g.1,a)) =
      groupedContents groups ++ acc.flatMap (fun g => g.2.map fun a => (g.1,a)) := by
  rw [restoreGroupedMembers_val,List.flatMap_append]
  congr 1
  rw [← List.map_reverse,List.flatMap_map]
  rfl

/-- Stable grouping after the two word-key counting-sort passes. -/
def stableSortedGroups {Key α : Type} [DecidableEq Key] (xs : List (Key × α)) :
    Comp (List (Key × List α)) :=
  Comp.bind (groupSortedAux xs none []) fun raw => restoreGroupedMembers raw []

theorem stableSortedGroups_contents {Key α : Type} [DecidableEq Key] (xs : List (Key × α)) :
    (stableSortedGroups xs).val.flatMap (fun g => g.2.map fun a => (g.1,a)) = xs := by
  change (restoreGroupedMembers (groupSortedAux xs none []).val []).val.flatMap _ = xs
  rw [restoreGroupedMembers_contents,List.flatMap_nil,List.append_nil,groupSortedAux_contents]
  simp [groupedContents,currentContents]

theorem stableSortedGroups_cost {Key α : Type} [LinearOrder Key]
    (xs : List (Key × α)) (hsort : xs.Pairwise fun a b => a.1 ≤ b.1) :
    (stableSortedGroups xs).cost ≤ 6*xs.length+1 := by
  have h := groupSortedAux_spec xs none [] hsort (by simp) (by simp) trivial
  have hl := groupSortedAux_length xs none []
  have hr := restoreGroupedMembers_cost (groupSortedAux xs none []).val []
  have hsum := h.2.1
  have hc := h.2.2.2
  simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_add] at hsum hl
  simp only [stableSortedGroups,Comp.bind_cost']
  omega

theorem stableSortedGroups_keys {Key α : Type} [LinearOrder Key]
    (xs : List (Key × α)) (hsort : xs.Pairwise fun a b => a.1 ≤ b.1) :
    ((stableSortedGroups xs).val.map Prod.fst).Nodup := by
  have h := (groupSortedAux_spec xs none [] hsort (by simp) (by simp) trivial).1
  simp only [stableSortedGroups,Comp.bind_val',restoreGroupedMembers_val,List.append_nil,
    List.map_reverse,List.map_map,Function.comp_def]
  exact List.nodup_reverse.mpr h

theorem filter_groups_key {Key α : Type} [DecidableEq Key]
    (groups : List (Key × List α)) (hnd : (groups.map Prod.fst).Nodup)
    (group : Key × List α) (hg : group ∈ groups) :
    groups.filter (fun g => decide (g.1 = group.1)) = [group] := by
  induction groups with
  | nil => simp at hg
  | cons head rest ih =>
    obtain ⟨hne,htail⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hg with rfl | hg
    · have hempty : rest.filter (fun g => decide (g.1 = group.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro g hm
        simp only [decide_eq_true_eq]
        intro he
        exact hne (List.mem_map.mpr ⟨g,hm,he⟩)
      simp only [List.filter_cons,decide_true,ite_true,hempty]
    · have hdiff : head.1 ≠ group.1 := by
        intro he
        exact hne (List.mem_map.mpr ⟨group,hg,he.symm⟩)
      simpa [hdiff] using ih htail hg

theorem filter_flatten_groups {Key α : Type} [DecidableEq Key]
    (groups : List (Key × List α)) (key : Key) :
    ((groups.flatMap (fun g => g.2.map fun a => (g.1,a))).filter
      (fun item => decide (item.1 = key))).map Prod.snd =
      (groups.filter (fun g => decide (g.1 = key))).flatMap Prod.snd := by
  induction groups with
  | nil => rfl
  | cons g rest ih =>
    by_cases hk : g.1 = key <;>
      simp [List.filter_map,List.map_map,Function.comp_def,hk,ih]

/-- Every returned group's member array is the original key subsequence,
in its original order; duplicate keys cannot split into separate groups. -/
theorem stableSortedGroups_members {Key α : Type} [LinearOrder Key]
    (xs : List (Key × α)) (hsort : xs.Pairwise fun a b => a.1 ≤ b.1)
    (group : Key × List α) (hg : group ∈ (stableSortedGroups xs).val) :
    group.2 = (xs.filter fun item => decide (item.1 = group.1)).map Prod.snd := by
  have h := congrArg (fun items : List (Key × α) =>
    (items.filter fun item => decide (item.1 = group.1)).map Prod.snd)
    (stableSortedGroups_contents xs)
  rw [filter_flatten_groups,filter_groups_key _ (stableSortedGroups_keys xs hsort) group hg] at h
  simpa using h

theorem groupSortedAux_nonempty {Key α : Type} [DecidableEq Key]
    (xs : List (Key × α)) (cur : Option (Key × List α)) (acc : List (Key × List α))
    (hcur : match cur with | none => True | some g => g.2 ≠ [])
    (hacc : ∀ g ∈ acc, g.2 ≠ []) :
    ∀ g ∈ (groupSortedAux xs cur acc).val, g.2 ≠ [] := by
  induction xs generalizing cur acc with
  | nil =>
    cases cur with
    | none => exact hacc
    | some current =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hcur
      · exact hacc g hg
  | cons item xs ih =>
    rcases item with ⟨key,value⟩
    cases cur with
    | none =>
      simp only [groupSortedAux,Comp.bind_val',Comp.emit_val]
      exact ih _ _ (by simp) hacc
    | some current =>
      rcases current with ⟨ck,members⟩
      by_cases hk : ck = key
      · simp only [groupSortedAux,Comp.bind_val',Comp.emit_val,decide_eq_true_eq,hk,ite_true]
        exact ih _ _ (by simp) hacc
      · simp only [groupSortedAux,Comp.bind_val',Comp.emit_val,Comp.emitN_val,
          decide_eq_true_eq,hk,ite_false]
        apply ih _ _ (by simp)
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hcur
        · exact hacc g hg

theorem stableSortedGroups_nonempty {Key α : Type} [DecidableEq Key]
    (xs : List (Key × α)) (group : Key × List α) (hg : group ∈ (stableSortedGroups xs).val) :
    group.2 ≠ [] := by
  have hn := groupSortedAux_nonempty xs none [] trivial (by simp)
  simp only [stableSortedGroups,Comp.bind_val',restoreGroupedMembers_val,List.append_nil] at hg
  obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  intro hnil
  apply hn raw hr
  have h := congrArg List.reverse hnil
  simpa using h

end SSSP.Primitives
