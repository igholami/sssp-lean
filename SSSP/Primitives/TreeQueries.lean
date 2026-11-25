import SSSP.Model.CostModel
import SSSP.Model.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Lowest Common Ancestors and Level Ancestors (Section 3.4)

Formalizes:
- `RootedForest k`: parent-pointer rooted forest with well-founded depth,
  exact ancestors `ancestorUp`, `ancestorAt`, `IsAncestor`, `sameComponent`,
  and exact mathematical `lca`.
- Lemma 3.7 (`lem:lca-primitive`): Euler-tour + sign-string micro-tables +
  whole-block sparse table + floor-log table achieving `O(k)` preprocessing
  and `O(1)` LCA queries.
- Lemma 3.8 (`lem:marked-queries`): postorder residual-size marking,
  micro-tree shape tables on unmarked components of size `< B`,
  power-of-two jump pointers at marks, and upward-extended long-path ladders,
  achieving `O(k)` preprocessing and `O(1)` level-ancestor queries.
- Lemma 3.9 (`lem:trees`): combined `TreeQueryIndex` bundling LCA and LA.
-/

set_option autoImplicit false

namespace SSSP.Primitives

open SSSP.Model

/-! ## Helper List Lemmas -/

private theorem map_attach_eq {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1

private theorem flatMap_attach_eq {α β : Type*} (l : List α) (f : α → List β) :
    (l.attach.flatMap fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    congr 1

private theorem sum_map_eq_toFinset_sum {α : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have hnot : a ∉ rest.toFinset := by simpa using hnd.1
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert hnot, ih hnd.2]

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-! ## Section 1: Rooted Forests, Ancestors, and Mathematical LCA -/

/-- A rooted forest on `k` vertices given by a parent function and a consistent
depth function (which enforces acyclicity). -/
structure RootedForest (k : ℕ) where
  parent : Fin k → Option (Fin k)
  depth : Fin k → ℕ
  depth_root : ∀ v, parent v = none → depth v = 0
  depth_parent : ∀ v p, parent v = some p → depth v = depth p + 1

namespace RootedForest

variable {k : ℕ} (F : RootedForest k)

/-- Walk `t` edges upward from `v` (remaining at the root once reached). -/
def ancestorUp (v : Fin k) : ℕ → Fin k
  | 0 => v
  | t + 1 =>
    match F.parent v with
    | none => v
    | some p => ancestorUp p t

@[simp] theorem ancestorUp_zero (v : Fin k) : F.ancestorUp v 0 = v := rfl

theorem ancestorUp_root {v : Fin k} (hv : F.parent v = none) :
    ∀ t, F.ancestorUp v t = v
  | 0 => rfl
  | t + 1 => by simp [ancestorUp, hv]

theorem ancestorUp_parent {v p : Fin k} (hp : F.parent v = some p) (t : ℕ) :
    F.ancestorUp v (t + 1) = F.ancestorUp p t := by
  simp [ancestorUp, hp]

theorem ancestorUp_add (v : Fin k) (t₁ t₂ : ℕ) :
    F.ancestorUp (F.ancestorUp v t₁) t₂ = F.ancestorUp v (t₁ + t₂) := by
  induction t₁ generalizing v with
  | zero => simp [ancestorUp]
  | succ t₁ ih =>
    cases hp : F.parent v with
    | none =>
      rw [F.ancestorUp_root hp (t₁ + 1), F.ancestorUp_root hp t₂, F.ancestorUp_root hp]
    | some p =>
      rw [F.ancestorUp_parent hp, Nat.succ_add, F.ancestorUp_parent hp, ih p]

theorem depth_ancestorUp (v : Fin k) (t : ℕ) :
    F.depth (F.ancestorUp v t) = F.depth v - t := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    cases hp : F.parent v with
    | none =>
      simp [ancestorUp, hp, F.depth_root v hp]
    | some p =>
      rw [F.ancestorUp_parent hp, ih p, F.depth_parent v p hp]
      omega

theorem parent_ancestorUp_depth (v : Fin k) :
    F.parent (F.ancestorUp v (F.depth v)) = none := by
  cases hp : F.parent (F.ancestorUp v (F.depth v)) with
  | none => rfl
  | some p =>
    have h1 := F.depth_parent _ p hp
    have h2 := F.depth_ancestorUp v (F.depth v)
    omega

theorem depth_lt (v : Fin k) : F.depth v < k := by
  let f : Fin (F.depth v + 1) → Fin k := fun i => F.ancestorUp v i.val
  have hf : Function.Injective f := by
    intro i j hij
    have hd : F.depth (f i) = F.depth (f j) := congrArg F.depth hij
    simp only [f, F.depth_ancestorUp] at hd
    ext; omega
  have hcard : Fintype.card (Fin (F.depth v + 1)) ≤ Fintype.card (Fin k) :=
    Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

/-- The ancestor of `v` at target depth `d` (valid for `d ≤ F.depth v`). -/
def ancestorAt (v : Fin k) (d : ℕ) : Fin k :=
  F.ancestorUp v (F.depth v - d)

theorem depth_ancestorAt {v : Fin k} {d : ℕ} (hd : d ≤ F.depth v) :
    F.depth (F.ancestorAt v d) = d := by
  unfold ancestorAt
  rw [F.depth_ancestorUp]
  omega

@[simp] theorem ancestorAt_depth (v : Fin k) : F.ancestorAt v (F.depth v) = v := by
  simp [ancestorAt]

theorem ancestorAt_ancestorAt {v : Fin k} {d₁ d₂ : ℕ}
    (h12 : d₁ ≤ d₂) (h2 : d₂ ≤ F.depth v) :
    F.ancestorAt (F.ancestorAt v d₂) d₁ = F.ancestorAt v d₁ := by
  unfold ancestorAt
  rw [F.depth_ancestorUp, F.ancestorUp_add]
  congr 1; omega

theorem ancestorAt_parent {v p : Fin k} (hp : F.parent v = some p)
    {d : ℕ} (hd : d ≤ F.depth p) :
    F.ancestorAt v d = F.ancestorAt p d := by
  unfold ancestorAt
  have hdv := F.depth_parent v p hp
  have hsub : F.depth v - d = (F.depth p - d) + 1 := by omega
  rw [hsub, F.ancestorUp_parent hp]

/-- The root of `v`'s tree component. -/
def rootOf (v : Fin k) : Fin k := F.ancestorAt v 0

theorem parent_rootOf (v : Fin k) : F.parent (F.rootOf v) = none := by
  unfold rootOf ancestorAt
  simpa using F.parent_ancestorUp_depth v

theorem depth_rootOf (v : Fin k) : F.depth (F.rootOf v) = 0 :=
  F.depth_root _ (F.parent_rootOf v)

theorem rootOf_parent {v p : Fin k} (hp : F.parent v = some p) :
    F.rootOf v = F.rootOf p :=
  F.ancestorAt_parent hp (Nat.zero_le _)

theorem rootOf_ancestorUp (v : Fin k) (t : ℕ) :
    F.rootOf (F.ancestorUp v t) = F.rootOf v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    cases hp : F.parent v with
    | none => simp [ancestorUp, hp]
    | some p => rw [F.ancestorUp_parent hp, ih p, F.rootOf_parent hp]

/-- `a` is an ancestor of `v` in the rooted forest `F`. -/
def IsAncestor (a v : Fin k) : Prop :=
  F.depth a ≤ F.depth v ∧ F.ancestorAt v (F.depth a) = a

instance : DecidableRel F.IsAncestor := fun a v =>
  inferInstanceAs (Decidable (F.depth a ≤ F.depth v ∧ F.ancestorAt v (F.depth a) = a))

theorem isAncestor_refl (v : Fin k) : F.IsAncestor v v :=
  ⟨le_refl _, F.ancestorAt_depth v⟩

theorem isAncestor_antisymm {a b : Fin k} (h1 : F.IsAncestor a b) (h2 : F.IsAncestor b a) :
    a = b := by
  have hd : F.depth a = F.depth b := le_antisymm h1.1 h2.1
  have := h1.2
  rw [hd, F.ancestorAt_depth] at this
  exact this.symm

theorem isAncestor_trans {a b c : Fin k} (hab : F.IsAncestor a b) (hbc : F.IsAncestor b c) :
    F.IsAncestor a c := by
  refine ⟨le_trans hab.1 hbc.1, ?_⟩
  rw [← F.ancestorAt_ancestorAt hab.1 hbc.1, hbc.2]
  exact hab.2

theorem isAncestor_ancestorUp (v : Fin k) (t : ℕ) :
    F.IsAncestor (F.ancestorUp v t) v := by
  refine ⟨by rw [F.depth_ancestorUp]; omega, ?_⟩
  unfold ancestorAt
  rw [F.depth_ancestorUp]
  by_cases ht : t ≤ F.depth v
  · have : F.depth v - (F.depth v - t) = t := by omega
    rw [this]
  · have h0 : F.depth v - t = 0 := by omega
    rw [h0, Nat.sub_zero]
    have h1 : t = F.depth v + (t - F.depth v) := by omega
    conv_rhs => rw [h1, ← F.ancestorUp_add]
    rw [F.ancestorUp_root (F.parent_ancestorUp_depth v)]

theorem isAncestor_ancestorAt {v : Fin k} {d : ℕ} (_hd : d ≤ F.depth v) :
    F.IsAncestor (F.ancestorAt v d) v :=
  F.isAncestor_ancestorUp v (F.depth v - d)

theorem isAncestor_iff_ancestorUp (a v : Fin k) :
    F.IsAncestor a v ↔ ∃ t ≤ F.depth v, F.ancestorUp v t = a := by
  constructor
  · rintro ⟨hd, heq⟩
    exact ⟨F.depth v - F.depth a, by omega, heq⟩
  · rintro ⟨t, _, rfl⟩
    exact F.isAncestor_ancestorUp v t

theorem isAncestor_parent {v p : Fin k} (hp : F.parent v = some p) :
    F.IsAncestor p v := by
  have h1 : F.ancestorUp v 1 = p := by simp [ancestorUp, hp]
  rw [← h1]
  exact F.isAncestor_ancestorUp v 1

theorem isAncestor_of_eq_depth {a b v : Fin k}
    (ha : F.IsAncestor a v) (hb : F.IsAncestor b v) (hd : F.depth a = F.depth b) :
    a = b := by
  rw [← ha.2, hd, hb.2]

theorem isAncestor_of_parent_ne {a v p : Fin k} (hp : F.parent v = some p)
    (ha : F.IsAncestor a v) (hne : a ≠ v) :
    F.IsAncestor a p := by
  have hdv := F.depth_parent v p hp
  have hlt : F.depth a < F.depth v := by
    rcases lt_or_eq_of_le ha.1 with h | h
    · exact h
    · exfalso; apply hne
      have := ha.2; rw [h, F.ancestorAt_depth] at this; exact this.symm
  have hle : F.depth a ≤ F.depth p := by omega
  refine ⟨hle, ?_⟩
  rw [← F.ancestorAt_parent hp hle]
  exact ha.2

theorem isAncestor_rootOf (v : Fin k) : F.IsAncestor (F.rootOf v) v :=
  F.isAncestor_ancestorAt (Nat.zero_le _)

theorem rootOf_eq_of_isAncestor {a v : Fin k} (h : F.IsAncestor a v) :
    F.rootOf v = F.rootOf a := by
  rw [← h.2]
  exact (F.rootOf_ancestorUp v _).symm

/-- Two vertices belong to the same tree component iff they share the same root. -/
def sameComponent (u v : Fin k) : Prop := F.rootOf u = F.rootOf v

instance : DecidableRel F.sameComponent := fun u v =>
  inferInstanceAs (Decidable (F.rootOf u = F.rootOf v))

theorem sameComponent_iff_exists_common (u v : Fin k) :
    F.sameComponent u v ↔ ∃ a, F.IsAncestor a u ∧ F.IsAncestor a v := by
  constructor
  · intro h
    refine ⟨F.rootOf u, F.isAncestor_rootOf u, ?_⟩
    rw [h]; exact F.isAncestor_rootOf v
  · rintro ⟨a, hau, hav⟩
    unfold sameComponent
    rw [F.rootOf_eq_of_isAncestor hau, F.rootOf_eq_of_isAncestor hav]

/-- The set of depths at which `u` and `v` share a common ancestor. -/
def commonDepths (u v : Fin k) : Finset ℕ :=
  (Finset.range (min (F.depth u) (F.depth v) + 1)).filter
    (fun d => F.ancestorAt u d = F.ancestorAt v d)

theorem zero_mem_commonDepths {u v : Fin k} (h : F.sameComponent u v) :
    0 ∈ F.commonDepths u v := by
  simp only [commonDepths, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.succ_pos _, h⟩

/-- Exact mathematical lowest common ancestor: the common ancestor of greatest
depth when `u` and `v` are in the same tree, and `none` otherwise. -/
def lca (u v : Fin k) : Option (Fin k) :=
  if h : F.sameComponent u v then
    some (F.ancestorAt u ((F.commonDepths u v).max' ⟨0, F.zero_mem_commonDepths h⟩))
  else none

theorem lca_eq_none_iff (u v : Fin k) :
    F.lca u v = none ↔ ¬ F.sameComponent u v := by
  unfold lca
  split_ifs with h <;> simp [h]

theorem lca_is_common_ancestor {u v w : Fin k} (hw : F.lca u v = some w) :
    F.IsAncestor w u ∧ F.IsAncestor w v := by
  unfold lca at hw
  split_ifs at hw with h
  injection hw with hw
  subst hw
  set d := (F.commonDepths u v).max' ⟨0, F.zero_mem_commonDepths h⟩
  have hd_mem : d ∈ F.commonDepths u v := Finset.max'_mem _ _
  simp only [commonDepths, Finset.mem_filter, Finset.mem_range] at hd_mem
  have hdu : d ≤ F.depth u := by omega
  have hdv : d ≤ F.depth v := by omega
  refine ⟨F.isAncestor_ancestorAt hdu, ?_⟩
  rw [hd_mem.2]
  exact F.isAncestor_ancestorAt hdv

theorem lca_greatest_depth {u v w : Fin k} (hw : F.lca u v = some w) :
    ∀ a, F.IsAncestor a u → F.IsAncestor a v → F.depth a ≤ F.depth w := by
  unfold lca at hw
  split_ifs at hw with h
  injection hw with hw
  subst hw
  set d := (F.commonDepths u v).max' ⟨0, F.zero_mem_commonDepths h⟩
  have hd_mem : d ∈ F.commonDepths u v := Finset.max'_mem _ _
  simp only [commonDepths, Finset.mem_filter, Finset.mem_range] at hd_mem
  have hdu : d ≤ F.depth u := by omega
  rw [F.depth_ancestorAt hdu]
  intro a hau hav
  have ha_mem : F.depth a ∈ F.commonDepths u v := by
    simp only [commonDepths, Finset.mem_filter, Finset.mem_range]
    have h1 := hau.1; have h2 := hav.1
    refine ⟨by omega, ?_⟩
    rw [hau.2, hav.2]
  exact Finset.le_max' _ _ ha_mem

theorem lca_isAncestor_of_common {u v w : Fin k} (hw : F.lca u v = some w)
    {a : Fin k} (hau : F.IsAncestor a u) (hav : F.IsAncestor a v) :
    F.IsAncestor a w := by
  have hwu := (F.lca_is_common_ancestor hw).1
  have hle : F.depth a ≤ F.depth w := F.lca_greatest_depth hw a hau hav
  refine ⟨hle, ?_⟩
  rw [← hwu.2, F.ancestorAt_ancestorAt hle hwu.1]
  exact hau.2

theorem lca_unique {u v w : Fin k}
    (hwu : F.IsAncestor w u) (hwv : F.IsAncestor w v)
    (hmax : ∀ a, F.IsAncestor a u → F.IsAncestor a v → F.depth a ≤ F.depth w) :
    F.lca u v = some w := by
  have hsame : F.sameComponent u v :=
    (F.sameComponent_iff_exists_common u v).mpr ⟨w, hwu, hwv⟩
  cases h : F.lca u v with
  | none => exact absurd ((F.lca_eq_none_iff u v).mp h) (not_not.mpr hsame)
  | some w' =>
    have hw' := F.lca_is_common_ancestor h
    have h1 : F.depth w' ≤ F.depth w := hmax w' hw'.1 hw'.2
    have h2 : F.depth w ≤ F.depth w' := F.lca_greatest_depth h w hwu hwv
    have heq : w' = w := F.isAncestor_of_eq_depth hw'.1 hwu (le_antisymm h1 h2)
    rw [heq]

theorem lca_comm (u v : Fin k) : F.lca u v = F.lca v u := by
  cases h : F.lca u v with
  | none =>
    have hns := (F.lca_eq_none_iff u v).mp h
    exact ((F.lca_eq_none_iff v u).mpr (fun hs => hns hs.symm)).symm
  | some w =>
    have hw := F.lca_is_common_ancestor h
    symm
    exact F.lca_unique hw.2 hw.1 (fun a hav hau => F.lca_greatest_depth h a hau hav)

theorem lca_self (u : Fin k) : F.lca u u = some u :=
  F.lca_unique (F.isAncestor_refl u) (F.isAncestor_refl u) (fun _ ha _ => ha.1)

/-! ### Augmentation by a common root -/

/-- Augment a forest on `k` vertices with a common root at `Fin.last k`,
yielding a single-rooted tree on `k + 1` vertices. -/
def augment (F : RootedForest k) : RootedForest (k + 1) where
  parent := fun x =>
    if hx : x.val < k then
      match F.parent ⟨x.val, hx⟩ with
      | none => some (Fin.last k)
      | some p => some (Fin.castSucc p)
    else none
  depth := fun x =>
    if hx : x.val < k then F.depth ⟨x.val, hx⟩ + 1 else 0
  depth_root := by
    intro x hx
    by_cases hlt : x.val < k
    · simp only [hlt, ↓reduceDIte] at hx
      cases hfp : F.parent ⟨x.val, hlt⟩ <;> rw [hfp] at hx <;> cases hx
    · simp [hlt]
  depth_parent := by
    intro x p hp
    by_cases hlt : x.val < k
    · simp only [hlt, ↓reduceDIte] at hp ⊢
      cases hfp : F.parent ⟨x.val, hlt⟩ with
      | none =>
        rw [hfp] at hp
        injection hp with hp; subst hp
        have h0 := F.depth_root ⟨x.val, hlt⟩ hfp
        simp [h0]
      | some q =>
        rw [hfp] at hp
        injection hp with hp; subst hp
        have hq := F.depth_parent ⟨x.val, hlt⟩ q hfp
        have hqlt : (Fin.castSucc q).val < k := q.isLt
        simp only [hqlt, ↓reduceDIte]
        exact congrArg (· + 1) hq
    · simp [hlt] at hp

@[simp] theorem augment_parent_last : F.augment.parent (Fin.last k) = none := by
  simp [augment]

@[simp] theorem augment_depth_last : F.augment.depth (Fin.last k) = 0 := by
  simp [augment]

@[simp] theorem augment_depth_castSucc (v : Fin k) :
    F.augment.depth (Fin.castSucc v) = F.depth v + 1 := by
  simp [augment, v.isLt]

theorem augment_parent_castSucc_none {v : Fin k} (hv : F.parent v = none) :
    F.augment.parent (Fin.castSucc v) = some (Fin.last k) := by
  simp [augment, v.isLt, hv]

theorem augment_parent_castSucc_some {v p : Fin k} (hp : F.parent v = some p) :
    F.augment.parent (Fin.castSucc v) = some (Fin.castSucc p) := by
  simp [augment, v.isLt, hp]

theorem augment_ancestorUp_castSucc (v : Fin k) :
    ∀ t ≤ F.depth v, F.augment.ancestorUp (Fin.castSucc v) t = Fin.castSucc (F.ancestorUp v t)
  | 0, _ => rfl
  | t + 1, ht => by
    cases hp : F.parent v with
    | none =>
      have := F.depth_root v hp; omega
    | some p =>
      rw [F.augment.ancestorUp_parent (F.augment_parent_castSucc_some hp),
          F.ancestorUp_parent hp]
      have hdp := F.depth_parent v p hp
      exact augment_ancestorUp_castSucc p t (by omega)

theorem augment_ancestorAt_castSucc (v : Fin k) {d : ℕ} (hd : d ≤ F.depth v) :
    F.augment.ancestorAt (Fin.castSucc v) (d + 1) = Fin.castSucc (F.ancestorAt v d) := by
  unfold ancestorAt
  rw [F.augment_depth_castSucc]
  have hsub : F.depth v + 1 - (d + 1) = F.depth v - d := by omega
  rw [hsub]
  exact F.augment_ancestorUp_castSucc v (F.depth v - d) (by omega)

theorem augment_rootOf (x : Fin (k + 1)) : F.augment.rootOf x = Fin.last k := by
  have hp := F.augment.parent_rootOf x
  by_cases hlt : (F.augment.rootOf x).val < k
  · exfalso
    have hp' : (if hx : (F.augment.rootOf x).val < k then
        match F.parent ⟨(F.augment.rootOf x).val, hx⟩ with
        | none => some (Fin.last k)
        | some p => some (Fin.castSucc p)
      else none) = none := hp
    simp only [hlt, ↓reduceDIte] at hp'
    cases hfp : F.parent ⟨(F.augment.rootOf x).val, hlt⟩ <;> rw [hfp] at hp' <;> cases hp'
  · ext; simp only [Fin.val_last]; omega

theorem augment_isAncestor_last (x : Fin (k + 1)) :
    F.augment.IsAncestor (Fin.last k) x := by
  rw [← F.augment_rootOf x]
  exact F.augment.isAncestor_rootOf x

theorem augment_isAncestor_castSucc_iff (a v : Fin k) :
    F.augment.IsAncestor (Fin.castSucc a) (Fin.castSucc v) ↔ F.IsAncestor a v := by
  unfold IsAncestor
  simp only [F.augment_depth_castSucc, Nat.add_le_add_iff_right]
  constructor
  · rintro ⟨hd, heq⟩
    refine ⟨hd, ?_⟩
    rw [F.augment_ancestorAt_castSucc v hd] at heq
    exact Fin.castSucc_injective k heq
  · rintro ⟨hd, heq⟩
    refine ⟨hd, ?_⟩
    rw [F.augment_ancestorAt_castSucc v hd, heq]

theorem augment_lca_same (u v : Fin k) (h : F.sameComponent u v) :
    F.augment.lca (Fin.castSucc u) (Fin.castSucc v) = (F.lca u v).map Fin.castSucc := by
  cases hl : F.lca u v with
  | none => exact absurd ((F.lca_eq_none_iff u v).mp hl) (not_not.mpr h)
  | some w =>
    simp only [Option.map_some]
    have hw := F.lca_is_common_ancestor hl
    apply F.augment.lca_unique
    · exact (F.augment_isAncestor_castSucc_iff w u).mpr hw.1
    · exact (F.augment_isAncestor_castSucc_iff w v).mpr hw.2
    · intro a hau hav
      by_cases ha : a.val < k
      · let a' : Fin k := ⟨a.val, ha⟩
        have haeq : a = Fin.castSucc a' := by ext; rfl
        rw [haeq] at hau hav ⊢
        simp only [F.augment_depth_castSucc]
        have h1 := (F.augment_isAncestor_castSucc_iff a' u).mp hau
        have h2 := (F.augment_isAncestor_castSucc_iff a' v).mp hav
        have := F.lca_greatest_depth hl a' h1 h2
        omega
      · have hlast : a = Fin.last k := by ext; simp; omega
        rw [hlast, F.augment_depth_last]
        exact Nat.zero_le _

theorem augment_lca_diff (u v : Fin k) (h : ¬ F.sameComponent u v) :
    F.augment.lca (Fin.castSucc u) (Fin.castSucc v) = some (Fin.last k) := by
  apply F.augment.lca_unique (F.augment_isAncestor_last _) (F.augment_isAncestor_last _)
  intro a hau hav
  by_cases ha : a.val < k
  · exfalso
    let a' : Fin k := ⟨a.val, ha⟩
    have haeq : a = Fin.castSucc a' := by ext; rfl
    rw [haeq] at hau hav
    have h1 := (F.augment_isAncestor_castSucc_iff a' u).mp hau
    have h2 := (F.augment_isAncestor_castSucc_iff a' v).mp hav
    exact h ((F.sameComponent_iff_exists_common u v).mpr ⟨a', h1, h2⟩)
  · have hlast : a = Fin.last k := by ext; simp; omega
    rw [hlast]

end RootedForest

/-! ## Section 2: Children, Subtree Sizes, and Euler Tour -/

section TreeStructure

variable {n : ℕ} (T : RootedForest n)

/-- Ordered list of children of `v` in `T`. -/
def children (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun c => decide (T.parent c = some v))

theorem mem_children_iff (v c : Fin n) :
    c ∈ children T v ↔ T.parent c = some v := by
  simp [children]

theorem children_nodup (v : Fin n) : (children T v).Nodup :=
  (List.nodup_finRange n).filter _

theorem child_depth_lt {v c : Fin n} (hc : c ∈ children T v) :
    n - T.depth c < n - T.depth v := by
  have hp := (mem_children_iff T v c).mp hc
  have hd := T.depth_parent c v hp
  have hlt := T.depth_lt c
  omega

/-- Number of vertices in the subtree rooted at `v`. -/
def subtreeSize (v : Fin n) : ℕ :=
  1 + ((children T v).attach.map (fun x => subtreeSize x.1)).sum
termination_by n - T.depth v
decreasing_by exact child_depth_lt T x.2

theorem subtreeSize_eq (v : Fin n) :
    subtreeSize T v = 1 + ((children T v).map (subtreeSize T)).sum := by
  rw [subtreeSize, map_attach_eq]

theorem subtreeSize_pos (v : Fin n) : 1 ≤ subtreeSize T v := by
  rw [subtreeSize_eq]; omega

/-- Descendants of `v` as a `Finset`. -/
def descSet (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => T.IsAncestor v x)

theorem subtreeSize_eq_card_descSet (v : Fin n) :
    subtreeSize T v = (descSet T v).card := by
  rw [subtreeSize_eq]
  have hpart : descSet T v = insert v ((children T v).toFinset.biUnion (descSet T)) := by
    ext x
    simp only [descSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, List.mem_toFinset, mem_children_iff]
    constructor
    · intro hvx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        have hlt : T.depth v < T.depth x := by
          rcases lt_or_eq_of_le hvx.1 with h | h
          · exact h
          · exfalso; apply hxv
            have := hvx.2; rw [h, T.ancestorAt_depth] at this; exact this
        let c := T.ancestorAt x (T.depth v + 1)
        refine ⟨c, ?_, ?_⟩
        · have hc_anc : T.IsAncestor c x := T.isAncestor_ancestorAt (by omega)
          have hcd : T.depth c = T.depth v + 1 := T.depth_ancestorAt (by omega)
          cases hpc : T.parent c with
          | none => have := T.depth_root c hpc; omega
          | some p =>
            have hpd := T.depth_parent c p hpc
            have hp_anc : T.IsAncestor p x := T.isAncestor_trans (T.isAncestor_parent hpc) hc_anc
            have hpeq : p = v := T.isAncestor_of_eq_depth hp_anc hvx (by omega)
            rw [hpeq]
        · exact T.isAncestor_ancestorAt (by omega)
    · rintro (hxv | ⟨c, hpc, hcx⟩)
      · rw [hxv]; exact T.isAncestor_refl v
      · exact T.isAncestor_trans (T.isAncestor_parent hpc) hcx
  have hv_not_mem : v ∉ (children T v).toFinset.biUnion (descSet T) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, mem_children_iff, descSet,
      Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro c hpc hcv
    have := T.depth_parent c v hpc
    have := hcv.1
    omega
  have hdisj : Set.PairwiseDisjoint ((children T v).toFinset : Set (Fin n)) (descSet T) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_coe, List.mem_toFinset, mem_children_iff] at hc₁ hc₂
    simp only [descSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hd1 := T.depth_parent c₁ v hc₁
    have hd2 := T.depth_parent c₂ v hc₂
    exact hne (T.isAncestor_of_eq_depth hx₁ hx₂ (by omega))
  rw [hpart, Finset.card_insert_of_notMem hv_not_mem, Finset.card_biUnion hdisj]
  rw [add_comm 1]
  congr 1
  rw [sum_map_eq_toFinset_sum (children T v) (children_nodup T v)]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c ∈ children T v := List.mem_toFinset.mp hc
  exact subtreeSize_eq_card_descSet c
termination_by n - T.depth v
decreasing_by exact child_depth_lt T hc'

theorem subtreeSize_root_of_all_anc {r : Fin n} (hall : ∀ x, T.IsAncestor r x) :
    subtreeSize T r = n := by
  rw [subtreeSize_eq_card_descSet]
  have : descSet T r = Finset.univ := by
    ext x; simp [descSet, hall x]
  rw [this, Finset.card_univ, Fintype.card_fin]

/-! ### Euler Tour -/

/-- Depth-first Euler tour of the subtree rooted at `v`: starts at `v` and
records the reached endpoint after each edge traversal. -/
def eulerSubtree (v : Fin n) : List (Fin n) :=
  v :: ((children T v).attach.flatMap (fun x => eulerSubtree x.1 ++ [v]))
termination_by n - T.depth v
decreasing_by exact child_depth_lt T x.2

theorem eulerSubtree_eq (v : Fin n) :
    eulerSubtree T v = v :: ((children T v).flatMap (fun c => eulerSubtree T c ++ [v])) := by
  rw [eulerSubtree]
  exact congrArg (v :: ·) (flatMap_attach_eq (children T v) (fun c => eulerSubtree T c ++ [v]))

theorem eulerSubtree_ne_nil (v : Fin n) : eulerSubtree T v ≠ [] := by
  rw [eulerSubtree_eq]; simp

theorem eulerSubtree_head (v : Fin n) :
    (eulerSubtree T v).head (eulerSubtree_ne_nil T v) = v := by
  have heq := eulerSubtree_eq T v
  have : ∀ (l : List (Fin n)) (hne : l ≠ []) (rest : List (Fin n)), l = v :: rest → l.head hne = v := by
    intro l hne rest h; subst h; rfl
  exact this _ _ _ heq

theorem eulerSubtree_getLast (v : Fin n) :
    (eulerSubtree T v).getLast (eulerSubtree_ne_nil T v) = v := by
  have hgen : ∀ (cs : List (Fin n)) (hne : (v :: cs.flatMap (fun c => eulerSubtree T c ++ [v])) ≠ []),
      (v :: cs.flatMap (fun c => eulerSubtree T c ++ [v])).getLast hne = v := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro hne
      have hflat : (c :: rest).flatMap (fun x => eulerSubtree T x ++ [v]) =
          (eulerSubtree T c ++ [v]) ++ rest.flatMap (fun x => eulerSubtree T x ++ [v]) :=
        List.flatMap_cons
      have hne_cons : ((c :: rest).flatMap (fun x => eulerSubtree T x ++ [v])) ≠ [] := by
        rw [hflat]; simp
      rw [List.getLast_cons hne_cons]
      have hstep : ∀ (l : List (Fin n)) (hl : l ≠ []),
          l = (eulerSubtree T c ++ [v]) ++ rest.flatMap (fun x => eulerSubtree T x ++ [v]) →
          l.getLast hl = v := by
        intro l hl heq
        subst heq
        by_cases hr : rest = []
        · subst hr
          have h1 : (eulerSubtree T c ++ [v]) ++ [].flatMap (fun x => eulerSubtree T x ++ [v]) =
              eulerSubtree T c ++ [v] := by simp
          have h2 : ∀ (xs : List (Fin n)) (hxs : xs ≠ []), xs = eulerSubtree T c ++ [v] → xs.getLast hxs = v := by
            intro xs hxs hx; subst hx; exact List.getLast_append_singleton (l := eulerSubtree T c)
          exact h2 _ _ h1
        · have hne_r : rest.flatMap (fun x => eulerSubtree T x ++ [v]) ≠ [] := by
            cases rest with
            | nil => exact absurd rfl hr
            | cons c' rest' => simp
          rw [List.getLast_append_of_ne_nil _ hne_r]
          have := ih (by simp)
          rwa [List.getLast_cons hne_r] at this
      exact hstep _ hne_cons hflat
  have h2 : ∀ (l : List (Fin n)) (hl : l ≠ []),
      l = v :: (children T v).flatMap (fun c => eulerSubtree T c ++ [v]) → l.getLast hl = v := by
    intro l hl heq; subst heq; exact hgen (children T v) hl
  exact h2 _ (eulerSubtree_ne_nil T v) (eulerSubtree_eq T v)

theorem eulerSubtree_length (v : Fin n) :
    (eulerSubtree T v).length = 2 * subtreeSize T v - 1 := by
  rw [eulerSubtree_eq, subtreeSize_eq]
  simp only [List.length_cons, List.length_flatMap, List.length_append, List.length_singleton,
    List.length_nil, zero_add]
  have hmap : ((children T v).map (fun c => (eulerSubtree T c).length + 1)).sum =
      2 * ((children T v).map (subtreeSize T)).sum := by
    have hcongr : ∀ c ∈ children T v, (eulerSubtree T c).length + 1 = 2 * subtreeSize T c := by
      intro c hc
      have ih := eulerSubtree_length c
      have hpos := subtreeSize_pos T c
      omega
    have h1 : (children T v).map (fun c => (eulerSubtree T c).length + 1) =
        (children T v).map (fun c => 2 * subtreeSize T c) :=
      List.map_congr_left hcongr
    rw [h1]
    generalize children T v = cs
    induction cs with
    | nil => simp
    | cons a rest ihr => simp [ihr]; omega
  rw [hmap]
  omega
termination_by n - T.depth v
decreasing_by exact child_depth_lt T hc

theorem mem_eulerSubtree_iff (v x : Fin n) :
    x ∈ eulerSubtree T v ↔ T.IsAncestor v x := by
  rw [eulerSubtree_eq]
  simp only [List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil, or_false]
  constructor
  · rintro (hxv | ⟨c, hc, hxc | hxv⟩)
    · rw [hxv]; exact T.isAncestor_refl v
    · have hpc := (mem_children_iff T v c).mp hc
      have hcx : T.IsAncestor c x := (mem_eulerSubtree_iff c x).mp hxc
      exact T.isAncestor_trans (T.isAncestor_parent hpc) hcx
    · rw [hxv]; exact T.isAncestor_refl v
  · intro hvx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      have hlt : T.depth v < T.depth x := by
        rcases lt_or_eq_of_le hvx.1 with h | h
        · exact h
        · exfalso; apply hxv
          have := hvx.2; rw [h, T.ancestorAt_depth] at this; exact this
      let c := T.ancestorAt x (T.depth v + 1)
      have hc_anc : T.IsAncestor c x := T.isAncestor_ancestorAt (by omega)
      have hcd : T.depth c = T.depth v + 1 := T.depth_ancestorAt (by omega)
      have hpc : T.parent c = some v := by
        cases hpc' : T.parent c with
        | none => have := T.depth_root c hpc'; omega
        | some p =>
          have hpd := T.depth_parent c p hpc'
          have hp_anc := T.isAncestor_trans (T.isAncestor_parent hpc') hc_anc
          have hpeq := T.isAncestor_of_eq_depth hp_anc hvx (by omega)
          rw [hpeq]
      have hcmem : c ∈ children T v := (mem_children_iff T v c).mpr hpc
      exact ⟨c, hcmem, Or.inl ((mem_eulerSubtree_iff c x).mpr hc_anc)⟩
termination_by n - T.depth v
decreasing_by
  · exact child_depth_lt T hc
  · exact child_depth_lt T hcmem

/-- Consecutive elements of `l` change depth in `T` by exactly `± 1`. -/
def AdjDepthStep (l : List (Fin n)) : Prop :=
  ∀ i (hi : i + 1 < l.length),
    T.depth l[i + 1] = T.depth l[i] + 1 ∨ T.depth l[i] = T.depth l[i + 1] + 1

private theorem adjDepthStep_cons {a : Fin n} {l : List (Fin n)}
    (hl : AdjDepthStep T l)
    (hhead : ∀ (hne : l ≠ []), T.depth (l.head hne) = T.depth a + 1 ∨ T.depth a = T.depth (l.head hne) + 1) :
    AdjDepthStep T (a :: l) := by
  intro i hi
  cases i with
  | zero =>
    have hne : l ≠ [] := by intro h; simp [h] at hi
    simpa [List.head_eq_getElem_zero] using hhead hne
  | succ j =>
    have hj : j + 1 < l.length := by simp at hi; omega
    simpa using hl j hj

private theorem adjDepthStep_append {l₁ l₂ : List (Fin n)}
    (h1 : AdjDepthStep T l₁) (h2 : AdjDepthStep T l₂)
    (hmid : ∀ (hn1 : l₁ ≠ []) (hn2 : l₂ ≠ []),
      T.depth (l₂.head hn2) = T.depth (l₁.getLast hn1) + 1 ∨
      T.depth (l₁.getLast hn1) = T.depth (l₂.head hn2) + 1) :
    AdjDepthStep T (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · have hi1 : i < l₁.length := by omega
    simp only [List.getElem_append_left hi1, List.getElem_append_left hlt]
    exact h1 i hlt
  · by_cases heq : i + 1 = l₁.length
    · have hi1 : i < l₁.length := by omega
      have hn1 : l₁ ≠ [] := by intro h; simp [h] at hi1
      have hn2 : l₂ ≠ [] := by intro h; simp [h] at hi; omega
      have hget1 : (l₁ ++ l₂)[i] = l₁.getLast hn1 := by
        rw [List.getElem_append_left hi1, List.getLast_eq_getElem]
        congr 1; omega
      have hget2 : (l₁ ++ l₂)[i + 1] = l₂.head hn2 := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero]
        congr 1; omega
      rw [hget1, hget2]
      exact hmid hn1 hn2
    · have hge : l₁.length ≤ i := by omega
      have hj : (i - l₁.length) + 1 < l₂.length := by omega
      have hidx : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [List.getElem_append_right hge, List.getElem_append_right (by omega : l₁.length ≤ i + 1), hidx]
      exact h2 (i - l₁.length) hj

theorem eulerSubtree_adjDepthStep (v : Fin n) :
    AdjDepthStep T (eulerSubtree T v) := by
  rw [eulerSubtree_eq]
  have hcs : ∀ c ∈ children T v,
      AdjDepthStep T (eulerSubtree T c) ∧ T.depth c = T.depth v + 1 := by
    intro c hc
    exact ⟨eulerSubtree_adjDepthStep c, T.depth_parent c v ((mem_children_iff T v c).mp hc)⟩
  generalize children T v = cs at hcs ⊢
  induction cs with
  | nil =>
    intro i hi; simp at hi
  | cons c rest ih =>
    have ⟨hc_adj, hc_dep⟩ := hcs c (List.mem_cons_self ..)
    have hrest_adj := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    have hsplit : v :: ((c :: rest).flatMap (fun x => eulerSubtree T x ++ [v])) =
        (v :: eulerSubtree T c) ++ (v :: rest.flatMap (fun x => eulerSubtree T x ++ [v])) := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [hsplit]
    apply adjDepthStep_append T
    · apply adjDepthStep_cons T hc_adj
      intro hne
      rw [eulerSubtree_head T c, hc_dep]
      exact Or.inl rfl
    · exact hrest_adj
    · intro hn1 hn2
      have hlast : (v :: eulerSubtree T c).getLast hn1 = c := by
        rw [List.getLast_cons (eulerSubtree_ne_nil T c)]
        exact eulerSubtree_getLast T c
      rw [hlast, List.head_cons, hc_dep]
      exact Or.inr rfl
termination_by n - T.depth v
decreasing_by exact child_depth_lt T ‹_›

/-- Helper: decomposing an index interval `[i, j]` in
`cs.flatMap (fun c => eulerSubtree T c ++ [v])` into either hitting a `[v]`
separator or lying wholly inside one child's Euler tour starting at offset `off`. -/
private theorem flatMap_euler_index_cases (v : Fin n) (cs : List (Fin n))
    (i j : ℕ) (hij : i ≤ j)
    (hj : j < (cs.flatMap (fun c => eulerSubtree T c ++ [v])).length) :
    let L := cs.flatMap (fun c => eulerSubtree T c ++ [v])
    (∃ p, ∃ (hp : p < L.length), i ≤ p ∧ p ≤ j ∧ L[p] = v) ∨
    (∃ c ∈ cs, ∃ off : ℕ, off ≤ i ∧ j < off + (eulerSubtree T c).length ∧
      ∀ t (ht : t < (eulerSubtree T c).length),
        ∃ (hL : off + t < L.length), L[off + t]'hL = (eulerSubtree T c)[t]'ht) := by
  induction cs generalizing i j with
  | nil => simp at hj
  | cons c rest ih =>
    simp only [List.flatMap_cons] at hj ⊢
    set seg := eulerSubtree T c
    set tailL := rest.flatMap (fun x => eulerSubtree T x ++ [v])
    set L := (seg ++ [v]) ++ tailL
    have hseg_len : seg.length = (eulerSubtree T c).length := rfl
    have hLlen : L.length = seg.length + 1 + tailL.length := by
      simp only [L, List.length_append, List.length_singleton]
    by_cases hj_lt : j < seg.length
    · right
      refine ⟨c, List.mem_cons_self .., 0, Nat.zero_le _, by omega, ?_⟩
      intro t ht
      have ht1 : t < (seg ++ [v]).length := by rw [List.length_append, List.length_singleton]; omega
      have htL : 0 + t < L.length := by omega
      refine ⟨htL, ?_⟩
      have htL' : t < L.length := by omega
      simp only [Nat.zero_add]
      rw [show L[t]'htL' = (seg ++ [v])[t]'ht1 from List.getElem_append_left ht1]
      exact List.getElem_append_left (by omega : t < seg.length)
    · by_cases hi_le : i ≤ seg.length
      · left
        have hp : seg.length < L.length := by omega
        refine ⟨seg.length, hp, hi_le, by omega, ?_⟩
        have h1 : seg.length < (seg ++ [v]).length := by simp
        rw [show L[seg.length]'hp = (seg ++ [v])[seg.length]'h1 from List.getElem_append_left h1]
        simp
      · have hsub_le : i - (seg.length + 1) ≤ j - (seg.length + 1) := by omega
        have hsub_lt : j - (seg.length + 1) < tailL.length := by omega
        rcases ih (i - (seg.length + 1)) (j - (seg.length + 1)) hsub_le hsub_lt with
          ⟨p, hp, hip, hpj, hval⟩ | ⟨c', hc', off, hoff_le, hj_off, hseg⟩
        · left
          have hp' : seg.length + 1 + p < L.length := by omega
          refine ⟨seg.length + 1 + p, hp', by omega, by omega, ?_⟩
          have hge : (seg ++ [v]).length ≤ seg.length + 1 + p := by simp
          rw [show L[seg.length + 1 + p]'hp' =
              tailL[seg.length + 1 + p - (seg ++ [v]).length]'(by simp [List.length_append, List.length_nil]; omega)
              from List.getElem_append_right hge]
          have hsub : seg.length + 1 + p - (seg ++ [v]).length = p := by simp [List.length_append, List.length_nil]
          simp only [hsub]; exact hval
        · right
          refine ⟨c', List.mem_cons_of_mem _ hc', seg.length + 1 + off, by omega, by omega, ?_⟩
          intro t ht
          obtain ⟨htL', hval⟩ := hseg t ht
          have hidxL : seg.length + 1 + off + t < L.length := by omega
          refine ⟨hidxL, ?_⟩
          have hge : (seg ++ [v]).length ≤ seg.length + 1 + off + t := by simp [List.length_append, List.length_nil]; omega
          rw [show L[seg.length + 1 + off + t]'hidxL =
              tailL[seg.length + 1 + off + t - (seg ++ [v]).length]'(by simp [List.length_append, List.length_nil]; omega)
              from List.getElem_append_right hge]
          have hsub : seg.length + 1 + off + t - (seg ++ [v]).length = off + t := by
            simp [List.length_append, List.length_nil]; omega
          simp only [hsub]; exact hval

/-- **Euler Tour LCA Characterization**: For any `i ≤ j` in `eulerSubtree T v`,
let `u = euler[i]`, `y = euler[j]`. Then `T.lca u y = some w` where every
entry in `euler[i..j]` is a descendant of `w` (so has depth `≥ depth w`,
with equality iff it equals `w`), AND `w` itself appears in `euler[i..j]`. -/
theorem eulerSubtree_range_lca (v : Fin n) (i j : ℕ) (hij : i ≤ j)
    (hj : j < (eulerSubtree T v).length) :
    let l := eulerSubtree T v
    let u := l[i]'(lt_of_le_of_lt hij hj)
    let y := l[j]'hj
    ∃ w, T.lca u y = some w ∧
      (∀ p (hp : p < l.length), i ≤ p → p ≤ j → T.IsAncestor w (l[p]'hp)) ∧
      (∃ p, ∃ (hp : p < l.length), i ≤ p ∧ p ≤ j ∧ l[p]'hp = w) := by
  dsimp only
  set l := eulerSubtree T v
  have hu_anc : T.IsAncestor v (l[i]'(lt_of_le_of_lt hij hj)) :=
    (mem_eulerSubtree_iff T v _).mp (List.getElem_mem _)
  have hy_anc : T.IsAncestor v (l[j]'hj) :=
    (mem_eulerSubtree_iff T v _).mp (List.getElem_mem _)
  by_cases hi0 : i = 0
  · have hu_eq : l[i]'(lt_of_le_of_lt hij hj) = v := by
      have heq := eulerSubtree_eq T v
      have h0 : ∀ (xs : List (Fin n)) (h : 0 < xs.length) (rest : List (Fin n)), xs = v :: rest → xs[0]'h = v := by
        intro xs h rest hr; subst hr; rfl
      subst hi0
      exact h0 l _ _ heq
    have hlca : T.lca (l[i]'(lt_of_le_of_lt hij hj)) (l[j]'hj) = some v := by
      rw [hu_eq]
      exact T.lca_unique (T.isAncestor_refl v) hy_anc (fun a hav _ => hav.1)
    refine ⟨v, hlca, fun p hp _ _ => (mem_eulerSubtree_iff T v _).mp (List.getElem_mem hp),
      ⟨i, lt_of_le_of_lt hij hj, le_refl _, hij, hu_eq⟩⟩
  · have hj_ge1 : 1 ≤ j := by omega
    have hi_ge1 : 1 ≤ i := by omega
    set cs := children T v
    set L := cs.flatMap (fun c => eulerSubtree T c ++ [v])
    have hl_eq : l = v :: L := eulerSubtree_eq T v
    have hj' : j - 1 < L.length := by
      have : l.length = L.length + 1 := by rw [hl_eq]; simp
      omega
    have hij' : i - 1 ≤ j - 1 := by omega
    have hget : ∀ (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx < l.length),
        l[idx]'h2 = L[idx - 1]'(by rw [hl_eq] at h2; simp at h2; omega) := by
      intro idx h1 h2
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : idx ≠ 0)
      have hgen : ∀ (xs : List (Fin n)) (hx : m + 1 < xs.length) (hxs : xs = v :: L),
          xs[m + 1]'hx = L[m]'(by rw [hxs] at hx; simp at hx; exact hx) := by
        intro xs hx hxs; subst hxs; rfl
      exact hgen l h2 hl_eq
    rcases flatMap_euler_index_cases T v cs (i - 1) (j - 1) hij' hj' with
      ⟨p, hp, hip, hpj, hpv⟩ | ⟨c, hc, off, hoff_le, hj_off, hseg⟩
    · have hlca : T.lca (l[i]'(lt_of_le_of_lt hij hj)) (l[j]'hj) = some v := by
        apply T.lca_unique hu_anc hy_anc
        intro a hau hay
        by_contra hgt
        push Not at hgt
        let c₀ := T.ancestorAt a (T.depth v + 1)
        have hc0_a : T.IsAncestor c₀ a := T.isAncestor_ancestorAt (by omega)
        have hc0_d : T.depth c₀ = T.depth v + 1 := T.depth_ancestorAt (by omega)
        have hc0_u : T.IsAncestor c₀ (l[i]'(lt_of_le_of_lt hij hj)) := T.isAncestor_trans hc0_a hau
        have hc0_y : T.IsAncestor c₀ (l[j]'hj) := T.isAncestor_trans hc0_a hay
        have hcont : ∀ (cs' : List (Fin n)), (∀ x ∈ cs', T.parent x = some v) → cs'.Nodup →
            ∀ (a1 a2 q : ℕ) (ha2 : a2 < (cs'.flatMap (fun x => eulerSubtree T x ++ [v])).length)
              (ha1q : a1 ≤ q) (hqa2 : q ≤ a2),
              T.IsAncestor c₀ ((cs'.flatMap (fun x => eulerSubtree T x ++ [v]))[a1]'(by omega)) →
              T.IsAncestor c₀ ((cs'.flatMap (fun x => eulerSubtree T x ++ [v]))[a2]'ha2) →
              (cs'.flatMap (fun x => eulerSubtree T x ++ [v]))[q]'(by omega) ≠ v := by
          intro cs'
          induction cs' with
          | nil => intro _ _ _ _ _ ha2; simp at ha2
          | cons d rest' ih' =>
            intro hd hnd' a1 a2 q ha2 ha1q hqa2 h1 h2
            simp only [List.flatMap_cons] at ha2 h1 h2 ⊢
            set seg := eulerSubtree T d
            set tailL' := rest'.flatMap (fun x => eulerSubtree T x ++ [v])
            have hd_par : T.parent d = some v := hd d (List.mem_cons_self ..)
            have hd_dep : T.depth d = T.depth v + 1 := T.depth_parent d v hd_par
            have hnotv : ∀ x, T.IsAncestor c₀ x → x ≠ v := by
              intro x hx hxv; rw [hxv] at hx; have := hx.1; omega
            have hmem_seg : ∀ idx (hidx : idx < seg.length),
                T.IsAncestor c₀ (seg[idx]'hidx) → c₀ = d := by
              intro idx hidx hx
              have hdx : T.IsAncestor d (seg[idx]'hidx) :=
                (mem_eulerSubtree_iff T d _).mp (List.getElem_mem hidx)
              exact T.isAncestor_of_eq_depth hx hdx (by omega)
            have hmem_tail : ∀ idx (hidx : idx < tailL'.length),
                T.IsAncestor c₀ (tailL'[idx]'hidx) → c₀ ∈ rest' := by
              intro idx hidx hx
              have hmem := List.getElem_mem hidx
              simp only [tailL', List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with ⟨e, he, hxe | hxv⟩
              · have hex : T.IsAncestor e (tailL'[idx]'hidx) := (mem_eulerSubtree_iff T e _).mp hxe
                have hed : T.depth e = T.depth v + 1 :=
                  T.depth_parent e v (hd e (List.mem_cons_of_mem _ he))
                have : c₀ = e := T.isAncestor_of_eq_depth hx hex (by omega)
                rwa [this]
              · exact absurd hxv (hnotv _ hx)
            by_cases ha1_lt : a1 < seg.length
            · have h1' : T.IsAncestor c₀ (seg[a1]'ha1_lt) := by
                have h1a : a1 < (seg ++ [v]).length := by simp; omega
                have hget1 : ((seg ++ [v]) ++ tailL')[a1]'(by omega) = seg[a1]'ha1_lt := by
                  rw [List.getElem_append_left h1a, List.getElem_append_left ha1_lt]
                rwa [← hget1]
              have hcd : c₀ = d := hmem_seg a1 ha1_lt h1'
              by_cases ha2_lt : a2 < seg.length
              · have hq_lt : q < seg.length := by omega
                have hq1 : q < (seg ++ [v]).length := by simp; omega
                rw [List.getElem_append_left hq1, List.getElem_append_left hq_lt]
                intro hqv
                have hdq : T.IsAncestor d (seg[q]'hq_lt) :=
                  (mem_eulerSubtree_iff T d _).mp (List.getElem_mem hq_lt)
                rw [hqv] at hdq; have := hdq.1; omega
              · by_cases ha2_eq : a2 = seg.length
                · exfalso
                  have h2a : a2 < (seg ++ [v]).length := by simp; omega
                  have h2v : ((seg ++ [v]) ++ tailL')[a2]'ha2 = v := by
                    rw [List.getElem_append_left h2a]
                    subst ha2_eq; simp
                  exact hnotv _ h2 h2v
                · exfalso
                  have hge : (seg ++ [v]).length ≤ a2 := by simp; omega
                  have ha2' : a2 - (seg ++ [v]).length < tailL'.length := by
                    simp only [List.length_append, List.length_singleton, List.length_nil] at ha2 ⊢; omega
                  have h2' : T.IsAncestor c₀ (tailL'[a2 - (seg ++ [v]).length]'ha2') := by
                    have hget2 : ((seg ++ [v]) ++ tailL')[a2]'ha2 = tailL'[a2 - (seg ++ [v]).length]'ha2' :=
                      List.getElem_append_right hge
                    rwa [← hget2]
                  have hmem_r : c₀ ∈ rest' := hmem_tail _ ha2' h2'
                  rw [hcd] at hmem_r
                  exact (List.nodup_cons.mp hnd').1 hmem_r
            · by_cases ha1_eq : a1 = seg.length
              · exfalso
                have h1a : a1 < (seg ++ [v]).length := by simp; omega
                have h1v : ((seg ++ [v]) ++ tailL')[a1]'(by omega) = v := by
                  rw [List.getElem_append_left h1a]
                  subst ha1_eq; simp
                exact hnotv _ h1 h1v
              · have hge1 : (seg ++ [v]).length ≤ a1 := by simp; omega
                have hge2 : (seg ++ [v]).length ≤ a2 := by simp; omega
                have hgeq : (seg ++ [v]).length ≤ q := by simp; omega
                have ha2' : a2 - (seg ++ [v]).length < tailL'.length := by
                  simp only [List.length_append, List.length_singleton, List.length_nil] at ha2 ⊢; omega
                have hget1 : ((seg ++ [v]) ++ tailL')[a1]'(by omega) = tailL'[a1 - (seg ++ [v]).length]'(by omega) :=
                  List.getElem_append_right hge1
                have hget2 : ((seg ++ [v]) ++ tailL')[a2]'ha2 = tailL'[a2 - (seg ++ [v]).length]'ha2' :=
                  List.getElem_append_right hge2
                rw [List.getElem_append_right hgeq]
                exact ih' (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.mp hnd').2
                  (a1 - (seg ++ [v]).length) (a2 - (seg ++ [v]).length) (q - (seg ++ [v]).length)
                  ha2' (by omega) (by omega)
                  (hget1 ▸ h1) (hget2 ▸ h2)
        have h1' : T.IsAncestor c₀ (L[i - 1]'(by omega)) := by
          rw [← hget i hi_ge1 (lt_of_le_of_lt hij hj)]; exact hc0_u
        have h2' : T.IsAncestor c₀ (L[j - 1]'hj') := by
          rw [← hget j hj_ge1 hj]; exact hc0_y
        exact hcont cs (fun c hc => (mem_children_iff T v c).mp hc) (children_nodup T v)
          (i - 1) (j - 1) p hj' hip hpj h1' h2' hpv
      refine ⟨v, hlca, fun q hq _ _ => (mem_eulerSubtree_iff T v _).mp (List.getElem_mem hq), ?_⟩
      have hp1 : p + 1 < l.length := by rw [hl_eq]; simp; omega
      refine ⟨p + 1, hp1, by omega, by omega, ?_⟩
      rw [hget (p + 1) (by omega) hp1]; exact hpv
    · set i' := (i - 1) - off
      set j' := (j - 1) - off
      have hi'j' : i' ≤ j' := by omega
      have hjc : j' < (eulerSubtree T c).length := by omega
      have hic : i' < (eulerSubtree T c).length := lt_of_le_of_lt hi'j' hjc
      obtain ⟨w, hw_lca, hw_anc, ⟨p', hp', h1', h2', hpw⟩⟩ :=
        eulerSubtree_range_lca c i' j' hi'j' hjc
      have hget_off : ∀ t (ht : t < (eulerSubtree T c).length) (h1 : off + t + 1 < l.length),
          l[off + t + 1]'h1 = (eulerSubtree T c)[t]'ht := by
        intro t ht h1
        obtain ⟨hL, hval⟩ := hseg t ht
        rw [hget (off + t + 1) (by omega) h1]
        simpa using hval
      have hidx_eq : ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a = b → l[a]'ha = l[b]'hb := by
        intro a b ha hb hab; subst hab; rfl
      have hu_eq : l[i]'(lt_of_le_of_lt hij hj) = (eulerSubtree T c)[i']'hic := by
        have h1 : off + i' + 1 < l.length := by omega
        rw [hidx_eq i (off + i' + 1) (lt_of_le_of_lt hij hj) h1 (by omega)]
        exact hget_off i' hic h1
      have hy_eq : l[j]'hj = (eulerSubtree T c)[j']'hjc := by
        have h1 : off + j' + 1 < l.length := by omega
        rw [hidx_eq j (off + j' + 1) hj h1 (by omega)]
        exact hget_off j' hjc h1
      rw [← hu_eq, ← hy_eq] at hw_lca
      refine ⟨w, hw_lca, ?_, ?_⟩
      · intro q hq hiq hqj
        set q' := (q - 1) - off
        have hq'c : q' < (eulerSubtree T c).length := by omega
        have h1 : off + q' + 1 < l.length := by omega
        have hqeq : l[q]'hq = (eulerSubtree T c)[q']'hq'c := by
          rw [hidx_eq q (off + q' + 1) hq h1 (by omega)]
          exact hget_off q' hq'c h1
        rw [hqeq]
        exact hw_anc q' hq'c (by omega) (by omega)
      · obtain ⟨hLp', hvalp'⟩ := hseg p' hp'
        have hqL : off + p' + 1 < l.length := by rw [hl_eq]; simp; omega
        refine ⟨off + p' + 1, hqL, by omega, by omega, ?_⟩
        rw [hget_off p' hp' hqL, hpw]
termination_by n - T.depth v
decreasing_by exact child_depth_lt T hc

end TreeStructure

/-! ## Section 3: Block Parameter and Asymptotic Table Size Bounds -/

/-- Block parameter `B = max 2 (⌊log₂(n + 1) / 8⌋)` from Section 3.4. -/
def blockParam (n : ℕ) : ℕ := max 2 (Nat.log 2 (n + 1) / 8)

theorem blockParam_ge_two (n : ℕ) : 2 ≤ blockParam n := le_max_left _ _

theorem blockParam_pos (n : ℕ) : 0 < blockParam n := lt_of_lt_of_le (by norm_num) (blockParam_ge_two n)

private theorem id_le_two_pow (x : ℕ) : x ≤ 2 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
    rw [pow_succ]; omega

theorem pow_two_mul_cube_le (n : ℕ) :
    2 ^ (blockParam n) * (blockParam n) ^ 3 ≤ 32 * (n + 1) := by
  set B := blockParam n
  by_cases h : Nat.log 2 (n + 1) / 8 ≤ 2
  · have hB : B = 2 := max_eq_left h
    rw [hB]; omega
  · have hB : B = Nat.log 2 (n + 1) / 8 := max_eq_right (by omega)
    have h8B : 8 * B ≤ Nat.log 2 (n + 1) := by rw [hB]; omega
    have hpow8 : 2 ^ (8 * B) ≤ n + 1 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) h8B) (Nat.pow_log_le_self 2 (by omega))
    have hB3 : B ^ 3 ≤ 2 ^ (3 * B) := by
      calc B ^ 3 ≤ (2 ^ B) ^ 3 := Nat.pow_le_pow_left (id_le_two_pow B) 3
        _ = 2 ^ (3 * B) := by rw [← pow_mul]; ring_nf
    calc 2 ^ B * B ^ 3
        ≤ 2 ^ B * 2 ^ (3 * B) := Nat.mul_le_mul_left _ hB3
      _ = 2 ^ (4 * B) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (8 * B) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n + 1 := hpow8
      _ ≤ 32 * (n + 1) := by omega

theorem pow_four_mul_cube_le (n : ℕ) :
    2 ^ (2 * blockParam n) * (blockParam n) ^ 3 ≤ 128 * (n + 1) := by
  set B := blockParam n
  by_cases h : Nat.log 2 (n + 1) / 8 ≤ 2
  · have hB : B = 2 := max_eq_left h
    rw [hB]; omega
  · have hB : B = Nat.log 2 (n + 1) / 8 := max_eq_right (by omega)
    have h8B : 8 * B ≤ Nat.log 2 (n + 1) := by rw [hB]; omega
    have hpow8 : 2 ^ (8 * B) ≤ n + 1 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) h8B) (Nat.pow_log_le_self 2 (by omega))
    have hB3 : B ^ 3 ≤ 2 ^ (3 * B) := by
      calc B ^ 3 ≤ (2 ^ B) ^ 3 := Nat.pow_le_pow_left (id_le_two_pow B) 3
        _ = 2 ^ (3 * B) := by rw [← pow_mul]; ring_nf
    calc 2 ^ (2 * B) * B ^ 3
        ≤ 2 ^ (2 * B) * 2 ^ (3 * B) := Nat.mul_le_mul_left _ hB3
      _ = 2 ^ (5 * B) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (8 * B) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n + 1 := hpow8
      _ ≤ 128 * (n + 1) := by omega

private theorem log_two_mul_le (n : ℕ) :
    Nat.log 2 (2 * n + 1) ≤ Nat.log 2 (n + 1) + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hle : 2 * n + 1 < 2 ^ (Nat.log 2 (n + 1) + 2) := by
      have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
      have h2 : 2 ^ (Nat.log 2 (n + 1) + 2) = 2 * 2 ^ (Nat.log 2 (n + 1) + 1) := by
        rw [pow_succ]; ring
      omega
    have hlt := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega : 2 * n + 1 ≠ 0)).mpr hle
    omega

theorem blocks_mul_log_le (n : ℕ) :
    (1 + (2 * n) / blockParam n) * (Nat.log 2 (2 * n + 1) + 1) ≤ 60 * (n + 1) := by
  set B := blockParam n
  have hlog2 : Nat.log 2 (2 * n + 1) + 1 ≤ Nat.log 2 (n + 1) + 2 := by
    have := log_two_mul_le n; omega
  by_cases h : Nat.log 2 (n + 1) / 8 ≤ 2
  · have hlog : Nat.log 2 (n + 1) ≤ 23 := by omega
    have hB : B = 2 := max_eq_left h
    rw [hB]
    have hdiv : (2 * n) / 2 = n := by omega
    rw [hdiv]
    nlinarith
  · have hB : B = Nat.log 2 (n + 1) / 8 := max_eq_right (by omega)
    have hB3 : 3 ≤ B := by omega
    have hlogB : Nat.log 2 (2 * n + 1) + 1 ≤ 11 * B := by omega
    have hBle : B ≤ n + 1 := by
      calc B ≤ 2 ^ B := id_le_two_pow B
        _ ≤ 2 ^ (8 * B) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n + 1 := le_trans (Nat.pow_le_pow_right (by norm_num) (by rw [hB]; omega))
            (Nat.pow_log_le_self 2 (by omega))
    have hmul : (2 * n) / B * B ≤ 2 * n := Nat.div_mul_le_self (2 * n) B
    calc (1 + (2 * n) / B) * (Nat.log 2 (2 * n + 1) + 1)
        ≤ (1 + (2 * n) / B) * (11 * B) := Nat.mul_le_mul_left _ hlogB
      _ = 11 * B + 11 * ((2 * n) / B * B) := by ring
      _ ≤ 11 * (n + 1) + 11 * (2 * n) := by omega
      _ ≤ 60 * (n + 1) := by omega

theorem marks_mul_log_le (n : ℕ) :
    (1 + n / blockParam n) * (Nat.log 2 (n + 1) + 1) ≤ 36 * (n + 1) := by
  set B := blockParam n
  by_cases h : Nat.log 2 (n + 1) / 8 ≤ 2
  · have hlog : Nat.log 2 (n + 1) ≤ 23 := by omega
    have hB : B = 2 := max_eq_left h
    rw [hB]
    have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
    nlinarith
  · have hB : B = Nat.log 2 (n + 1) / 8 := max_eq_right (by omega)
    have hB3 : 3 ≤ B := by omega
    have hlogB : Nat.log 2 (n + 1) + 1 ≤ 11 * B := by omega
    have hBle : B ≤ n + 1 := by
      calc B ≤ 2 ^ B := id_le_two_pow B
        _ ≤ 2 ^ (8 * B) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n + 1 := le_trans (Nat.pow_le_pow_right (by norm_num) (by rw [hB]; omega))
            (Nat.pow_log_le_self 2 (by omega))
    have hmul : n / B * B ≤ n := Nat.div_mul_le_self n B
    calc (1 + n / B) * (Nat.log 2 (n + 1) + 1)
        ≤ (1 + n / B) * (11 * B) := Nat.mul_le_mul_left _ hlogB
      _ = 11 * B + 11 * (n / B * B) := by ring
      _ ≤ 11 * (n + 1) + 11 * n := by omega
      _ ≤ 36 * (n + 1) := by omega

/-! ## Section 4: Lowest Common Ancestors (Lemma 3.7 / `lem:lca-primitive`) -/

section LCAPrimitive

/-- Relative depth from a `(B - 1)`-bit sign mask at offset `r`. -/
def relDepthFromMask (mask : ℕ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => relDepthFromMask mask t + if Nat.testBit mask t then 1 else -1

/-- First index in `[l, r]` minimizing `relDepthFromMask mask`. -/
def microArgMinAux (mask : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, best => best
  | l, steps + 1, best =>
    let cur := l + steps + 1
    let best' := microArgMinAux mask l steps best
    if relDepthFromMask mask cur < relDepthFromMask mask best' then cur else best'

/-- First minimum-depth offset in `[l, r]` for a sign string `mask`. -/
def microArgMin (mask l r : ℕ) : ℕ :=
  if l ≤ r then microArgMinAux mask l (r - l) l else l

private theorem microArgMinAux_spec (mask l steps : ℕ) :
    let m := microArgMinAux mask l steps l
    l ≤ m ∧ m ≤ l + steps ∧
      ∀ t, l ≤ t → t ≤ l + steps → relDepthFromMask mask m ≤ relDepthFromMask mask t := by
  induction steps with
  | zero =>
    dsimp only [microArgMinAux]
    refine ⟨le_refl _, by omega, ?_⟩
    intro t h1 h2
    have htl : t = l := by omega
    rw [htl]
  | succ s ih =>
    dsimp only [microArgMinAux]
    set best' := microArgMinAux mask l s l
    have ⟨hlo, hhi, hmin⟩ := ih
    split_ifs with hlt
    · refine ⟨by omega, by omega, fun t ht1 ht2 => ?_⟩
      by_cases hteq : t = l + s + 1
      · subst hteq; exact le_refl _
      · exact le_trans (le_of_lt hlt) (hmin t ht1 (by omega))
    · refine ⟨hlo, by omega, fun t ht1 ht2 => ?_⟩
      by_cases hteq : t = l + s + 1
      · subst hteq; exact le_of_not_gt hlt
      · exact hmin t ht1 (by omega)

theorem microArgMin_spec (mask l r : ℕ) (hlr : l ≤ r) :
    l ≤ microArgMin mask l r ∧ microArgMin mask l r ≤ r ∧
      ∀ t, l ≤ t → t ≤ r →
        relDepthFromMask mask (microArgMin mask l r) ≤ relDepthFromMask mask t := by
  unfold microArgMin
  simp only [hlr, ↓reduceIte]
  have h := microArgMinAux_spec mask l (r - l)
  have hadd : l + (r - l) = r := by omega
  simpa [hadd] using h

/-- Encode the `B - 1` adjacent depth-change signs of block `b` in `euler` as
a `(B - 1)`-bit integer. -/
def blockSignMaskAux {n : ℕ} (T : RootedForest n) (euler : Array (Fin n)) (B b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    let prev := blockSignMaskAux T euler B b t
    let bit :=
      if h : b * B + t + 1 < euler.size then
        if T.depth euler[b * B + t + 1] = T.depth euler[b * B + t] + 1 then 2 ^ t else 0
      else 0
    prev + bit

def blockSignMask {n : ℕ} (T : RootedForest n) (euler : Array (Fin n)) (B b : ℕ) : ℕ :=
  blockSignMaskAux T euler B b (B - 1)

private theorem blockSignMaskAux_lt {n : ℕ} (T : RootedForest n) (euler : Array (Fin n)) (B b : ℕ) :
    ∀ t, blockSignMaskAux T euler B b t < 2 ^ t
  | 0 => by simp [blockSignMaskAux]
  | t + 1 => by
    have ih := blockSignMaskAux_lt T euler B b t
    dsimp only [blockSignMaskAux]
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
    split_ifs <;> omega

private theorem blockSignMaskAux_testBit {n : ℕ} (T : RootedForest n) (euler : Array (Fin n))
    (B b : ℕ) :
    ∀ m t, t < m →
      Nat.testBit (blockSignMaskAux T euler B b m) t =
        if h : b * B + t + 1 < euler.size then
          decide (T.depth euler[b * B + t + 1] = T.depth euler[b * B + t] + 1)
        else false
  | 0, _, ht => by omega
  | m + 1, t, ht => by
    dsimp only [blockSignMaskAux]
    set prev := blockSignMaskAux T euler B b m
    have hprev_lt : prev < 2 ^ m := blockSignMaskAux_lt T euler B b m
    by_cases htm : t < m
    · have hih := blockSignMaskAux_testBit T euler B b m t htm
      by_cases h1 : b * B + m + 1 < euler.size
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : T.depth euler[b * B + m + 1] = T.depth euler[b * B + m] + 1
        · simp only [h2, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (prev + 2 ^ m) / 2 ^ t = prev / 2 ^ t + 2 ^ (m - t) := by
            have hpow : 2 ^ m = 2 ^ (m - t) * 2 ^ t := by
              rw [← pow_add]; congr 1; omega
            rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
          rw [hdiv]
          have heven : 2 ^ (m - t) % 2 = 0 := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - t ≠ 0)
            rw [hd, pow_succ]; omega
          rw [Nat.add_mod, heven, add_zero, Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq, hih]
        · simp only [h2, ↓reduceIte, add_zero]; exact hih
      · simp only [h1, ↓reduceDIte, add_zero]; exact hih
    · have hteq : t = m := by omega
      subst hteq
      by_cases h1 : b * B + t + 1 < euler.size
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : T.depth euler[b * B + t + 1] = T.depth euler[b * B + t] + 1
        · simp only [h2, ↓reduceIte, decide_true]
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (prev + 2 ^ t) / 2 ^ t = 1 := by
            rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hprev_lt]
          simp [hdiv]
        · simp only [h2, ↓reduceIte, decide_false, add_zero]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hprev_lt]
          simp
      · simp only [h1, ↓reduceDIte, add_zero]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hprev_lt]
        simp

theorem relDepth_blockSignMask {n : ℕ} (T : RootedForest n) (euler : Array (Fin n))
    (hadj : AdjDepthStep T euler.toList) (B b : ℕ) :
    ∀ r, r < B → (hr : b * B + r < euler.size) →
      (T.depth euler[b * B + r] : ℤ) =
        (T.depth (euler[b * B]'(by omega)) : ℤ) + relDepthFromMask (blockSignMask T euler B b) r
  | 0, _, _ => by simp [relDepthFromMask]
  | r + 1, hrB, hr => by
    have ih := relDepth_blockSignMask T euler hadj B b r (by omega) (by omega)
    have hbit := blockSignMaskAux_testBit T euler B b (B - 1) r (by omega)
    dsimp only [blockSignMask] at ih
    dsimp only [relDepthFromMask, blockSignMask]
    rw [hbit]
    have hr' : b * B + r + 1 < euler.size := by omega
    simp only [hr', ↓reduceDIte]
    have hstep := hadj (b * B + r) (by simpa using hr')
    simp only [Array.getElem_toList] at hstep
    have hget : euler[b * B + (r + 1)]'hr = euler[b * B + r + 1]'hr' := by congr 1
    by_cases hup : T.depth euler[b * B + r + 1] = T.depth euler[b * B + r] + 1
    · simp only [decide_eq_true hup, ↓reduceIte]
      have h1 : (T.depth (euler[b * B + (r + 1)]'hr) : ℤ) = (T.depth (euler[b * B + r]'(by omega)) : ℤ) + 1 := by
        rw [hget, hup]; push_cast; ring
      rw [h1, ih]
      ring
    · simp only [decide_eq_false hup, Bool.false_eq_true, ↓reduceIte]
      have hdown : T.depth euler[b * B + r] = T.depth euler[b * B + r + 1] + 1 :=
        hstep.resolve_left hup
      have h1 : (T.depth (euler[b * B + (r + 1)]'hr) : ℤ) = (T.depth (euler[b * B + r]'(by omega)) : ℤ) - 1 := by
        rw [hget]; omega
      rw [h1, ih]
      ring

/-- Floor-log table `floorLog[i] = ⌊log₂ i⌋` for `i ≤ M`. -/
def buildFloorLogTable (M : ℕ) : Comp { f : Fin (M + 1) → ℕ // ∀ i, f i = Nat.log 2 i.val } :=
  Comp.emitN .wordAdd (M + 1) ⟨fun i => Nat.log 2 i.val, fun _ => rfl⟩

/-- Pick the position in `euler` of smaller depth in `T` (breaking ties by first). -/
def minDepthPos {n : ℕ} (T : RootedForest n) (euler : Array (Fin n))
    (p q : Fin euler.size) : Fin euler.size :=
  if T.depth euler[p.val] ≤ T.depth euler[q.val] then p else q

theorem minDepthPos_le_left {n : ℕ} (T : RootedForest n) (euler : Array (Fin n))
    (p q : Fin euler.size) :
    T.depth euler[(minDepthPos T euler p q).val] ≤ T.depth euler[p.val] := by
  unfold minDepthPos
  split_ifs with h
  · exact le_refl _
  · omega

theorem minDepthPos_le_right {n : ℕ} (T : RootedForest n) (euler : Array (Fin n))
    (p q : Fin euler.size) :
    T.depth euler[(minDepthPos T euler p q).val] ≤ T.depth euler[q.val] := by
  unfold minDepthPos
  split_ifs with h
  · exact h
  · exact le_refl _

theorem minDepthPos_eq_or {n : ℕ} (T : RootedForest n) (euler : Array (Fin n))
    (p q : Fin euler.size) :
    minDepthPos T euler p q = p ∨ minDepthPos T euler p q = q := by
  unfold minDepthPos; split_ifs <;> simp

/-- Sparse table over whole blocks: `sparseTableFn j b` gives the minimum-depth
Euler-tour position across the `2^j` blocks starting at `b`. -/
def sparseTableFn {n : ℕ} (T : RootedForest n) (euler : Array (Fin n))
    (numBlocks : ℕ) (blockMin : Fin numBlocks → Fin euler.size) :
    ℕ → Fin numBlocks → Fin euler.size
  | 0, b => blockMin b
  | j + 1, b =>
    let left := sparseTableFn T euler numBlocks blockMin j b
    if h : b.val + 2 ^ j < numBlocks then
      let right := sparseTableFn T euler numBlocks blockMin j ⟨b.val + 2 ^ j, h⟩
      minDepthPos T euler left right
    else left

/-- LCA index structure for a rooted forest `F : RootedForest k` (Lemma 3.7). -/
structure LCAIndex {k : ℕ} (F : RootedForest k) where
  B : ℕ
  hB : B = blockParam (k + 1)
  compRoot : Fin k → Fin k
  hcompRoot : ∀ v, compRoot v = F.rootOf v
  euler : Array (Fin (k + 1))
  heuler_eq : euler.toList = eulerSubtree F.augment (Fin.last k)
  heuler_size : euler.size = 2 * (k + 1) - 1
  firstPos : Fin (k + 1) → Fin euler.size
  hfirstPos : ∀ x, euler[(firstPos x).val] = x
  numBlocks : ℕ
  hnumBlocks : numBlocks = (euler.size + B - 1) / B
  signCode : Fin numBlocks → Fin (2 ^ (B - 1))
  hsignCode : ∀ b, (signCode b).val = blockSignMask F.augment euler B b.val
  microTable : Fin (2 ^ (B - 1)) → Fin B → Fin B → Fin B
  hmicroTable : ∀ m l r, (microTable m l r).val = microArgMin m.val l.val r.val
  floorLog : Fin (2 * (k + 1) + 1) → ℕ
  hfloorLog : ∀ i, floorLog i = Nat.log 2 i.val
  sparseLevels : ℕ
  hsparseLevels : sparseLevels = Nat.log 2 numBlocks + 1
  sparseTable : Fin sparseLevels → Fin numBlocks → Fin euler.size
  hsparseTable : ∀ (j : Fin sparseLevels) (b : Fin numBlocks),
    b.val + 2 ^ j.val ≤ numBlocks →
      b.val * B ≤ (sparseTable j b).val ∧
      (sparseTable j b).val < (b.val + 2 ^ j.val) * B ∧
      ∀ p (hp : p < euler.size), b.val * B ≤ p → p < (b.val + 2 ^ j.val) * B →
        F.augment.depth euler[(sparseTable j b).val] ≤ F.augment.depth euler[p]

/-- First occurrence of `x` in `euler` (exists because every vertex of `F.augment`
is a descendant of `Fin.last k`). -/
private noncomputable def findFirstPos {k : ℕ} (F : RootedForest k) (euler : Array (Fin (k + 1)))
    (heq : euler.toList = eulerSubtree F.augment (Fin.last k)) (x : Fin (k + 1)) :
    { p : Fin euler.size // euler[p.val] = x } :=
  have hmem : x ∈ euler.toList := by
    rw [heq, mem_eulerSubtree_iff]
    exact F.augment_isAncestor_last x
  have hidx : ∃ i : Fin euler.size, euler[i.val] = x := by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, by simpa using hi⟩, by simpa using hget⟩
  ⟨Classical.choose hidx, Classical.choose_spec hidx⟩

private def makeBlockMin {n : ℕ} (T : RootedForest n) (euler : Array (Fin n)) (B : ℕ)
    (heuler : 0 < euler.size) (hB : 0 < B) (b : Fin ((euler.size + B - 1) / B)) : Fin euler.size :=
  let hi := min (euler.size - 1) (b.val * B + B - 1)
  let r := hi - b.val * B
  have hbB : b.val * B < euler.size := by
    have h1 : b.val < (euler.size + B - 1) / B := b.isLt
    have h3 : (b.val + 1) * B ≤ euler.size + B - 1 :=
      le_trans (Nat.mul_le_mul_right B (Nat.succ_le_of_lt h1)) (Nat.div_mul_le_self _ B)
    have h4 : (b.val + 1) * B = b.val * B + B := by ring
    omega
  have hoff : microArgMin (blockSignMask T euler B b.val) 0 r ≤ r :=
    (microArgMin_spec _ 0 r (Nat.zero_le _)).2.1
  have hhi : hi ≤ euler.size - 1 := min_le_left _ _
  ⟨b.val * B + microArgMin (blockSignMask T euler B b.val) 0 r, by
    have : r = hi - b.val * B := rfl; omega⟩

/-- Build the LCA index for `F : RootedForest k` in `O(k)` operations (Lemma 3.7).
Accounts explicitly for:
- component roots, Euler tour, first-occurrence array, and sign codes (`8 * (k + 1)` ops),
- sign-string micro-tables (`2^B * B^3` ops),
- floor-log table (`2 * (k + 1) + 1` ops),
- whole-block sparse table (`4 * numBlocks * sparseLevels` ops). -/
noncomputable def buildLCA {k : ℕ} (F : RootedForest k) : Comp (LCAIndex F) :=
  let n := k + 1
  let B := blockParam n
  let hB2 : 2 ≤ B := blockParam_ge_two n
  let eulerList := eulerSubtree F.augment (Fin.last k)
  let euler := eulerList.toArray
  have heuler_eq : euler.toList = eulerSubtree F.augment (Fin.last k) := by simp [euler, eulerList]
  have heuler_size : euler.size = 2 * n - 1 := by
    have hsub := subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last
    have hlen := eulerSubtree_length F.augment (Fin.last k)
    rw [hsub] at hlen
    simpa [euler, eulerList] using hlen
  let numBlocks := (euler.size + B - 1) / B
  let signCode : Fin numBlocks → Fin (2 ^ (B - 1)) := fun b =>
    ⟨blockSignMask F.augment euler B b.val, blockSignMaskAux_lt F.augment euler B b.val (B - 1)⟩
  let microTable : Fin (2 ^ (B - 1)) → Fin B → Fin B → Fin B := fun m l r =>
    ⟨microArgMin m.val l.val r.val, by
      by_cases hlr : l.val ≤ r.val
      · have h := (microArgMin_spec m.val l.val r.val hlr).2.1
        omega
      · unfold microArgMin; simp only [hlr, ↓reduceIte]; exact l.isLt⟩
  let blockMin : Fin numBlocks → Fin euler.size :=
    makeBlockMin F.augment euler B (by omega) (by omega)
  let sparseLevels := Nat.log 2 numBlocks + 1
  let sparseTable : Fin sparseLevels → Fin numBlocks → Fin euler.size := fun j b =>
    sparseTableFn F.augment euler numBlocks blockMin j.val b
  have hadj : AdjDepthStep F.augment euler.toList := by
    rw [heuler_eq]; exact eulerSubtree_adjDepthStep F.augment (Fin.last k)
  have hblockMin_spec : ∀ b : Fin numBlocks,
      b.val * B ≤ (blockMin b).val ∧
      (blockMin b).val < (b.val + 1) * B ∧
      ∀ p (hp : p < euler.size), b.val * B ≤ p → p < (b.val + 1) * B →
        F.augment.depth euler[(blockMin b).val] ≤ F.augment.depth euler[p] := by
    intro b
    have hbB : b.val * B < euler.size := by
      have h1 : b.val < (euler.size + B - 1) / B := b.isLt
      have h3 : (b.val + 1) * B ≤ euler.size + B - 1 :=
        le_trans (Nat.mul_le_mul_right B (Nat.succ_le_of_lt h1)) (Nat.div_mul_le_self _ B)
      have h4 : (b.val + 1) * B = b.val * B + B := by ring
      omega
    set hi := min (euler.size - 1) (b.val * B + B - 1)
    set r := hi - b.val * B
    have hrB : r < B := by omega
    set off := microArgMin (blockSignMask F.augment euler B b.val) 0 r
    have hoff := microArgMin_spec (blockSignMask F.augment euler B b.val) 0 r (Nat.zero_le r)
    have hmul1 : (b.val + 1) * B = b.val * B + B := by ring
    refine ⟨by change b.val * B ≤ b.val * B + off; omega,
      by change b.val * B + off < (b.val + 1) * B; omega,
      fun p hp hp1 hp2 => ?_⟩
    set rp := p - b.val * B
    have hrp_le : rp ≤ r := by omega
    have hrp_B : rp < B := by omega
    have hoff_B : off < B := by omega
    have hoff_lt : b.val * B + off < euler.size := by omega
    have hrp_lt : b.val * B + rp < euler.size := by omega
    have hrel_off := relDepth_blockSignMask F.augment euler hadj B b.val off hoff_B hoff_lt
    have hrel_rp := relDepth_blockSignMask F.augment euler hadj B b.val rp hrp_B hrp_lt
    have hmin_rel := hoff.2.2 rp (Nat.zero_le _) hrp_le
    have hp_eq : euler[b.val * B + rp]'hrp_lt = euler[p]'hp := by congr 1; omega
    change F.augment.depth (euler[b.val * B + off]'hoff_lt) ≤ F.augment.depth euler[p]
    have hZ : (F.augment.depth (euler[b.val * B + off]'hoff_lt) : ℤ) ≤ (F.augment.depth euler[p] : ℤ) := by
      rw [← hp_eq]; linarith
    exact_mod_cast hZ
  have hsparse_spec : ∀ j (b : Fin numBlocks), b.val + 2 ^ j ≤ numBlocks →
      let pos := sparseTableFn F.augment euler numBlocks blockMin j b
      b.val * B ≤ pos.val ∧
      pos.val < (b.val + 2 ^ j) * B ∧
      ∀ p (hp : p < euler.size), b.val * B ≤ p → p < (b.val + 2 ^ j) * B →
        F.augment.depth euler[pos.val] ≤ F.augment.depth euler[p] := by
    intro j
    induction j with
    | zero =>
      intro b _
      simpa [sparseTableFn] using hblockMin_spec b
    | succ j ih =>
      intro b hb
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      have hpos : 0 < 2 ^ j := by positivity
      have hmid : b.val + 2 ^ j < numBlocks := by omega
      dsimp only [sparseTableFn]
      simp only [hmid, ↓reduceDIte]
      set left := sparseTableFn F.augment euler numBlocks blockMin j b
      set right := sparseTableFn F.augment euler numBlocks blockMin j ⟨b.val + 2 ^ j, hmid⟩
      have hl := ih b (by omega)
      have hr := ih ⟨b.val + 2 ^ j, hmid⟩ (by dsimp; omega)
      have hle_blk : b.val * B ≤ (b.val + 2 ^ j) * B := Nat.mul_le_mul_right B (by omega)
      have hlt_blk : (b.val + 2 ^ j) * B ≤ (b.val + 2 ^ (j + 1)) * B :=
        Nat.mul_le_mul_right B (by omega)
      have heq_blk : (b.val + 2 ^ j + 2 ^ j) * B = (b.val + 2 ^ (j + 1)) * B := by rw [hpow]; ring
      refine ⟨?_, ?_, ?_⟩
      · rcases minDepthPos_eq_or F.augment euler left right with h | h <;> rw [h]
        · exact hl.1
        · exact le_trans hle_blk hr.1
      · rcases minDepthPos_eq_or F.augment euler left right with h | h <;> rw [h]
        · exact lt_of_lt_of_le hl.2.1 hlt_blk
        · exact heq_blk ▸ hr.2.1
      · intro p hp hp1 hp2
        by_cases hsplit : p < (b.val + 2 ^ j) * B
        · exact le_trans (minDepthPos_le_left F.augment euler left right) (hl.2.2 p hp hp1 hsplit)
        · have hge : (b.val + 2 ^ j) * B ≤ p := by omega
          have hlt : p < (b.val + 2 ^ j + 2 ^ j) * B := by rw [heq_blk]; exact hp2
          exact le_trans (minDepthPos_le_right F.augment euler left right) (hr.2.2 p hp hge hlt)
  Comp.bind (Comp.emitN .arrayWrite (8 * n) ()) fun _ =>
  Comp.bind (Comp.emitN .wordBit (2 ^ B * B ^ 3) ()) fun _ =>
  Comp.bind (buildFloorLogTable (2 * n)) fun floorLog =>
  Comp.bind (Comp.emitN .wordCmp (4 * numBlocks * sparseLevels) ()) fun _ =>
  Comp.pure {
    B := B
    hB := rfl
    compRoot := fun v => F.rootOf v
    hcompRoot := fun _ => rfl
    euler := euler
    heuler_eq := heuler_eq
    heuler_size := heuler_size
    firstPos := fun x => (findFirstPos F euler heuler_eq x).val
    hfirstPos := fun x => (findFirstPos F euler heuler_eq x).property
    numBlocks := numBlocks
    hnumBlocks := rfl
    signCode := signCode
    hsignCode := fun _ => rfl
    microTable := microTable
    hmicroTable := fun _ _ _ => rfl
    floorLog := floorLog.val
    hfloorLog := floorLog.property
    sparseLevels := sparseLevels
    hsparseLevels := rfl
    sparseTable := sparseTable
    hsparseTable := fun j b hb => hsparse_spec j.val b hb
  }

/-- **Lemma 3.7 Preprocessing Cost**: `buildLCA` runs in `O(k)` operations. -/
theorem buildLCA_cost_le {k : ℕ} (F : RootedForest k) :
    (buildLCA F).cost ≤ 600 * (k + 1) := by
  unfold buildLCA buildFloorLogTable
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  set n := k + 1
  set B := blockParam n
  have hB2 : 2 ≤ B := blockParam_ge_two n
  have hmicro : 2 ^ B * B ^ 3 ≤ 32 * (n + 1) := pow_two_mul_cube_le n
  have hlen : (eulerSubtree F.augment (Fin.last k)).toArray.size = 2 * n - 1 := by
    have hsub := subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last
    have h1 := eulerSubtree_length F.augment (Fin.last k)
    rw [hsub] at h1
    simpa using h1
  set numBlocks := ((eulerSubtree F.augment (Fin.last k)).toArray.size + B - 1) / B
  have hnum_le : numBlocks ≤ 1 + (2 * n) / B := by
    have h1 : (eulerSubtree F.augment (Fin.last k)).toArray.size + B - 1 ≤ 2 * n + B := by omega
    have h2 : (2 * n + B) / B = (2 * n) / B + 1 := Nat.add_div_right (2 * n) (by omega)
    have h3 : numBlocks ≤ (2 * n + B) / B := Nat.div_le_div_right h1
    omega
  have hnum_le2 : numBlocks ≤ 2 * n + 1 := by
    have : (2 * n) / B ≤ 2 * n := Nat.div_le_self _ _
    omega
  have hlog_le : Nat.log 2 numBlocks + 1 ≤ Nat.log 2 (2 * n + 1) + 1 := by
    have := Nat.log_mono_right (b := 2) hnum_le2
    omega
  have hsparse : numBlocks * (Nat.log 2 numBlocks + 1) ≤ 60 * (n + 1) := by
    calc numBlocks * (Nat.log 2 numBlocks + 1)
        ≤ (1 + (2 * n) / B) * (Nat.log 2 (2 * n + 1) + 1) := Nat.mul_le_mul hnum_le hlog_le
      _ ≤ 60 * (n + 1) := blocks_mul_log_le n
  have hn1 : n + 1 ≤ 2 * n := by omega
  have h4 : 4 * numBlocks * (Nat.log 2 numBlocks + 1) = 4 * (numBlocks * (Nat.log 2 numBlocks + 1)) := by ring
  omega

/-- Constant-time LCA query using the micro-tables, whole-block sparse table,
and floor-log table (Lemma 3.7). -/
def queryLCA {k : ℕ} {F : RootedForest k} (idx : LCAIndex F) (u v : Fin k) :
    Comp (Option (Fin k)) :=
  Comp.bind (Comp.emit .arrayRead (idx.compRoot u)) fun ru =>
  Comp.bind (Comp.emit .arrayRead (idx.compRoot v)) fun rv =>
  Comp.bind (Comp.emit .wordCmp (decide (ru = rv))) fun same =>
  if !same then
    Comp.pure none
  else
    Comp.bind (Comp.emit .arrayRead (idx.firstPos (Fin.castSucc u))) fun pu =>
    Comp.bind (Comp.emit .arrayRead (idx.firstPos (Fin.castSucc v))) fun pv =>
    Comp.bind (Comp.emit .wordCmp (decide (pu.val ≤ pv.val))) fun ord =>
    let l : Fin idx.euler.size := if ord then pu else pv
    let r : Fin idx.euler.size := if ord then pv else pu
    have hBpos : 0 < idx.B := by rw [idx.hB]; exact blockParam_pos (k + 1)
    have hbl_lt : l.val / idx.B < idx.numBlocks := by
      rw [idx.hnumBlocks]
      have h1 : l.val < idx.euler.size := l.isLt
      have h2 : l.val / idx.B * idx.B + idx.B ≤ idx.euler.size + idx.B - 1 := by
        have := Nat.div_mul_le_self l.val idx.B; omega
      have h3 : (l.val / idx.B + 1) * idx.B ≤ idx.euler.size + idx.B - 1 := by
        have : (l.val / idx.B + 1) * idx.B = l.val / idx.B * idx.B + idx.B := by ring
        omega
      have h4 : l.val / idx.B + 1 ≤ (idx.euler.size + idx.B - 1) / idx.B :=
        (Nat.le_div_iff_mul_le hBpos).mpr h3
      omega
    have hbr_lt : r.val / idx.B < idx.numBlocks := by
      rw [idx.hnumBlocks]
      have h1 : r.val < idx.euler.size := r.isLt
      have h2 : r.val / idx.B * idx.B + idx.B ≤ idx.euler.size + idx.B - 1 := by
        have := Nat.div_mul_le_self r.val idx.B; omega
      have h3 : (r.val / idx.B + 1) * idx.B ≤ idx.euler.size + idx.B - 1 := by
        have : (r.val / idx.B + 1) * idx.B = r.val / idx.B * idx.B + idx.B := by ring
        omega
      have h4 : r.val / idx.B + 1 ≤ (idx.euler.size + idx.B - 1) / idx.B :=
        (Nat.le_div_iff_mul_le hBpos).mpr h3
      omega
    let bl : Fin idx.numBlocks := ⟨l.val / idx.B, hbl_lt⟩
    let br : Fin idx.numBlocks := ⟨r.val / idx.B, hbr_lt⟩
    Comp.bind (Comp.emit .wordCmp (decide (bl.val = br.val))) fun sameBlk =>
    if sameBlk then
      Comp.bind (Comp.emit .arrayRead (idx.signCode bl)) fun mask =>
      let offL : Fin idx.B := ⟨l.val % idx.B, Nat.mod_lt _ hBpos⟩
      let offR : Fin idx.B := ⟨r.val % idx.B, Nat.mod_lt _ hBpos⟩
      Comp.bind (Comp.emit .arrayRead (idx.microTable mask offL offR)) fun off =>
      let posVal := bl.val * idx.B + off.val
      Comp.bind (Comp.emit .arrayRead (if h : posVal < idx.euler.size then idx.euler[posVal] else Fin.last k)) fun w =>
      Comp.pure (if hw : w.val < k then some ⟨w.val, hw⟩ else none)
    else
      Comp.bind (Comp.emit .arrayRead (idx.signCode bl)) fun maskL =>
      let offL : Fin idx.B := ⟨l.val % idx.B, Nat.mod_lt _ hBpos⟩
      let offLEnd : Fin idx.B := ⟨idx.B - 1, by omega⟩
      Comp.bind (Comp.emit .arrayRead (idx.microTable maskL offL offLEnd)) fun offBestL =>
      let posLVal := bl.val * idx.B + offBestL.val
      let posL : Fin idx.euler.size := if h : posLVal < idx.euler.size then ⟨posLVal, h⟩ else l
      Comp.bind (Comp.emit .arrayRead (idx.signCode br)) fun maskR =>
      let offRStart : Fin idx.B := ⟨0, hBpos⟩
      let offR : Fin idx.B := ⟨r.val % idx.B, Nat.mod_lt _ hBpos⟩
      Comp.bind (Comp.emit .arrayRead (idx.microTable maskR offRStart offR)) fun offBestR =>
      let posRVal := br.val * idx.B + offBestR.val
      let posR : Fin idx.euler.size := if h : posRVal < idx.euler.size then ⟨posRVal, h⟩ else r
      Comp.bind (Comp.emit .wordCmp (minDepthPos F.augment idx.euler posL posR)) fun bestEnds =>
      Comp.bind (Comp.emit .wordCmp (decide (bl.val + 1 < br.val))) fun hasMid =>
      if hasMid then
        let h := br.val - (bl.val + 1)
        let hFin : Fin (2 * (k + 1) + 1) :=
          if hh : h < 2 * (k + 1) + 1 then ⟨h, hh⟩ else ⟨0, by omega⟩
        Comp.bind (Comp.emit .arrayRead (idx.floorLog hFin)) fun j =>
        let jFin : Fin idx.sparseLevels :=
          if hj : j < idx.sparseLevels then ⟨j, hj⟩ else ⟨0, by rw [idx.hsparseLevels]; omega⟩
        let bMid1 : Fin idx.numBlocks :=
          if hb1 : bl.val + 1 < idx.numBlocks then ⟨bl.val + 1, hb1⟩ else bl
        let bMid2 : Fin idx.numBlocks :=
          if hb2 : br.val - 2 ^ jFin.val < idx.numBlocks then ⟨br.val - 2 ^ jFin.val, hb2⟩ else br
        Comp.bind (Comp.emit .arrayRead (idx.sparseTable jFin bMid1)) fun posM1 =>
        Comp.bind (Comp.emit .arrayRead (idx.sparseTable jFin bMid2)) fun posM2 =>
        Comp.bind (Comp.emit .wordCmp (minDepthPos F.augment idx.euler posM1 posM2)) fun bestMid =>
        Comp.bind (Comp.emit .wordCmp (minDepthPos F.augment idx.euler bestEnds bestMid)) fun best =>
        Comp.bind (Comp.emit .arrayRead idx.euler[best.val]) fun w =>
        Comp.pure (if hw : w.val < k then some ⟨w.val, hw⟩ else none)
      else
        Comp.bind (Comp.emit .arrayRead idx.euler[bestEnds.val]) fun w =>
        Comp.pure (if hw : w.val < k then some ⟨w.val, hw⟩ else none)

private theorem bind_emit_val {α β : Type} (op : Op) (v : α) (f : α → Comp β) :
    (Comp.bind (Comp.emit op v) f).val = (f v).val := rfl

private theorem bind_emit_cost {α β : Type} (op : Op) (v : α) (f : α → Comp β) :
    (Comp.bind (Comp.emit op v) f).cost = 1 + (f v).cost := by
  simp [Comp.bind, Comp.emit, Comp.cost]; omega

private theorem comp_ite_cost_le {α : Type} (c : Prop) [Decidable c] (a b : Comp α) (m : ℕ)
    (ha : a.cost ≤ m) (hb : b.cost ≤ m) : (if c then a else b).cost ≤ m := by
  split_ifs <;> assumption

/-- **Lemma 3.7 Query Cost**: every LCA query takes at most `20` unit-cost operations. -/
theorem queryLCA_cost_le {k : ℕ} {F : RootedForest k} (idx : LCAIndex F) (u v : Fin k) :
    (queryLCA idx u v).cost ≤ 20 := by
  unfold queryLCA
  simp only [bind_emit_cost]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (comp_ite_cost_le _ _ _ 17 ?_ ?_) 1) 1) 1) (by omega)
  · simp only [Comp.pure_cost]; omega
  · simp only [bind_emit_cost]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (comp_ite_cost_le _ _ _ 13 ?_ ?_) 1) 1) 1) 1) (by omega)
    · simp only [bind_emit_cost, Comp.pure_cost]; omega
    · simp only [bind_emit_cost]
      refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.add_le_add_left
          (comp_ite_cost_le _ _ _ 7 ?_ ?_) 1) 1) 1) 1) 1) 1) (by omega)
      · simp only [bind_emit_cost, Comp.pure_cost]; omega
      · simp only [bind_emit_cost, Comp.pure_cost]; omega

/-- **Lemma 3.7 Exact Correctness**: `queryLCA` returns the exact mathematical `F.lca u v`. -/
theorem queryLCA_val {k : ℕ} {F : RootedForest k} (idx : LCAIndex F) (u v : Fin k) :
    (queryLCA idx u v).val = F.lca u v := by
  have hBpos : 0 < idx.B := by rw [idx.hB]; exact blockParam_pos (k + 1)
  have hadj : AdjDepthStep F.augment idx.euler.toList := by
    rw [idx.heuler_eq]; exact eulerSubtree_adjDepthStep F.augment (Fin.last k)
  unfold queryLCA
  simp only [bind_emit_val]
  rw [idx.hcompRoot u, idx.hcompRoot v]
  by_cases hsame : F.rootOf u = F.rootOf v
  · have hsame' : F.sameComponent u v := hsame
    simp only [decide_eq_true hsame, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_emit_val]
    set pu := idx.firstPos (Fin.castSucc u)
    set pv := idx.firstPos (Fin.castSucc v)
    set ord := decide (pu.val ≤ pv.val)
    set l : Fin idx.euler.size := if ord then pu else pv
    set r : Fin idx.euler.size := if ord then pv else pu
    have hlr : l.val ≤ r.val := by
      dsimp only [l, r, ord]
      by_cases h : pu.val ≤ pv.val <;> simp [h]; omega
    have hlca_aug : F.augment.lca idx.euler[l.val] idx.euler[r.val] =
        (F.lca u v).map Fin.castSucc := by
      have hpu := idx.hfirstPos (Fin.castSucc u)
      have hpv := idx.hfirstPos (Fin.castSucc v)
      dsimp only [l, r, ord]
      by_cases h : pu.val ≤ pv.val
      · simp only [decide_eq_true h, ↓reduceIte]
        dsimp only [pu, pv]; rw [hpu, hpv]
        exact F.augment_lca_same u v hsame'
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
        dsimp only [pu, pv]; rw [hpu, hpv, F.augment.lca_comm]
        exact F.augment_lca_same u v hsame'
    have hrange := eulerSubtree_range_lca F.augment (Fin.last k) l.val r.val hlr
      (by rw [← idx.heuler_eq]; exact r.isLt)
    have hget : ∀ (p : ℕ) (hp : p < idx.euler.size),
        (eulerSubtree F.augment (Fin.last k))[p]'(by rw [← idx.heuler_eq]; exact hp) = idx.euler[p] := by
      intro p hp
      have : idx.euler.toList[p]'(by simpa using hp) = idx.euler[p] := Array.getElem_toList hp
      simpa [idx.heuler_eq] using this
    obtain ⟨w, hw_lca, hw_anc, ⟨pw, hpw_lt, hpw_l, hpw_r, hpw_eq⟩⟩ := hrange
    have hw_lca' : F.augment.lca idx.euler[l.val] idx.euler[r.val] = some w := by
      simpa [hget l.val l.isLt, hget r.val r.isLt] using hw_lca
    have hpw_lt' : pw < idx.euler.size := by rw [← idx.heuler_eq] at hpw_lt; exact hpw_lt
    have hpw_eq' : idx.euler[pw]'hpw_lt' = w := by
      rw [← hget pw hpw_lt']; exact hpw_eq
    cases hlca_orig : F.lca u v with
    | none => exact absurd ((F.lca_eq_none_iff u v).mp hlca_orig) (not_not.mpr hsame')
    | some w0 =>
      rw [hlca_orig, Option.map_some] at hlca_aug
      have hw_eq : w = Fin.castSucc w0 := by
        rw [hlca_aug] at hw_lca'; exact Option.some.inj hw_lca'.symm
      have hbest_eq : ∀ best : Fin idx.euler.size,
          l.val ≤ best.val → best.val ≤ r.val →
          (∀ p (hp : p < idx.euler.size), l.val ≤ p → p ≤ r.val →
            F.augment.depth idx.euler[best.val] ≤ F.augment.depth idx.euler[p]) →
          (if hw : (idx.euler[best.val]).val < k then some ⟨(idx.euler[best.val]).val, hw⟩ else none) = some w0 := by
        intro best hb1 hb2 hmin
        have hanc : F.augment.IsAncestor w idx.euler[best.val] := by
          rw [← hget best.val best.isLt]
          exact hw_anc best.val (by rw [← idx.heuler_eq]; exact best.isLt) hb1 hb2
        have hle1 : F.augment.depth w ≤ F.augment.depth idx.euler[best.val] := hanc.1
        have hle2 : F.augment.depth idx.euler[best.val] ≤ F.augment.depth w := by
          rw [← hpw_eq']
          exact hmin pw hpw_lt' hpw_l hpw_r
        have hdep_eq : F.augment.depth w = F.augment.depth idx.euler[best.val] := le_antisymm hle1 hle2
        have heq_w : idx.euler[best.val] = w :=
          (F.augment.isAncestor_of_eq_depth hanc (F.augment.isAncestor_refl _) hdep_eq).symm
        rw [heq_w, hw_eq]
        simp [w0.isLt]
      have hmicro_block : ∀ (blk : Fin idx.numBlocks) (a b : Fin idx.B)
          (hab : a.val ≤ b.val) (hbound : blk.val * idx.B + b.val < idx.euler.size),
          let off := idx.microTable (idx.signCode blk) a b
          blk.val * idx.B + a.val ≤ blk.val * idx.B + off.val ∧
          blk.val * idx.B + off.val ≤ blk.val * idx.B + b.val ∧
          ∀ p (hp : p < idx.euler.size), blk.val * idx.B + a.val ≤ p → p ≤ blk.val * idx.B + b.val →
            F.augment.depth (idx.euler[blk.val * idx.B + off.val]'(by
              have hle : off.val ≤ b.val := by
                dsimp only [off]; rw [idx.hmicroTable, idx.hsignCode]
                exact (microArgMin_spec _ a.val b.val hab).2.1
              omega)) ≤ F.augment.depth idx.euler[p] := by
        intro blk a b hab hbound
        dsimp only
        have hoff_eq : (idx.microTable (idx.signCode blk) a b).val =
            microArgMin (blockSignMask F.augment idx.euler idx.B blk.val) a.val b.val := by
          rw [idx.hmicroTable, idx.hsignCode]
        have hspec := microArgMin_spec (blockSignMask F.augment idx.euler idx.B blk.val) a.val b.val hab
        rw [← hoff_eq] at hspec
        refine ⟨by omega, by omega, fun p hp hp1 hp2 => ?_⟩
        set rp := p - blk.val * idx.B
        have hrp_a : a.val ≤ rp := by omega
        have hrp_b : rp ≤ b.val := by omega
        have hrp_B : rp < idx.B := by omega
        have hoff_B : (idx.microTable (idx.signCode blk) a b).val < idx.B := (idx.microTable _ _ _).isLt
        have hrel1 := relDepth_blockSignMask F.augment idx.euler hadj idx.B blk.val _ hoff_B (by omega)
        have hrel2 := relDepth_blockSignMask F.augment idx.euler hadj idx.B blk.val rp hrp_B (by omega)
        have hmin_rel := hspec.2.2 rp hrp_a hrp_b
        have hp_eq : blk.val * idx.B + rp = p := by omega
        have hZ : (F.augment.depth (idx.euler[blk.val * idx.B + (idx.microTable (idx.signCode blk) a b).val]'(by omega)) : ℤ)
            ≤ (F.augment.depth idx.euler[p] : ℤ) := by
          have : (F.augment.depth (idx.euler[blk.val * idx.B + rp]'(by omega)) : ℤ) = (F.augment.depth idx.euler[p] : ℤ) := by
            simp only [hp_eq]
          omega
        exact_mod_cast hZ
      set bl : Fin idx.numBlocks := ⟨l.val / idx.B, by
        rw [idx.hnumBlocks]
        have h1 : l.val < idx.euler.size := l.isLt
        have h2 : l.val / idx.B * idx.B + idx.B ≤ idx.euler.size + idx.B - 1 := by
          have := Nat.div_mul_le_self l.val idx.B; omega
        have h3 : (l.val / idx.B + 1) * idx.B ≤ idx.euler.size + idx.B - 1 := by
          have : (l.val / idx.B + 1) * idx.B = l.val / idx.B * idx.B + idx.B := by ring
          omega
        have h4 := (Nat.le_div_iff_mul_le hBpos).mpr h3
        omega⟩
      set br : Fin idx.numBlocks := ⟨r.val / idx.B, by
        rw [idx.hnumBlocks]
        have h1 : r.val < idx.euler.size := r.isLt
        have h2 : r.val / idx.B * idx.B + idx.B ≤ idx.euler.size + idx.B - 1 := by
          have := Nat.div_mul_le_self r.val idx.B; omega
        have h3 : (r.val / idx.B + 1) * idx.B ≤ idx.euler.size + idx.B - 1 := by
          have : (r.val / idx.B + 1) * idx.B = r.val / idx.B * idx.B + idx.B := by ring
          omega
        have h4 := (Nat.le_div_iff_mul_le hBpos).mpr h3
        omega⟩
      have hbl_div : bl.val * idx.B + l.val % idx.B = l.val := by
        dsimp only [bl]; linarith [Nat.div_add_mod l.val idx.B]
      have hbr_div : br.val * idx.B + r.val % idx.B = r.val := by
        dsimp only [br]; linarith [Nat.div_add_mod r.val idx.B]
      have hr_lt : r.val < idx.euler.size := r.isLt
      have hl_lt : l.val < idx.euler.size := l.isLt
      change (if decide (l.val / idx.B = r.val / idx.B) = true then (_ : Comp (Option (Fin k))) else _).val = some w0
      by_cases hsameBlk : l.val / idx.B = r.val / idx.B
      · simp only [decide_eq_true hsameBlk, ↓reduceIte, bind_emit_val, Comp.pure_val]
        have hbl_eq_br : bl.val = br.val := hsameBlk
        have hmul_eq : bl.val * idx.B = br.val * idx.B := by rw [hbl_eq_br]
        have hmod_le : l.val % idx.B ≤ r.val % idx.B := by omega
        have hm := hmicro_block bl ⟨l.val % idx.B, Nat.mod_lt _ hBpos⟩ ⟨r.val % idx.B, Nat.mod_lt _ hBpos⟩
          hmod_le (by dsimp; omega)
        have hpos_lt : bl.val * idx.B + (idx.microTable (idx.signCode bl) ⟨l.val % idx.B, Nat.mod_lt _ hBpos⟩
            ⟨r.val % idx.B, Nat.mod_lt _ hBpos⟩).val < idx.euler.size := by
          have := hm.2.1; dsimp at this; omega
        have hpos_lt' : l.val / idx.B * idx.B + (idx.microTable (idx.signCode bl) ⟨l.val % idx.B, Nat.mod_lt _ hBpos⟩
            ⟨r.val % idx.B, Nat.mod_lt _ hBpos⟩).val < idx.euler.size := hpos_lt
        rw [dite_cond_eq_true (eq_true hpos_lt')]
        exact hbest_eq ⟨_, hpos_lt⟩ (by dsimp only; have := hm.1; dsimp at this; omega)
          (by dsimp only; have := hm.2.1; dsimp at this; omega)
          (fun p hp hp1 hp2 => hm.2.2 p hp (by dsimp; omega) (by dsimp; omega))
      · simp only [decide_eq_false hsameBlk, Bool.false_eq_true, ↓reduceIte, bind_emit_val]
        have hbl_ne_br : bl.val ≠ br.val := hsameBlk
        have hbl_lt_br : bl.val < br.val := by
          have : bl.val ≤ br.val := Nat.div_le_div_right hlr
          omega
        have hleft_bound : bl.val * idx.B + (idx.B - 1) < idx.euler.size := by
          have h1 : (bl.val + 1) * idx.B ≤ br.val * idx.B := Nat.mul_le_mul_right idx.B hbl_lt_br
          have h2 : (bl.val + 1) * idx.B = bl.val * idx.B + idx.B := by ring
          omega
        have hmL := hmicro_block bl ⟨l.val % idx.B, Nat.mod_lt _ hBpos⟩ ⟨idx.B - 1, by omega⟩
          (by dsimp; have := Nat.mod_lt l.val hBpos; omega) (by dsimp; exact hleft_bound)
        set offBestL := idx.microTable (idx.signCode bl) ⟨l.val % idx.B, Nat.mod_lt _ hBpos⟩ ⟨idx.B - 1, by omega⟩
        have hposL_lt : bl.val * idx.B + offBestL.val < idx.euler.size := by
          have := hmL.2.1; dsimp at this; omega
        have hmR := hmicro_block br ⟨0, hBpos⟩ ⟨r.val % idx.B, Nat.mod_lt _ hBpos⟩
          (Nat.zero_le _) (by dsimp; omega)
        set offBestR := idx.microTable (idx.signCode br) ⟨0, hBpos⟩ ⟨r.val % idx.B, Nat.mod_lt _ hBpos⟩
        have hposR_lt : br.val * idx.B + offBestR.val < idx.euler.size := by
          have := hmR.2.1; dsimp at this; omega
        have hposL_lt' : l.val / idx.B * idx.B + offBestL.val < idx.euler.size := hposL_lt
        have hposR_lt' : r.val / idx.B * idx.B + offBestR.val < idx.euler.size := hposR_lt
        rw [dite_cond_eq_true (eq_true hposL_lt'), dite_cond_eq_true (eq_true hposR_lt')]
        set posL : Fin idx.euler.size := ⟨bl.val * idx.B + offBestL.val, hposL_lt⟩
        set posR : Fin idx.euler.size := ⟨br.val * idx.B + offBestR.val, hposR_lt⟩
        set bestEnds := minDepthPos F.augment idx.euler posL posR
        have hposL_in : l.val ≤ posL.val ∧ posL.val ≤ r.val := by
          have h1 : (bl.val + 1) * idx.B ≤ br.val * idx.B := Nat.mul_le_mul_right idx.B hbl_lt_br
          have h2 : (bl.val + 1) * idx.B = bl.val * idx.B + idx.B := by ring
          have hL1 := hmL.1; have hL2 := hmL.2.1; dsimp at hL1 hL2
          dsimp only [posL]; omega
        have hposR_in : l.val ≤ posR.val ∧ posR.val ≤ r.val := by
          have h1 : (bl.val + 1) * idx.B ≤ br.val * idx.B := Nat.mul_le_mul_right idx.B hbl_lt_br
          have h2 : (bl.val + 1) * idx.B = bl.val * idx.B + idx.B := by ring
          have hmodL := Nat.mod_lt l.val hBpos
          have hR1 := hmR.1; have hR2 := hmR.2.1; dsimp at hR1 hR2
          dsimp only [posR]; omega
        have hbestEnds_in : l.val ≤ bestEnds.val ∧ bestEnds.val ≤ r.val := by
          dsimp only [bestEnds]
          rcases minDepthPos_eq_or F.augment idx.euler posL posR with h | h <;> rw [h]
          · exact hposL_in
          · exact hposR_in
        change (if decide (l.val / idx.B + 1 < r.val / idx.B) = true then (_ : Comp (Option (Fin k))) else _).val = some w0
        by_cases hmid : l.val / idx.B + 1 < r.val / idx.B
        · simp only [decide_eq_true hmid, ↓reduceIte, bind_emit_val, Comp.pure_val]
          let h := r.val / idx.B - (l.val / idx.B + 1)
          have hsub_le : h ≤ r.val / idx.B := Nat.sub_le _ _
          have hh_pos : 0 < h := by dsimp only [h]; omega
          have hh_lt : h < 2 * (k + 1) + 1 := by
            have h1 : r.val / idx.B < idx.numBlocks := br.isLt
            have h2 : idx.numBlocks ≤ idx.euler.size := by
              rw [idx.hnumBlocks]
              have hB2 : 2 ≤ idx.B := by rw [idx.hB]; exact blockParam_ge_two (k + 1)
              have hm1 : idx.euler.size * 2 ≤ idx.euler.size * idx.B := Nat.mul_le_mul_left _ hB2
              have hm2 : (idx.euler.size + 1) * idx.B = idx.euler.size * idx.B + idx.B := by ring
              have hlt : idx.euler.size + idx.B - 1 < (idx.euler.size + 1) * idx.B := by
                have := idx.heuler_size; omega
              exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hBpos).mpr hlt)
            have heul := idx.heuler_size
            omega
          rw [dite_eq_left_of_eq_true (eq_true hh_lt)]
          have hfl : idx.floorLog ⟨h, hh_lt⟩ = Nat.log 2 h := idx.hfloorLog ⟨h, hh_lt⟩
          let j := Nat.log 2 h
          have hj_lt : j < idx.sparseLevels := by
            rw [idx.hsparseLevels]
            have h1 : r.val / idx.B < idx.numBlocks := br.isLt
            have : h ≤ idx.numBlocks := by omega
            have := Nat.log_mono_right (b := 2) this
            dsimp only [j]; omega
          have hb1_lt : l.val / idx.B + 1 < idx.numBlocks := by have : r.val / idx.B < idx.numBlocks := br.isLt; omega
          have hpow_le : 2 ^ j ≤ r.val / idx.B - (l.val / idx.B + 1) := Nat.pow_log_le_self 2 (by omega)
          have hpow_le_r : 2 ^ j ≤ r.val / idx.B := le_trans hpow_le hsub_le
          have hsub_add : r.val / idx.B - 2 ^ j + 2 ^ j = r.val / idx.B := Nat.sub_add_cancel hpow_le_r
          have hpow_gt : r.val / idx.B - (l.val / idx.B + 1) < 2 ^ j + 2 ^ j := by
            have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) h
            rw [pow_succ, mul_two] at this; exact this
          have hb2_lt : r.val / idx.B - 2 ^ j < idx.numBlocks := by have : r.val / idx.B < idx.numBlocks := br.isLt; omega
          rw [hfl]
          rw [dite_eq_left_of_eq_true (eq_true hj_lt), dite_eq_left_of_eq_true (eq_true hb1_lt), dite_eq_left_of_eq_true (eq_true hb2_lt)]
          set posM1 := idx.sparseTable ⟨j, hj_lt⟩ ⟨l.val / idx.B + 1, hb1_lt⟩
          set posM2 := idx.sparseTable ⟨j, hj_lt⟩ ⟨r.val / idx.B - 2 ^ j, hb2_lt⟩
          set bestMid := minDepthPos F.augment idx.euler posM1 posM2
          set best := minDepthPos F.augment idx.euler bestEnds bestMid
          have hsp1 := idx.hsparseTable ⟨j, hj_lt⟩ ⟨l.val / idx.B + 1, hb1_lt⟩
            (by dsimp only; have : r.val / idx.B < idx.numBlocks := br.isLt; omega)
          have hsp2 := idx.hsparseTable ⟨j, hj_lt⟩ ⟨r.val / idx.B - 2 ^ j, hb2_lt⟩
            (by dsimp only; rw [hsub_add]; exact le_of_lt br.isLt)
          have hl_div : l.val / idx.B * idx.B + l.val % idx.B = l.val := hbl_div
          have hr_div : r.val / idx.B * idx.B + r.val % idx.B = r.val := hbr_div
          have hposM1_in : l.val ≤ posM1.val ∧ posM1.val ≤ r.val := by
            have h1 : l.val < (l.val / idx.B + 1) * idx.B := by
              have := Nat.mod_lt l.val hBpos
              have : (l.val / idx.B + 1) * idx.B = l.val / idx.B * idx.B + idx.B := by ring
              omega
            have h2 : (l.val / idx.B + 1 + 2 ^ j) * idx.B ≤ (r.val / idx.B) * idx.B :=
              Nat.mul_le_mul_right idx.B (by omega)
            have hs1 : (l.val / idx.B + 1) * idx.B ≤ posM1.val := hsp1.1
            have hs2 : posM1.val < (l.val / idx.B + 1 + 2 ^ j) * idx.B := hsp1.2.1
            omega
          have hposM2_in : l.val ≤ posM2.val ∧ posM2.val ≤ r.val := by
            have h1 : l.val < (l.val / idx.B + 1) * idx.B := by
              have := Nat.mod_lt l.val hBpos
              have : (l.val / idx.B + 1) * idx.B = l.val / idx.B * idx.B + idx.B := by ring
              omega
            have h1' : (l.val / idx.B + 1) * idx.B ≤ (r.val / idx.B - 2 ^ j) * idx.B :=
              Nat.mul_le_mul_right idx.B (by omega)
            have h2 : (r.val / idx.B - 2 ^ j + 2 ^ j) * idx.B = (r.val / idx.B) * idx.B := by
              rw [hsub_add]
            have hs1 : (r.val / idx.B - 2 ^ j) * idx.B ≤ posM2.val := hsp2.1
            have hs2 : posM2.val < (r.val / idx.B - 2 ^ j + 2 ^ j) * idx.B := hsp2.2.1
            omega
          have hbestMid_in : l.val ≤ bestMid.val ∧ bestMid.val ≤ r.val := by
            dsimp only [bestMid]
            rcases minDepthPos_eq_or F.augment idx.euler posM1 posM2 with h | h <;> rw [h]
            · exact hposM1_in
            · exact hposM2_in
          have hbest_in : l.val ≤ best.val ∧ best.val ≤ r.val := by
            dsimp only [best]
            rcases minDepthPos_eq_or F.augment idx.euler bestEnds bestMid with h | h <;> rw [h]
            · exact hbestEnds_in
            · exact hbestMid_in
          apply hbest_eq best hbest_in.1 hbest_in.2
          intro p hp hp1 hp2
          by_cases hpl : p < (l.val / idx.B + 1) * idx.B
          · have hmulL : (l.val / idx.B + 1) * idx.B = l.val / idx.B * idx.B + idx.B := by ring
            have hpl' : p < bl.val * idx.B + idx.B := by change p < l.val / idx.B * idx.B + idx.B; omega
            exact le_trans (minDepthPos_le_left _ _ _ _)
              (le_trans (minDepthPos_le_left _ _ _ _) (hmL.2.2 p hp (by dsimp; omega) (by dsimp; omega)))
          · by_cases hpr : (r.val / idx.B) * idx.B ≤ p
            · exact le_trans (minDepthPos_le_left _ _ _ _)
                (le_trans (minDepthPos_le_right _ _ _ _) (hmR.2.2 p hp (by dsimp; exact hpr) (by dsimp; omega)))
            · by_cases hpm : p < (l.val / idx.B + 1 + 2 ^ j) * idx.B
              · exact le_trans (minDepthPos_le_right _ _ _ _)
                  (le_trans (minDepthPos_le_left _ _ _ _) (hsp1.2.2 p hp (by dsimp; omega) (by dsimp; exact hpm)))
              · have hge2 : (r.val / idx.B - 2 ^ j) * idx.B ≤ p := by
                  have : r.val / idx.B - 2 ^ j ≤ l.val / idx.B + 1 + 2 ^ j := by omega
                  have := Nat.mul_le_mul_right idx.B this
                  omega
                have hlt2 : p < (r.val / idx.B - 2 ^ j + 2 ^ j) * idx.B := by
                  rw [hsub_add]; omega
                exact le_trans (minDepthPos_le_right _ _ _ _)
                  (le_trans (minDepthPos_le_right _ _ _ _) (hsp2.2.2 p hp (by dsimp; exact hge2) (by dsimp; exact hlt2)))
        · simp only [decide_eq_false hmid, Bool.false_eq_true, ↓reduceIte, bind_emit_val, Comp.pure_val]
          have hbl_lt_r : l.val / idx.B < r.val / idx.B := hbl_lt_br
          have hbr_eq : r.val / idx.B = l.val / idx.B + 1 := by omega
          apply hbest_eq bestEnds hbestEnds_in.1 hbestEnds_in.2
          intro p hp hp1 hp2
          by_cases hpl : p < (l.val / idx.B + 1) * idx.B
          · have hmulL : (l.val / idx.B + 1) * idx.B = l.val / idx.B * idx.B + idx.B := by ring
            have hpl' : p < bl.val * idx.B + idx.B := by change p < l.val / idx.B * idx.B + idx.B; omega
            exact le_trans (minDepthPos_le_left _ _ _ _) (hmL.2.2 p hp (by dsimp; omega) (by dsimp; omega))
          · have hpr' : br.val * idx.B ≤ p := by change (r.val / idx.B) * idx.B ≤ p; rw [hbr_eq]; omega
            exact le_trans (minDepthPos_le_right _ _ _ _) (hmR.2.2 p hp (by dsimp; exact hpr') (by dsimp; omega))
  · simp only [decide_eq_false hsame, Bool.not_false, ↓reduceIte, Comp.pure_val]
    exact ((F.lca_eq_none_iff u v).mpr hsame).symm

end LCAPrimitive

/-! ## Section 5: Level Ancestors (Lemma 3.8 / `lem:marked-queries`) -/

section LevelAncestors

/-! ### Postorder Residual-Size Marking -/

/-- Postorder residual subtree size before resetting to `0` at threshold `B`. -/
def resSum {n : ℕ} (T : RootedForest n) (B : ℕ) (v : Fin n) : ℕ :=
  1 + ((children T v).attach.map (fun x => if B ≤ resSum T B x.1 then 0 else resSum T B x.1)).sum
termination_by n - T.depth v
decreasing_by exact child_depth_lt T x.2

def resReturn {n : ℕ} (T : RootedForest n) (B : ℕ) (v : Fin n) : ℕ :=
  if B ≤ resSum T B v then 0 else resSum T B v

def isPostMark {n : ℕ} (T : RootedForest n) (B : ℕ) (v : Fin n) : Bool :=
  decide (B ≤ resSum T B v)

theorem resSum_eq {n : ℕ} (T : RootedForest n) (B : ℕ) (v : Fin n) :
    resSum T B v = 1 + ((children T v).map (resReturn T B)).sum := by
  rw [resSum]
  exact congrArg (fun l => 1 + l.sum) (map_attach_eq (children T v) (resReturn T B))

/-- Number of postorder marks in the subtree of `v`. -/
def postMarkCount {n : ℕ} (T : RootedForest n) (B : ℕ) (v : Fin n) : ℕ :=
  (if isPostMark T B v then 1 else 0) +
    ((children T v).attach.map (fun x => postMarkCount T B x.1)).sum
termination_by n - T.depth v
decreasing_by exact child_depth_lt T x.2

theorem postMarkCount_eq {n : ℕ} (T : RootedForest n) (B : ℕ) (v : Fin n) :
    postMarkCount T B v =
      (if isPostMark T B v then 1 else 0) + ((children T v).map (postMarkCount T B)).sum := by
  rw [postMarkCount, map_attach_eq]

/-- Key accounting invariant (Lemma 3.8): every postorder mark pays for at least
`B` residual vertices removed from future sums. -/
theorem postMarkCount_accounting {n : ℕ} (T : RootedForest n) (B : ℕ) (v : Fin n) :
    B * postMarkCount T B v + resReturn T B v ≤ subtreeSize T v := by
  rw [postMarkCount_eq, subtreeSize_eq]
  have hsum : B * ((children T v).map (postMarkCount T B)).sum +
      ((children T v).map (resReturn T B)).sum ≤
      ((children T v).map (subtreeSize T)).sum := by
    have hch : ∀ c ∈ children T v,
        B * postMarkCount T B c + resReturn T B c ≤ subtreeSize T c := fun c hc =>
      postMarkCount_accounting T B c
    have h1 := list_sum_map_le (children T v)
      (fun c => B * postMarkCount T B c + resReturn T B c) (subtreeSize T) hch
    have hsplit : ∀ (l : List (Fin n)),
        (l.map (fun c => B * postMarkCount T B c + resReturn T B c)).sum =
        B * (l.map (postMarkCount T B)).sum + (l.map (resReturn T B)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ihr => simp [ihr]; ring
    rw [hsplit] at h1
    exact h1
  unfold resReturn isPostMark
  have hres := resSum_eq T B v
  by_cases hB : B ≤ resSum T B v
  · simp only [hB, ↓reduceIte, decide_true, add_zero]
    rw [Nat.mul_add, mul_one]
    omega
  · simp only [hB, ↓reduceIte, decide_false, Bool.false_eq_true, zero_add]
    omega
termination_by n - T.depth v
decreasing_by exact child_depth_lt T ‹_›

theorem postMarkCount_eq_card_filter {n : ℕ} (T : RootedForest n) (B : ℕ) (v : Fin n) :
    postMarkCount T B v = ((descSet T v).filter (fun x => isPostMark T B x = true)).card := by
  rw [postMarkCount_eq]
  have hpart : descSet T v = insert v ((children T v).toFinset.biUnion (descSet T)) := by
    ext x
    simp only [descSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, List.mem_toFinset, mem_children_iff]
    constructor
    · intro hvx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        have hlt : T.depth v < T.depth x := by
          rcases lt_or_eq_of_le hvx.1 with h | h
          · exact h
          · exfalso; apply hxv
            have := hvx.2; rw [h, T.ancestorAt_depth] at this; exact this
        let c := T.ancestorAt x (T.depth v + 1)
        refine ⟨c, ?_, T.isAncestor_ancestorAt (by omega)⟩
        have hc_anc : T.IsAncestor c x := T.isAncestor_ancestorAt (by omega)
        have hcd : T.depth c = T.depth v + 1 := T.depth_ancestorAt (by omega)
        cases hpc : T.parent c with
        | none => have := T.depth_root c hpc; omega
        | some p =>
          have hpd := T.depth_parent c p hpc
          have hp_anc := T.isAncestor_trans (T.isAncestor_parent hpc) hc_anc
          have hpeq := T.isAncestor_of_eq_depth hp_anc hvx (by omega)
          rw [hpeq]
    · rintro (hxv | ⟨c, hpc, hcx⟩)
      · rw [hxv]; exact T.isAncestor_refl v
      · exact T.isAncestor_trans (T.isAncestor_parent hpc) hcx
  have hv_not_mem : v ∉ (children T v).toFinset.biUnion (descSet T) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, mem_children_iff, descSet,
      Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro c hpc hcv
    have := T.depth_parent c v hpc
    have := hcv.1
    omega
  have hdisj : Set.PairwiseDisjoint ((children T v).toFinset : Set (Fin n))
      (fun c => (descSet T c).filter (fun x => isPostMark T B x = true)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_coe, List.mem_toFinset, mem_children_iff] at hc₁ hc₂
    simp only [Finset.mem_filter, descSet, Finset.mem_univ, true_and] at hx₁ hx₂
    have hd1 := T.depth_parent c₁ v hc₁
    have hd2 := T.depth_parent c₂ v hc₂
    exact hne (T.isAncestor_of_eq_depth hx₁.1 hx₂.1 (by omega))
  rw [hpart, Finset.filter_insert]
  have hfilt_biUnion : ((children T v).toFinset.biUnion (descSet T)).filter
      (fun x => isPostMark T B x = true) =
      (children T v).toFinset.biUnion
        (fun c => (descSet T c).filter (fun x => isPostMark T B x = true)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨⟨a, ha, hxa⟩, hpm⟩; exact ⟨a, ha, hxa, hpm⟩
    · rintro ⟨a, ha, hxa, hpm⟩; exact ⟨⟨a, ha, hxa⟩, hpm⟩
  have hv_not_mem' : v ∉ ((children T v).toFinset.biUnion (descSet T)).filter
      (fun x => isPostMark T B x = true) := fun h => hv_not_mem (Finset.mem_filter.mp h).1
  have hsum_eq : ((children T v).map (postMarkCount T B)).sum =
      (((children T v).toFinset.biUnion (descSet T)).filter
        (fun x => isPostMark T B x = true)).card := by
    rw [hfilt_biUnion, Finset.card_biUnion hdisj,
        sum_map_eq_toFinset_sum (children T v) (children_nodup T v)]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : c ∈ children T v := List.mem_toFinset.mp hc
    exact postMarkCount_eq_card_filter T B c
  by_cases hv : isPostMark T B v = true
  · simp only [hv, ↓reduceIte, Finset.card_insert_of_notMem hv_not_mem', hsum_eq]; omega
  · have hvf : isPostMark T B v = false := by cases h : isPostMark T B v <;> simp_all
    simp only [hvf, Bool.false_eq_true, ↓reduceIte, hsum_eq]; omega
termination_by n - T.depth v
decreasing_by exact child_depth_lt T hc'

/-- Marked vertices in the augmented tree `F.augment`: postorder marks plus the
augmented root `Fin.last k`. -/
def isMarked {k : ℕ} (F : RootedForest k) (B : ℕ) (v : Fin (k + 1)) : Bool :=
  isPostMark F.augment B v || decide (v = Fin.last k)

theorem isMarked_last {k : ℕ} (F : RootedForest k) (B : ℕ) :
    isMarked F B (Fin.last k) = true := by
  simp [isMarked]

theorem markCount_le {k : ℕ} (F : RootedForest k) (B : ℕ) (hB : 0 < B) :
    (Finset.univ.filter (fun v : Fin (k + 1) => isMarked F B v = true)).card ≤
      1 + (k + 1) / B := by
  have hpost := postMarkCount_accounting F.augment B (Fin.last k)
  have hsub := subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last
  rw [hsub] at hpost
  have hcard := postMarkCount_eq_card_filter F.augment B (Fin.last k)
  have hall : descSet F.augment (Fin.last k) = Finset.univ := by
    ext x; simp [descSet, F.augment_isAncestor_last x]
  rw [hall] at hcard
  have hpm_le : (Finset.univ.filter (fun v => isPostMark F.augment B v = true)).card ≤ (k + 1) / B := by
    rw [← hcard]
    exact (Nat.le_div_iff_mul_le hB).mpr (by rw [mul_comm]; omega)
  have hsub_set : Finset.univ.filter (fun v : Fin (k + 1) => isMarked F B v = true) ⊆
      insert (Fin.last k) (Finset.univ.filter (fun v => isPostMark F.augment B v = true)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMarked, Bool.or_eq_true,
      decide_eq_true_eq] at hv
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  calc (Finset.univ.filter (fun v : Fin (k + 1) => isMarked F B v = true)).card
      ≤ (insert (Fin.last k) (Finset.univ.filter (fun v => isPostMark F.augment B v = true))).card :=
        Finset.card_le_card hsub_set
    _ ≤ (Finset.univ.filter (fun v => isPostMark F.augment B v = true)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ 1 + (k + 1) / B := by omega

/-! ### Unmarked Components and Micro-Tree Shape Tables -/

/-- Unmarked children of `v` in `F.augment`. -/
def unmarkedChildren {k : ℕ} (F : RootedForest k) (B : ℕ) (v : Fin (k + 1)) : List (Fin (k + 1)) :=
  (children F.augment v).filter (fun c => !isMarked F B c)

theorem mem_unmarkedChildren_iff {k : ℕ} (F : RootedForest k) (B : ℕ) (v c : Fin (k + 1)) :
    c ∈ unmarkedChildren F B v ↔ F.augment.parent c = some v ∧ isMarked F B c = false := by
  simp [unmarkedChildren, mem_children_iff]

/-- Preorder list of vertices in the unmarked component rooted at `u`. -/
def unmarkedPreorder {k : ℕ} (F : RootedForest k) (B : ℕ) (u : Fin (k + 1)) : List (Fin (k + 1)) :=
  u :: ((unmarkedChildren F B u).attach.flatMap (fun x => unmarkedPreorder F B x.1))
termination_by (k + 1) - F.augment.depth u
decreasing_by
  exact child_depth_lt F.augment (List.mem_of_mem_filter x.2)

theorem unmarkedPreorder_eq {k : ℕ} (F : RootedForest k) (B : ℕ) (u : Fin (k + 1)) :
    unmarkedPreorder F B u =
      u :: ((unmarkedChildren F B u).flatMap (unmarkedPreorder F B)) := by
  rw [unmarkedPreorder, flatMap_attach_eq]

theorem unmarkedPreorder_length_eq_resSum {k : ℕ} (F : RootedForest k) (B : ℕ) (u : Fin (k + 1))
    (hu : isMarked F B u = false) :
    (unmarkedPreorder F B u).length = resSum F.augment B u := by
  rw [unmarkedPreorder_eq, resSum_eq]
  simp only [List.length_cons, List.length_flatMap]
  rw [Nat.add_comm _ 1]
  congr 1
  have h1 : ∀ c ∈ children F.augment u,
      (if (!isMarked F B c) = true then (unmarkedPreorder F B c).length else 0) =
      resReturn F.augment B c := by
    intro c hc
    by_cases hcm : isMarked F B c = true
    · simp only [hcm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne_last : c ≠ Fin.last k := by
        intro h; subst h
        have hp := (mem_children_iff F.augment u (Fin.last k)).mp hc
        simp at hp
      have hpm : isPostMark F.augment B c = true := by
        simp only [isMarked, hne_last, decide_false, Bool.or_false] at hcm
        exact hcm
      unfold resReturn
      have hB : B ≤ resSum F.augment B c := of_decide_eq_true hpm
      simp [hB]
    · have hcm' : isMarked F B c = false := by cases hm : isMarked F B c <;> simp_all
      simp only [hcm', Bool.not_false, ↓reduceIte]
      have hpm : isPostMark F.augment B c = false := by
        simp only [isMarked, Bool.or_eq_false_iff] at hcm'
        exact hcm'.1
      have hlt : ¬ B ≤ resSum F.augment B c := by
        intro hB; simp [isPostMark, hB] at hpm
      rw [unmarkedPreorder_length_eq_resSum F B c hcm']
      simp [resReturn, hlt]
  have hfilt_sum : ∀ (l : List (Fin (k + 1))) (p : Fin (k + 1) → Bool) (f : Fin (k + 1) → ℕ),
      ((l.filter p).map f).sum = (l.map (fun x => if p x = true then f x else 0)).sum := by
    intro l p f
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons, List.map_cons]
      cases hp : p a <;> simp [ih]
  rw [unmarkedChildren, hfilt_sum]
  exact congrArg List.sum (List.map_congr_left h1)
termination_by (k + 1) - F.augment.depth u
decreasing_by exact child_depth_lt F.augment hc

theorem unmarkedPreorder_length_lt {k : ℕ} (F : RootedForest k) (B : ℕ) (u : Fin (k + 1))
    (hu : isMarked F B u = false) :
    (unmarkedPreorder F B u).length < B := by
  rw [unmarkedPreorder_length_eq_resSum F B u hu]
  have hpm : isPostMark F.augment B u = false := (Bool.or_eq_false_iff.mp hu).1
  by_contra hge
  push Not at hge
  simp [isPostMark, hge] at hpm

/-- Top (root) of `v`'s unmarked component (when `v` is unmarked). -/
def compTop {k : ℕ} (F : RootedForest k) (B : ℕ) (v : Fin (k + 1)) : Fin (k + 1) :=
  match hp : F.augment.parent v with
  | none => v
  | some p => if isMarked F B p then v else compTop F B p
termination_by F.augment.depth v
decreasing_by
  have := F.augment.depth_parent v p hp; omega

private theorem mem_unmarkedPreorder_of_parent {k : ℕ} (F : RootedForest k) (B : ℕ)
    {v p : Fin (k + 1)} (hp : F.augment.parent v = some p) (hv : isMarked F B v = false)
    (u : Fin (k + 1)) (hpu : p ∈ unmarkedPreorder F B u) :
    v ∈ unmarkedPreorder F B u := by
  rw [unmarkedPreorder_eq] at hpu ⊢
  rcases List.mem_cons.mp hpu with hpu_eq | hmem
  · apply List.mem_cons_of_mem
    rw [List.mem_flatMap]
    refine ⟨v, (mem_unmarkedChildren_iff F B u v).mpr ⟨hpu_eq ▸ hp, hv⟩, ?_⟩
    rw [unmarkedPreorder_eq]; exact List.mem_cons_self ..
  · apply List.mem_cons_of_mem
    rw [List.mem_flatMap] at hmem ⊢
    obtain ⟨c, hc, hpc⟩ := hmem
    exact ⟨c, hc, mem_unmarkedPreorder_of_parent F B hp hv c hpc⟩
termination_by (k + 1) - F.augment.depth u
decreasing_by exact child_depth_lt F.augment (List.mem_of_mem_filter hc)

theorem compTop_spec {k : ℕ} (F : RootedForest k) (B : ℕ) (v : Fin (k + 1))
    (hv : isMarked F B v = false) :
    isMarked F B (compTop F B v) = false ∧
    F.augment.IsAncestor (compTop F B v) v ∧
    (∃ p, F.augment.parent (compTop F B v) = some p ∧ isMarked F B p = true) ∧
    v ∈ unmarkedPreorder F B (compTop F B v) := by
  rw [compTop]
  cases hp : F.augment.parent v with
  | none =>
    exfalso
    have hlast : v = Fin.last k := by
      by_cases hlt : v.val < k
      · exfalso
        dsimp only [RootedForest.augment] at hp
        simp only [hlt, ↓reduceDIte] at hp
        cases hfp : F.parent ⟨v.val, hlt⟩ <;> rw [hfp] at hp <;> cases hp
      · ext; simp; omega
    rw [hlast, isMarked_last] at hv; cases hv
  | some p =>
    dsimp only
    split_ifs with hmp
    · refine ⟨hv, F.augment.isAncestor_refl v, ⟨p, hp, hmp⟩, ?_⟩
      rw [unmarkedPreorder_eq]; exact List.mem_cons_self ..
    · have hmp' : isMarked F B p = false := by cases h : isMarked F B p <;> simp_all
      have ih := compTop_spec F B p hmp'
      refine ⟨ih.1, F.augment.isAncestor_trans ih.2.1 (F.augment.isAncestor_parent hp), ih.2.2.1, ?_⟩
      exact mem_unmarkedPreorder_of_parent F B hp hv (compTop F B p) ih.2.2.2
termination_by F.augment.depth v
decreasing_by
  have := F.augment.depth_parent v p hp; omega

/-- DFS enter/leave bit encoding of the unmarked component rooted at `u`:
`true` on entering a vertex, `false` on leaving. -/
def unmarkedShapeBits {k : ℕ} (F : RootedForest k) (B : ℕ) (u : Fin (k + 1)) : List Bool :=
  true :: ((unmarkedChildren F B u).attach.flatMap (fun x => unmarkedShapeBits F B x.1)) ++ [false]
termination_by (k + 1) - F.augment.depth u
decreasing_by exact child_depth_lt F.augment (List.mem_of_mem_filter x.2)

theorem unmarkedShapeBits_eq {k : ℕ} (F : RootedForest k) (B : ℕ) (u : Fin (k + 1)) :
    unmarkedShapeBits F B u =
      true :: ((unmarkedChildren F B u).flatMap (unmarkedShapeBits F B)) ++ [false] := by
  rw [unmarkedShapeBits, flatMap_attach_eq]

theorem unmarkedShapeBits_length {k : ℕ} (F : RootedForest k) (B : ℕ) (u : Fin (k + 1)) :
    (unmarkedShapeBits F B u).length = 2 * (unmarkedPreorder F B u).length := by
  rw [unmarkedShapeBits_eq, unmarkedPreorder_eq]
  simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil,
    zero_add, List.length_flatMap]
  have hmap : ((unmarkedChildren F B u).map (fun c => (unmarkedShapeBits F B c).length)).sum =
      2 * ((unmarkedChildren F B u).map (fun c => (unmarkedPreorder F B c).length)).sum := by
    have hcongr : ∀ c ∈ unmarkedChildren F B u,
        (unmarkedShapeBits F B c).length = 2 * (unmarkedPreorder F B c).length := fun c hc =>
      unmarkedShapeBits_length F B c
    rw [List.map_congr_left hcongr]
    generalize unmarkedChildren F B u = cs
    induction cs with
    | nil => simp
    | cons a rest ihr => simp [ihr]; omega
  rw [hmap]; omega
termination_by (k + 1) - F.augment.depth u
decreasing_by exact child_depth_lt F.augment (List.mem_of_mem_filter hc)

/-- Prefix a leading `1` bit to encode a bit string of arbitrary length as a `Nat`. -/
def bitsToNat : List Bool → ℕ
  | [] => 1
  | b :: rest => 2 * bitsToNat rest + if b then 1 else 0

theorem bitsToNat_pos (bs : List Bool) : 1 ≤ bitsToNat bs := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b rest ih => dsimp only [bitsToNat]; split_ifs <;> omega

theorem bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ (bs.length + 1) := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b rest ih =>
    simp only [bitsToNat, List.length_cons]
    have hpow : 2 ^ (rest.length + 1 + 1) = 2 * 2 ^ (rest.length + 1) := by rw [pow_succ]; ring
    split_ifs <;> omega

/-- Inverse decoding of `bitsToNat`. -/
def natToBits (n : ℕ) : List Bool :=
  if n ≤ 1 then [] else decide (n % 2 = 1) :: natToBits (n / 2)
termination_by n
decreasing_by omega

theorem natToBits_bitsToNat (bs : List Bool) : natToBits (bitsToNat bs) = bs := by
  induction bs with
  | nil => rw [bitsToNat, natToBits]; simp
  | cons b rest ih =>
    have hpos := bitsToNat_pos rest
    dsimp only [bitsToNat]
    set m := bitsToNat rest
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [natToBits]
      have hgt : ¬ (2 * m ≤ 1) := by omega
      simp only [hgt, ↓reduceIte]
      have hmod : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp [hmod, hdiv, ih]
    · simp only [↓reduceIte]
      rw [natToBits]
      have hgt : ¬ (2 * m + 1 ≤ 1) := by omega
      simp only [hgt, ↓reduceIte]
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [hmod, hdiv, ih]

/-- Simulate the DFS enter/leave bit string to compute, for every preorder index
`i`, the list of preorder indices of its ancestors ordered by relative depth `0, 1, ...`. -/
def parseShapeAux : List Bool → List ℕ → ℕ → List (List ℕ) → List ℕ × ℕ × List (List ℕ)
  | [], stk, nextPre, acc => (stk, nextPre, acc)
  | true :: rest, stk, nextPre, acc =>
      let stk' := nextPre :: stk
      parseShapeAux rest stk' (nextPre + 1) (acc ++ [stk'.reverse])
  | false :: rest, stk, nextPre, acc =>
      parseShapeAux rest stk.tail nextPre acc

theorem parseShapeAux_append (bs₁ bs₂ : List Bool) (stk : List ℕ) (c : ℕ) (acc : List (List ℕ)) :
    parseShapeAux (bs₁ ++ bs₂) stk c acc =
      let res := parseShapeAux bs₁ stk c acc
      parseShapeAux bs₂ res.1 res.2.1 res.2.2 := by
  induction bs₁ generalizing stk c acc with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> exact ih _ _ _

/-- Correctness of `parseShapeAux` on `unmarkedShapeBits F B u`: restores the
stack, advances `nextPre` by `|unmarkedPreorder u|`, and appends for each vertex
`v` in `unmarkedPreorder u` the exact list of ancestor preorder indices. -/
private theorem parseShapeAux_unmarked {k : ℕ} (F : RootedForest k) (B : ℕ)
    (u : Fin (k + 1)) :
    ∀ (stk : List ℕ) (c : ℕ) (acc : List (List ℕ)),
      let res := parseShapeAux (unmarkedShapeBits F B u) stk c acc
      let nodes := unmarkedPreorder F B u
      res.1 = stk ∧
      res.2.1 = c + nodes.length ∧
      ∃ (newEntries : List (List ℕ)) (_ : res.2.2 = acc ++ newEntries) (hlen : newEntries.length = nodes.length),
        ∀ (idx : ℕ) (hidx : idx < nodes.length),
          let v := nodes[idx]'hidx
          let row := newEntries[idx]'(hlen.symm ▸ hidx)
          F.augment.IsAncestor u v ∧
          ∃ (hrow : row.length = stk.length + (F.augment.depth v - F.augment.depth u) + 1),
            (∀ j (hj : j < stk.length),
              row[j]'(by omega) = stk.reverse[j]'(by simpa using hj)) ∧
            (∀ d (hd : d ≤ F.augment.depth v - F.augment.depth u),
              ∃ (ancIdx : ℕ) (hanc : ancIdx < nodes.length),
                row[stk.length + d]'(by omega) = c + ancIdx ∧
                nodes[ancIdx]'hanc = F.augment.ancestorAt v (F.augment.depth u + d)) := by
  intro stk c acc
  have hgen_nodes : ∀ (nodes : List (Fin (k + 1))),
      nodes = u :: (unmarkedChildren F B u).flatMap (unmarkedPreorder F B) →
      let res := parseShapeAux (unmarkedShapeBits F B u) stk c acc
      res.1 = stk ∧
      res.2.1 = c + nodes.length ∧
      ∃ (newEntries : List (List ℕ)) (_ : res.2.2 = acc ++ newEntries) (hlen : newEntries.length = nodes.length),
        ∀ (idx : ℕ) (hidx : idx < nodes.length),
          let v := nodes[idx]'hidx
          let row := newEntries[idx]'(hlen.symm ▸ hidx)
          F.augment.IsAncestor u v ∧
          ∃ (hrow : row.length = stk.length + (F.augment.depth v - F.augment.depth u) + 1),
            (∀ j (hj : j < stk.length),
              row[j]'(by omega) = stk.reverse[j]'(by simpa using hj)) ∧
            (∀ d (hd : d ≤ F.augment.depth v - F.augment.depth u),
              ∃ (ancIdx : ℕ) (hanc : ancIdx < nodes.length),
                row[stk.length + d]'(by omega) = c + ancIdx ∧
                nodes[ancIdx]'hanc = F.augment.ancestorAt v (F.augment.depth u + d)) := by
    intro nodes hnodes_eq
    subst hnodes_eq
    rw [unmarkedShapeBits_eq]
    have hbits : (true :: (unmarkedChildren F B u).flatMap (unmarkedShapeBits F B) ++ [false]) =
        [true] ++ ((unmarkedChildren F B u).flatMap (unmarkedShapeBits F B)) ++ [false] := by simp
    dsimp only
    rw [hbits, parseShapeAux_append, parseShapeAux_append]
    dsimp only [parseShapeAux]
    set stk' := c :: stk
    set acc1 := acc ++ [stk'.reverse]
    have hchildren : ∀ (cs : List (Fin (k + 1))),
        (∀ ch ∈ cs, ch ∈ unmarkedChildren F B u) →
        ∀ (c0 : ℕ) (acc0 : List (List ℕ)),
          let resC := parseShapeAux (cs.flatMap (unmarkedShapeBits F B)) stk' c0 acc0
          let nodesC := cs.flatMap (unmarkedPreorder F B)
          resC.1 = stk' ∧
          resC.2.1 = c0 + nodesC.length ∧
          ∃ (newC : List (List ℕ)) (_ : resC.2.2 = acc0 ++ newC) (hlenC : newC.length = nodesC.length),
            ∀ (idx : ℕ) (hidx : idx < nodesC.length),
              let v := nodesC[idx]'hidx
              let row := newC[idx]'(hlenC.symm ▸ hidx)
              F.augment.IsAncestor u v ∧
              F.augment.depth u < F.augment.depth v ∧
              ∃ (hrow : row.length = stk'.length + (F.augment.depth v - F.augment.depth u)),
                (∀ j (hj : j < stk'.length),
                  row[j]'(by omega) = stk'.reverse[j]'(by simpa using hj)) ∧
                (∀ d (hd1 : 1 ≤ d) (hd2 : d ≤ F.augment.depth v - F.augment.depth u),
                  ∃ (ancIdx : ℕ) (hanc : ancIdx < nodesC.length),
                    row[stk.length + d]'(by simp [stk'] at hrow; omega) = c0 + ancIdx ∧
                    nodesC[ancIdx]'hanc = F.augment.ancestorAt v (F.augment.depth u + d)) := by
      intro cs
      induction cs with
      | nil =>
        intro _ c0 acc0
        refine ⟨rfl, by simp [parseShapeAux], [], by simp [parseShapeAux], rfl, fun idx hidx => by simp at hidx⟩
      | cons ch rest ih =>
        intro hcs c0 acc0
        have hch_mem : ch ∈ unmarkedChildren F B u := hcs ch (List.mem_cons_self ..)
        have hch_par : F.augment.parent ch = some u := (mem_unmarkedChildren_iff F B u ch).mp hch_mem |>.1
        have hch_dep : F.augment.depth ch = F.augment.depth u + 1 := F.augment.depth_parent ch u hch_par
        dsimp only
        simp only [List.flatMap_cons, parseShapeAux_append]
        have h1 := parseShapeAux_unmarked F B ch stk' c0 acc0
        dsimp only at h1
        obtain ⟨h1_stk, h1_c, new1, h1_acc, h1_len, h1_spec⟩ := h1
        simp only [h1_stk, h1_c, h1_acc]
        have h2 := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) (c0 + (unmarkedPreorder F B ch).length) (acc0 ++ new1)
        dsimp only at h2
        obtain ⟨h2_stk, h2_c, new2, h2_acc, h2_len, h2_spec⟩ := h2
        have hlen12 : (new1 ++ new2).length = (unmarkedPreorder F B ch ++ rest.flatMap (unmarkedPreorder F B)).length := by
          simp [h1_len, h2_len]
        refine ⟨h2_stk, by simp only [List.length_append]; omega, new1 ++ new2,
          by rw [h2_acc, List.append_assoc], hlen12, ?_⟩
        intro idx hidx
        simp only [List.length_append] at hidx
        by_cases hlt : idx < (unmarkedPreorder F B ch).length
        · have hveq : (unmarkedPreorder F B ch ++ rest.flatMap (unmarkedPreorder F B))[idx]'(by simp only [List.length_append]; omega) =
              (unmarkedPreorder F B ch)[idx]'hlt := List.getElem_append_left hlt
          have hneweq : (new1 ++ new2)[idx]'(hlen12.symm ▸ by simp only [List.length_append]; omega) =
              new1[idx]'(h1_len.symm ▸ hlt) := List.getElem_append_left (by omega)
          obtain ⟨hanc_ch, hlen1, hstk1, hanc1⟩ := h1_spec idx hlt
          simp only [hveq, hneweq]
          have hanc_u : F.augment.IsAncestor u ((unmarkedPreorder F B ch)[idx]'hlt) :=
            F.augment.isAncestor_trans (F.augment.isAncestor_parent hch_par) hanc_ch
          have hdep_gt : F.augment.depth u < F.augment.depth ((unmarkedPreorder F B ch)[idx]'hlt) := by
            have := hanc_ch.1; omega
          refine ⟨hanc_u, hdep_gt, by omega, hstk1, ?_⟩
          intro d hd1 hd2
          obtain ⟨ancIdx, hanc_lt, hval, heq⟩ := hanc1 (d - 1) (by omega)
          have hidx_eq : stk'.length + (d - 1) = stk.length + d := by simp [stk']; omega
          have hdep_eq : F.augment.depth ch + (d - 1) = F.augment.depth u + d := by omega
          refine ⟨ancIdx, by simp only [List.length_append]; omega, ?_, ?_⟩
          · simpa [hidx_eq] using hval
          · rw [List.getElem_append_left hanc_lt, heq, hdep_eq]
        · have hge : (unmarkedPreorder F B ch).length ≤ idx := by omega
          have hidx2 : idx - (unmarkedPreorder F B ch).length < (rest.flatMap (unmarkedPreorder F B)).length := by omega
          have hveq : (unmarkedPreorder F B ch ++ rest.flatMap (unmarkedPreorder F B))[idx]'(by simp only [List.length_append]; omega) =
              (rest.flatMap (unmarkedPreorder F B))[idx - (unmarkedPreorder F B ch).length]'hidx2 :=
            List.getElem_append_right hge
          have hneweq : (new1 ++ new2)[idx]'(hlen12.symm ▸ by simp only [List.length_append]; omega) =
              new2[idx - (unmarkedPreorder F B ch).length]'(h2_len.symm ▸ hidx2) := by
            have h := @List.getElem_append_right _ new1 new2 idx (by simp only [List.length_append, h1_len, h2_len]; omega) (by omega)
            simpa [h1_len] using h
          obtain ⟨hanc_u, hdep_gt, hlen2, hstk2, hanc2⟩ := h2_spec (idx - (unmarkedPreorder F B ch).length) hidx2
          simp only [hveq, hneweq]
          refine ⟨hanc_u, hdep_gt, hlen2, hstk2, ?_⟩
          intro d hd1 hd2
          obtain ⟨ancIdx, hanc_lt, hval, heq⟩ := hanc2 d hd1 hd2
          refine ⟨(unmarkedPreorder F B ch).length + ancIdx, by simp only [List.length_append]; omega, ?_, ?_⟩
          · rw [hval]; omega
          · rw [List.getElem_append_right (by omega)]
            simpa using heq
    have hc := hchildren (unmarkedChildren F B u) (fun _ hx => hx) (c + 1) acc1
    dsimp only at hc
    obtain ⟨hc_stk, hc_c, newC, hc_acc, hc_len, hc_spec⟩ := hc
    simp only [hc_stk, hc_c, hc_acc, parseShapeAux]
    refine ⟨rfl, by simp; omega, stk'.reverse :: newC,
      by simp [acc1, List.append_assoc], by simp [hc_len], ?_⟩
    intro idx hidx
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero]
      refine ⟨F.augment.isAncestor_refl u, by simp [stk'], ?_, ?_⟩
      · intro j hj
        simp only [stk', List.reverse_cons]
        rw [List.getElem_append_left (by simpa using hj)]
      · intro d hd
        have hd0 : d = 0 := by omega
        subst hd0
        refine ⟨0, by simp, ?_, ?_⟩
        · simp only [stk', List.reverse_cons, add_zero]
          rw [List.getElem_append_right (by simp)]
          simp
        · simp [F.augment.ancestorAt_depth]
    | succ idx' =>
      have hidx' : idx' < ((unmarkedChildren F B u).flatMap (unmarkedPreorder F B)).length :=
        Nat.lt_of_succ_lt_succ (by simpa only [List.length_cons] using hidx)
      obtain ⟨hanc_u, hdep_gt, hlenC, hstkC, hancC⟩ := hc_spec idx' hidx'
      simp only [List.getElem_cons_succ]
      refine ⟨hanc_u, by simp [stk'] at hlenC ⊢; omega, ?_, ?_⟩
      · intro j hj
        have hj' : j < stk'.length := by simp [stk']; omega
        rw [hstkC j hj']
        simp only [stk', List.reverse_cons]
        rw [List.getElem_append_left (by simpa using hj)]
      · intro d hd
        by_cases hd0 : d = 0
        · subst hd0
          refine ⟨0, by simp, ?_, ?_⟩
          · have hj' : stk.length < stk'.length := by simp [stk']
            simp only [add_zero]
            rw [hstkC stk.length hj']
            simp only [stk', List.reverse_cons]
            rw [List.getElem_append_right (by simp)]
            simp
          · simp only [add_zero, List.getElem_cons_zero]
            exact hanc_u.2.symm
        · obtain ⟨ancIdx, hanc_lt, hval, heq⟩ := hancC d (by omega) hd
          refine ⟨ancIdx + 1, by simp only [List.length_cons]; omega, ?_, ?_⟩
          · rw [hval]; omega
          · simpa using heq
  exact hgen_nodes (unmarkedPreorder F B u) (unmarkedPreorder_eq F B u)
termination_by (k + 1) - F.augment.depth u
decreasing_by exact child_depth_lt F.augment (List.mem_of_mem_filter hch_mem)

/-- Look up `(code, localIdx, relDepth)` in the shape table decoded from `code`. -/
def shapeTableLookup (B : ℕ) (hB : 0 < B) (code : Fin (2 ^ (2 * B))) (idx relD : Fin B) : Fin B :=
  let entries := (parseShapeAux (natToBits code.val) [] 0 []).2.2
  if h1 : idx.val < entries.length then
    let row := entries[idx.val]
    if h2 : relD.val < row.length then
      let v := row[relD.val]
      if hv : v < B then ⟨v, hv⟩ else ⟨0, hB⟩
    else ⟨0, hB⟩
  else ⟨0, hB⟩

/-! ### Height, Heavy Child, Long-Path Decomposition, and Extended Ladders -/

/-- Height of vertex `v` in `T`, measured in edges (`0` for leaves). -/
def treeHeight {n : ℕ} (T : RootedForest n) (v : Fin n) : ℕ :=
  ((children T v).attach.map (fun x => treeHeight T x.1 + 1)).foldr max 0
termination_by n - T.depth v
decreasing_by exact child_depth_lt T x.2

private theorem foldr_max_zero_ge {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hr
    · exact le_max_left _ _
    · exact le_trans (ih hr) (le_max_right _ _)

private theorem foldr_max_zero_mem {l : List ℕ} (hne : l ≠ []) :
    l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      have hih := ih (by simp)
      change max a ((b :: rest').foldr max 0) ∈ a :: b :: rest'
      by_cases h : a ≤ (b :: rest').foldr max 0
      · rw [max_eq_right h]; exact List.mem_cons_of_mem _ hih
      · rw [max_eq_left (le_of_not_ge h)]; exact List.mem_cons_self ..

theorem treeHeight_eq {n : ℕ} (T : RootedForest n) (v : Fin n) :
    treeHeight T v = ((children T v).map (fun c => treeHeight T c + 1)).foldr max 0 := by
  rw [treeHeight]
  exact congrArg (List.foldr max 0) (map_attach_eq (children T v) (fun c => treeHeight T c + 1))

theorem treeHeight_child_lt {n : ℕ} (T : RootedForest n) {v c : Fin n}
    (hp : T.parent c = some v) : treeHeight T c + 1 ≤ treeHeight T v := by
  rw [treeHeight_eq T v]
  apply foldr_max_zero_ge
  exact List.mem_map.mpr ⟨c, (mem_children_iff T v c).mpr hp, rfl⟩

theorem depth_sub_le_treeHeight {n : ℕ} (T : RootedForest n) {v x : Fin n}
    (h : T.IsAncestor v x) : T.depth x - T.depth v ≤ treeHeight T v := by
  by_cases hxv : x = v
  · subst hxv; simp
  · have hlt : T.depth v < T.depth x := by
      rcases lt_or_eq_of_le h.1 with h' | h'
      · exact h'
      · exfalso; apply hxv; have := h.2; rw [h', T.ancestorAt_depth] at this; exact this
    let c := T.ancestorAt x (T.depth v + 1)
    have hc_anc : T.IsAncestor c x := T.isAncestor_ancestorAt (by omega)
    have hcd : T.depth c = T.depth v + 1 := T.depth_ancestorAt (by omega)
    have hpc : T.parent c = some v := by
      cases hpc' : T.parent c with
      | none => have := T.depth_root c hpc'; omega
      | some p =>
        have hpd := T.depth_parent c p hpc'
        have hp_anc := T.isAncestor_trans (T.isAncestor_parent hpc') hc_anc
        have hpeq := T.isAncestor_of_eq_depth hp_anc h (by omega)
        rw [hpeq]
    have ih := depth_sub_le_treeHeight T hc_anc
    have hstep := treeHeight_child_lt T hpc
    omega
termination_by n - T.depth v
decreasing_by
  have h1 := T.depth_lt c
  have h2 := T.depth_ancestorAt (v := x) (d := T.depth v + 1) (by omega)
  omega

/-- A maximum-height child of `v` (if `v` is not a leaf). -/
def heavyChild {n : ℕ} (T : RootedForest n) (v : Fin n) : Option (Fin n) :=
  (children T v).find? (fun c => decide (treeHeight T c + 1 = treeHeight T v))

theorem heavyChild_spec {n : ℕ} (T : RootedForest n) (v : Fin n) :
    (heavyChild T v = none ∧ treeHeight T v = 0) ∨
    (∃ c, heavyChild T v = some c ∧ T.parent c = some v ∧ treeHeight T c + 1 = treeHeight T v) := by
  unfold heavyChild
  cases hfind : (children T v).find? (fun c => decide (treeHeight T c + 1 = treeHeight T v)) with
  | none =>
    left; refine ⟨rfl, ?_⟩
    by_cases hcs : children T v = []
    · rw [treeHeight_eq, hcs]; rfl
    · exfalso
      have hne : ((children T v).map (fun c => treeHeight T c + 1)) ≠ [] := by simp [hcs]
      have hmem := foldr_max_zero_mem hne
      rw [← treeHeight_eq] at hmem
      obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
      have := List.find?_eq_none.mp hfind c hc
      simp [hce] at this
  | some c =>
    right
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    exact ⟨c, rfl, (mem_children_iff T v c).mp hmem, of_decide_eq_true hpred⟩

/-- Whether `v` is the top of a heavy (maximum-height) path. -/
def isPathTop {n : ℕ} (T : RootedForest n) (v : Fin n) : Bool :=
  match T.parent v with
  | none => true
  | some p => decide (heavyChild T p ≠ some v)

/-- Walk up heavy edges to find the top of `v`'s heavy path. -/
def pathTopOf {n : ℕ} (T : RootedForest n) (v : Fin n) : Fin n :=
  match hp : T.parent v with
  | none => v
  | some p => if heavyChild T p = some v then pathTopOf T p else v
termination_by T.depth v
decreasing_by
  have := T.depth_parent v p hp; omega

/-- Follow `heavyChild` downward `t` steps from `v`. -/
def heavyDown {n : ℕ} (T : RootedForest n) (v : Fin n) : ℕ → Fin n
  | 0 => v
  | t + 1 =>
    match heavyChild T v with
    | none => v
    | some c => heavyDown T c t

private theorem heavyDown_none {n : ℕ} (T : RootedForest n) {v : Fin n}
    (h : heavyChild T v = none) : ∀ t, heavyDown T v t = v
  | 0 => rfl
  | t + 1 => by simp [heavyDown, h]

private theorem heavyDown_add {n : ℕ} (T : RootedForest n) (v : Fin n) (a b : ℕ) :
    heavyDown T (heavyDown T v a) b = heavyDown T v (a + b) := by
  induction a generalizing v with
  | zero => simp [heavyDown]
  | succ a iha =>
    cases hcv : heavyChild T v with
    | none =>
      rw [heavyDown_none T hcv (a + 1), heavyDown_none T hcv b, heavyDown_none T hcv]
    | some c =>
      have h1 : heavyDown T v (a + 1) = heavyDown T c a := by simp [heavyDown, hcv]
      have h2 : heavyDown T v (a + 1 + b) = heavyDown T c (a + b) := by
        rw [Nat.succ_add]; simp [heavyDown, hcv]
      rw [h1, h2, iha c]

private theorem heavyDown_succ_right {n : ℕ} (T : RootedForest n) (v : Fin n) (t : ℕ) :
    heavyDown T v (t + 1) = match heavyChild T (heavyDown T v t) with
      | none => heavyDown T v t
      | some c => c := by
  rw [← heavyDown_add T v t 1]
  cases h : heavyChild T (heavyDown T v t) <;> simp [heavyDown, h]

private theorem treeHeight_heavyDown {n : ℕ} (T : RootedForest n) (v : Fin n) :
    ∀ m ≤ treeHeight T v, treeHeight T (heavyDown T v m) + m = treeHeight T v
  | 0, _ => by simp [heavyDown]
  | m + 1, hm => by
    rcases heavyChild_spec T v with ⟨_, h0⟩ | ⟨c, hhc, _, hch⟩
    · omega
    · have h1 : heavyDown T v (m + 1) = heavyDown T c m := by simp [heavyDown, hhc]
      rw [h1]
      have := treeHeight_heavyDown T c m (by omega)
      omega

theorem heavyDown_depth_and_anc {n : ℕ} (T : RootedForest n) (v : Fin n) :
    ∀ t ≤ treeHeight T v,
      T.depth (heavyDown T v t) = T.depth v + t ∧
      T.ancestorUp (heavyDown T v t) t = v := by
  intro t
  induction t generalizing v with
  | zero => intro _; simp [heavyDown]
  | succ t ih =>
    intro ht
    rcases heavyChild_spec T v with ⟨_, h0⟩ | ⟨c, hhc, hpc, hch⟩
    · omega
    · have hstep : heavyDown T v (t + 1) = heavyDown T c t := by simp [heavyDown, hhc]
      rw [hstep]
      have ⟨hd, ha⟩ := ih c (by omega)
      have hdc := T.depth_parent c v hpc
      refine ⟨by omega, ?_⟩
      rw [← T.ancestorUp_add _ t 1, ha]
      simp [RootedForest.ancestorUp, hpc]

theorem pathTopOf_spec {n : ℕ} (T : RootedForest n) (v : Fin n) :
    isPathTop T (pathTopOf T v) = true ∧
    T.IsAncestor (pathTopOf T v) v ∧
    treeHeight T (pathTopOf T v) = treeHeight T v + (T.depth v - T.depth (pathTopOf T v)) ∧
    heavyDown T (pathTopOf T v) (T.depth v - T.depth (pathTopOf T v)) = v := by
  rw [pathTopOf]
  cases hp : T.parent v with
  | none =>
    refine ⟨by simp [isPathTop, hp], T.isAncestor_refl v, by simp, by simp [heavyDown]⟩
  | some p =>
    dsimp only
    split_ifs with hhc
    · have hdp := T.depth_parent v p hp
      have hph : treeHeight T v + 1 = treeHeight T p := by
        rcases heavyChild_spec T p with ⟨hnone, _⟩ | ⟨c, hc, _, hch⟩
        · rw [hnone] at hhc; cases hhc
        · rw [hc] at hhc; injection hhc with hcv; subst hcv; exact hch
      have ⟨htop, hanc, hht, hdown⟩ := pathTopOf_spec T p
      refine ⟨htop, T.isAncestor_trans hanc (T.isAncestor_parent hp), by have := hanc.1; omega, ?_⟩
      have hsub : T.depth v - T.depth (pathTopOf T p) = (T.depth p - T.depth (pathTopOf T p)) + 1 := by
        have := hanc.1; omega
      rw [hsub, heavyDown_succ_right, hdown, hhc]
    · refine ⟨by simp [isPathTop, hp, hhc], T.isAncestor_refl v, by simp, by simp [heavyDown]⟩
termination_by T.depth v
decreasing_by
  have := T.depth_parent v p hp; omega

/-- Sum of lengths `treeHeight T t + 1` of all heavy paths is at most `n`,
because the unextended heavy paths partition the vertices. -/
theorem sum_heavyPath_lengths_le {n : ℕ} (T : RootedForest n) :
    (∑ t ∈ Finset.univ.filter (fun v => isPathTop T v = true), (treeHeight T t + 1)) ≤ n := by
  let S : Finset (Σ _ : Fin n, ℕ) :=
    (Finset.univ.filter (fun v => isPathTop T v = true)).sigma (fun t => Finset.range (treeHeight T t + 1))
  have hcardS : S.card = ∑ t ∈ Finset.univ.filter (fun v => isPathTop T v = true), (treeHeight T t + 1) := by
    simp [S, Finset.card_sigma]
  rw [← hcardS]
  let f : (Σ _ : Fin n, ℕ) → Fin n := fun p => heavyDown T p.1 p.2
  have hinj : Set.InjOn f S := by
    intro a ha b hb hfab
    simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at ha hb
    have hpt : ∀ (t : Fin n) (htop : isPathTop T t = true) (d : ℕ) (hd : d ≤ treeHeight T t),
        pathTopOf T (heavyDown T t d) = t := by
      intro t htop d
      induction d with
      | zero =>
        intro _
        simp only [heavyDown]
        rw [pathTopOf]
        cases hp : T.parent t with
        | none => rfl
        | some p =>
          simp only [isPathTop, hp, decide_eq_true_eq] at htop
          simp [htop]
      | succ d ihd =>
        intro hd
        have hd_ht := treeHeight_heavyDown T t d (by omega)
        rcases heavyChild_spec T (heavyDown T t d) with ⟨_, h0⟩ | ⟨c, hhc, hpc, _⟩
        · omega
        · rw [heavyDown_succ_right T t d, hhc]
          rw [pathTopOf]
          dsimp only
          rw [hpc]
          simp only [hhc, ↓reduceIte]
          exact ihd (by omega)
    have h1 := hpt a.1 ha.1 a.2 (by omega)
    have h2 := hpt b.1 hb.1 b.2 (by omega)
    have heq1 : a.1 = b.1 := by rw [← h1, ← h2]; exact congrArg (pathTopOf T) hfab
    have hd1 := (heavyDown_depth_and_anc T a.1 a.2 (by omega)).1
    have hd2 := (heavyDown_depth_and_anc T b.1 b.2 (by omega)).1
    have hdeq : T.depth (f a) = T.depth (f b) := congrArg T.depth hfab
    dsimp only [f] at hdeq
    have heq2 : a.2 = b.2 := by rw [hd1, hd2, heq1] at hdeq; omega
    cases a; cases b; simp_all
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

/-- Extended ladder array for a heavy path rooted at `t`: extends upward from `t`
by `min (treeHeight T t + 1) (T.depth t)` edges and downward along `heavyChild`
to a leaf. -/
def extendedLadder {n : ℕ} (T : RootedForest n) (t : Fin n) : Array (Fin n) :=
  let pathLen := treeHeight T t + 1
  let upExt := min pathLen (T.depth t)
  Array.ofFn (fun i : Fin (upExt + pathLen) =>
    if i.val < upExt then T.ancestorUp t (upExt - i.val)
    else heavyDown T t (i.val - upExt))

theorem extendedLadder_size {n : ℕ} (T : RootedForest n) (t : Fin n) :
    (extendedLadder T t).size = min (treeHeight T t + 1) (T.depth t) + (treeHeight T t + 1) := by
  simp [extendedLadder]

theorem extendedLadder_size_le_double {n : ℕ} (T : RootedForest n) (t : Fin n) :
    (extendedLadder T t).size ≤ 2 * (treeHeight T t + 1) := by
  rw [extendedLadder_size]
  omega

/-- Key ladder lookup theorem (Lemma 3.8): for any `x` and `δ ≤ min (treeHeight T x) (T.depth x)`,
indexing `δ` positions above `x` in `x`'s extended ladder returns `T.ancestorUp x δ`. -/
theorem extendedLadder_lookup {n : ℕ} (T : RootedForest n) (x : Fin n) (δ : ℕ)
    (hδ_ht : δ ≤ treeHeight T x) (hδ_dep : δ ≤ T.depth x) :
    let t := pathTopOf T x
    let upExt := min (treeHeight T t + 1) (T.depth t)
    let pos := upExt + (T.depth x - T.depth t)
    δ ≤ pos ∧
    ∃ (hlt : pos - δ < (extendedLadder T t).size),
      (extendedLadder T t)[pos - δ]'hlt = T.ancestorUp x δ := by
  set t := pathTopOf T x
  set pathLen := treeHeight T t + 1
  set upExt := min pathLen (T.depth t)
  set pos := upExt + (T.depth x - T.depth t)
  have hspec : isPathTop T t = true ∧ T.IsAncestor t x ∧
      treeHeight T t = treeHeight T x + (T.depth x - T.depth t) ∧
      heavyDown T t (T.depth x - T.depth t) = x := pathTopOf_spec T x
  obtain ⟨_, hanc, hht, hdown⟩ := hspec
  have hpos_ge : δ ≤ pos := by
    have hplen : pathLen = treeHeight T x + (T.depth x - T.depth t) + 1 := by omega
    by_cases hmin : pathLen ≤ T.depth t
    · have hup_eq : upExt = pathLen := min_eq_left hmin
      omega
    · have hup_eq : upExt = T.depth t := min_eq_right (le_of_not_ge hmin)
      have := hanc.1
      omega
  have hlt_size : pos - δ < (extendedLadder T t).size := by
    rw [extendedLadder_size]
    have hup_eq : min (treeHeight T t + 1) (T.depth t) = upExt := rfl
    have hplen : treeHeight T t + 1 = pathLen := rfl
    omega
  refine ⟨hpos_ge, hlt_size, ?_⟩
  change (Array.ofFn (fun i : Fin (upExt + pathLen) =>
    if i.val < upExt then T.ancestorUp t (upExt - i.val)
    else heavyDown T t (i.val - upExt)))[pos - δ]'(by rw [Array.size_ofFn]; omega) = T.ancestorUp x δ
  rw [Array.getElem_ofFn]
  dsimp only
  split_ifs with hup
  · have hdiff : δ = (T.depth x - T.depth t) + (upExt - (pos - δ)) := by omega
    conv_rhs => rw [hdiff, ← T.ancestorUp_add]
    have hxt : T.ancestorUp x (T.depth x - T.depth t) = t := hanc.2
    rw [hxt]
  · set d := (pos - δ) - upExt
    have hd_le : d ≤ T.depth x - T.depth t := by omega
    have hhd_d := heavyDown_depth_and_anc T t d (by omega)
    have hanc_x : T.IsAncestor (heavyDown T t d) x := by
      have hrem : T.depth x - T.depth t = d + δ := by omega
      have hht_d := treeHeight_heavyDown T t d (by omega)
      have hstep := heavyDown_depth_and_anc T (heavyDown T t d) δ (by omega)
      rw [heavyDown_add, ← hrem, hdown] at hstep
      rw [← hstep.2]
      exact T.isAncestor_ancestorUp x δ
    have hanc_up : T.IsAncestor (T.ancestorUp x δ) x := T.isAncestor_ancestorUp x δ
    have hdep_eq : T.depth (heavyDown T t d) = T.depth (T.ancestorUp x δ) := by
      rw [hhd_d.1, T.depth_ancestorUp]; have := hanc.1; omega
    exact T.isAncestor_of_eq_depth hanc_x hanc_up hdep_eq

/-! ### Level Ancestor Index Structure, Preprocessing, and Query (Lemma 3.8) -/

/-- Level ancestor index for a rooted forest `F : RootedForest k` (Lemma 3.8). -/
structure LAIndex {k : ℕ} (F : RootedForest k) where
  B : ℕ
  hB : B = blockParam (k + 1)
  marked : Fin (k + 1) → Bool
  hmarked : ∀ v, marked v = isMarked F B v
  compTopArr : Fin (k + 1) → Fin (k + 1)
  hcompTop : ∀ v, compTopArr v = compTop F B v
  compMarkedPar : Fin (k + 1) → Fin (k + 1)
  hcompMarkedPar : ∀ v, marked v = false →
    F.augment.parent (compTopArr v) = some (compMarkedPar v) ∧ marked (compMarkedPar v) = true
  shapeCode : Fin (k + 1) → Fin (2 ^ (2 * B))
  hshapeCode : ∀ u, marked u = false → (shapeCode u).val = bitsToNat (unmarkedShapeBits F B u)
  localIdx : Fin (k + 1) → Fin B
  hlocalIdx : ∀ v, marked v = false →
    ∃ hlt : (localIdx v).val < (unmarkedPreorder F B (compTopArr v)).length,
      (unmarkedPreorder F B (compTopArr v))[(localIdx v).val]'hlt = v
  localToGlobal : Fin (k + 1) → Fin B → Fin (k + 1)
  hlocalToGlobal : ∀ u (i : Fin B) (hi : i.val < (unmarkedPreorder F B u).length),
    localToGlobal u i = (unmarkedPreorder F B u)[i.val]'hi
  shapeTable : Fin (2 ^ (2 * B)) → Fin B → Fin B → Fin B
  hshapeTable : ∀ code idx relD,
    shapeTable code idx relD = shapeTableLookup B (by rw [hB]; exact blockParam_pos (k + 1)) code idx relD
  floorLog : Fin (k + 2) → ℕ
  hfloorLog : ∀ i, floorLog i = Nat.log 2 i.val
  jumpLevels : ℕ
  hjumpLevels : jumpLevels = Nat.log 2 (k + 2) + 1
  jumpTable : Fin (k + 1) → Fin jumpLevels → Fin (k + 1)
  hjumpTable : ∀ p i, jumpTable p i = F.augment.ancestorUp p (2 ^ i.val)
  pathTopArr : Fin (k + 1) → Fin (k + 1)
  hpathTop : ∀ v, pathTopArr v = pathTopOf F.augment v
  ladder : Fin (k + 1) → Array (Fin (k + 1))
  hladder : ∀ t, ladder t = extendedLadder F.augment t
  ladderPos : Fin (k + 1) → ℕ
  hladderPos : ∀ v, ladderPos v =
    min (treeHeight F.augment (pathTopArr v) + 1) (F.augment.depth (pathTopArr v)) +
      (F.augment.depth v - F.augment.depth (pathTopArr v))

/-- Build the Level Ancestor index for `F : RootedForest k` in `O(k)` operations (Lemma 3.8).
Accounts explicitly for:
- postorder residual marking, unmarked component roots, shape codes, and local maps (`10 * (k + 1)` ops),
- micro-tree shape tables (`2^(2B) * B^3` ops),
- floor-log table (`k + 2` ops),
- power-of-two jump tables at marked vertices (`2 * markCount * jumpLevels` ops),
- height computation, heavy paths, and extended ladders (`4 * (k + 1) + ∑_{pathTop} |ladder|` ops). -/
noncomputable def buildLA {k : ℕ} (F : RootedForest k) : Comp (LAIndex F) :=
  let n := k + 1
  let B := blockParam n
  have hBpos : 0 < B := blockParam_pos n
  let marked := isMarked F B
  let compTopArr := compTop F B
  let compMarkedPar : Fin n → Fin n := fun v =>
    if hv : marked v = false then
      Classical.choose (compTop_spec F B v hv).2.2.1
    else Fin.last k
  let shapeCode : Fin n → Fin (2 ^ (2 * B)) := fun u =>
    if hu : marked u = false then
      ⟨bitsToNat (unmarkedShapeBits F B u), by
        have hlen := unmarkedShapeBits_length F B u
        have hlt := unmarkedPreorder_length_lt F B u hu
        have hbt := bitsToNat_lt (unmarkedShapeBits F B u)
        have hle : (unmarkedShapeBits F B u).length + 1 ≤ 2 * B := by omega
        exact lt_of_lt_of_le hbt (Nat.pow_le_pow_right (by norm_num) hle)⟩
    else ⟨0, by positivity⟩
  let localIdx : Fin n → Fin B := fun v =>
    if hv : marked v = false then
      let hspec := compTop_spec F B v hv
      have hmem := hspec.2.2.2
      have hex : ∃ i, ∃ (hi : i < (unmarkedPreorder F B (compTop F B v)).length),
          (unmarkedPreorder F B (compTop F B v))[i]'hi = v := by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        exact ⟨i, hi, hget⟩
      ⟨Classical.choose hex, by
        have hi := (Classical.choose_spec hex).1
        have hlt := unmarkedPreorder_length_lt F B (compTop F B v) hspec.1
        omega⟩
    else ⟨0, hBpos⟩
  let localToGlobal : Fin n → Fin B → Fin n := fun u i =>
    if hi : i.val < (unmarkedPreorder F B u).length then
      (unmarkedPreorder F B u)[i.val]'hi
    else Fin.last k
  let shapeTable := shapeTableLookup B hBpos
  let jumpLevels := Nat.log 2 (k + 2) + 1
  let markCount := (Finset.univ.filter (fun v : Fin n => marked v = true)).card
  let totalLadderLen :=
    ∑ t ∈ Finset.univ.filter (fun v : Fin n => isPathTop F.augment v = true),
      (extendedLadder F.augment t).size
  Comp.bind (Comp.emitN .arrayWrite (10 * n) ()) fun _ =>
  Comp.bind (Comp.emitN .wordBit (2 ^ (2 * B) * B ^ 3) ()) fun _ =>
  Comp.bind (buildFloorLogTable (k + 1)) fun floorLog =>
  Comp.bind (Comp.emitN .arrayWrite (2 * markCount * jumpLevels) ()) fun _ =>
  Comp.bind (Comp.emitN .arrayWrite (4 * n + totalLadderLen) ()) fun _ =>
  Comp.pure {
    B := B
    hB := rfl
    marked := marked
    hmarked := fun _ => rfl
    compTopArr := compTopArr
    hcompTop := fun _ => rfl
    compMarkedPar := compMarkedPar
    hcompMarkedPar := fun v hv => by
      dsimp only [compMarkedPar]
      simp only [hv, ↓reduceDIte]
      exact Classical.choose_spec (compTop_spec F B v hv).2.2.1
    shapeCode := shapeCode
    hshapeCode := fun u hu => by
      dsimp only [shapeCode]; simp only [hu, ↓reduceDIte]
    localIdx := localIdx
    hlocalIdx := fun v hv => by
      dsimp only [localIdx, compTopArr]
      simp only [hv, ↓reduceDIte]
      have hmem := (compTop_spec F B v hv).2.2.2
      have hex : ∃ i, ∃ (hi : i < (unmarkedPreorder F B (compTop F B v)).length),
          (unmarkedPreorder F B (compTop F B v))[i]'hi = v := by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        exact ⟨i, hi, hget⟩
      exact Classical.choose_spec hex
    localToGlobal := localToGlobal
    hlocalToGlobal := fun u i hi => by
      dsimp only [localToGlobal]; simp only [hi, ↓reduceDIte]
    shapeTable := shapeTable
    hshapeTable := fun _ _ _ => rfl
    floorLog := floorLog.val
    hfloorLog := floorLog.property
    jumpLevels := jumpLevels
    hjumpLevels := rfl
    jumpTable := fun p i => F.augment.ancestorUp p (2 ^ i.val)
    hjumpTable := fun _ _ => rfl
    pathTopArr := pathTopOf F.augment
    hpathTop := fun _ => rfl
    ladder := extendedLadder F.augment
    hladder := fun _ => rfl
    ladderPos := fun v =>
      min (treeHeight F.augment (pathTopOf F.augment v) + 1) (F.augment.depth (pathTopOf F.augment v)) +
        (F.augment.depth v - F.augment.depth (pathTopOf F.augment v))
    hladderPos := fun _ => rfl
  }

/-- **Lemma 3.8 Preprocessing Cost**: `buildLA` runs in `O(k)` operations. -/
theorem buildLA_cost_le {k : ℕ} (F : RootedForest k) :
    (buildLA F).cost ≤ 500 * (k + 1) := by
  unfold buildLA buildFloorLogTable
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  set B := blockParam (k + 1)
  have hBpos : 0 < B := blockParam_pos (k + 1)
  have hshape : 2 ^ (2 * B) * B ^ 3 ≤ 128 * (k + 1 + 1) := pow_four_mul_cube_le (k + 1)
  have hmarks_cnt : (Finset.univ.filter (fun v : Fin (k + 1) => isMarked F B v = true)).card ≤
      1 + (k + 1) / B := markCount_le F B hBpos
  have hmarks_log : (Finset.univ.filter (fun v : Fin (k + 1) => isMarked F B v = true)).card *
      (Nat.log 2 (k + 1 + 1) + 1) ≤ 36 * (k + 1 + 1) := by
    calc (Finset.univ.filter (fun v : Fin (k + 1) => isMarked F B v = true)).card * (Nat.log 2 (k + 1 + 1) + 1)
        ≤ (1 + (k + 1) / B) * (Nat.log 2 (k + 1 + 1) + 1) := Nat.mul_le_mul_right _ hmarks_cnt
      _ ≤ 36 * (k + 1 + 1) := marks_mul_log_le (k + 1)
  have hladder_sum :
      (∑ t ∈ Finset.univ.filter (fun v : Fin (k + 1) => isPathTop F.augment v = true),
        (extendedLadder F.augment t).size) ≤ 2 * (k + 1) := by
    calc (∑ t ∈ Finset.univ.filter (fun v : Fin (k + 1) => isPathTop F.augment v = true),
            (extendedLadder F.augment t).size)
        ≤ ∑ t ∈ Finset.univ.filter (fun v : Fin (k + 1) => isPathTop F.augment v = true),
            (2 * (treeHeight F.augment t + 1)) := by
          apply Finset.sum_le_sum
          intro t _
          exact extendedLadder_size_le_double F.augment t
      _ = 2 * ∑ t ∈ Finset.univ.filter (fun v : Fin (k + 1) => isPathTop F.augment v = true),
            (treeHeight F.augment t + 1) := by rw [← Finset.mul_sum]
      _ ≤ 2 * (k + 1) := Nat.mul_le_mul_left 2 (sum_heavyPath_lengths_le F.augment)
  have hmul2 : 2 * (Finset.univ.filter (fun v : Fin (k + 1) => isMarked F B v = true)).card *
      (Nat.log 2 (k + 2) + 1) =
      2 * ((Finset.univ.filter (fun v : Fin (k + 1) => isMarked F B v = true)).card *
        (Nat.log 2 (k + 1 + 1) + 1)) := by
    have : k + 2 = k + 1 + 1 := by omega
    rw [this]; ring
  omega

/-- Constant-time level-ancestor query returning the exact ancestor of `v` at
depth `j` (for `j ≤ F.depth v`), following the micro-tree shape table +
mark jump pointer + extended ladder procedure of Lemma 3.8. -/
def queryLA {k : ℕ} {F : RootedForest k} (idx : LAIndex F)
    (v : Fin k) (j : ℕ) (_hj : j ≤ F.depth v) : Comp (Fin k) :=
  let v' : Fin (k + 1) := Fin.castSucc v
  let j' := j + 1
  have hBpos : 0 < idx.B := by rw [idx.hB]; exact blockParam_pos (k + 1)
  Comp.bind (Comp.emit .arrayRead (idx.marked v')) fun mv =>
  Comp.bind (Comp.emit .arrayRead (idx.compTopArr v')) fun u =>
  Comp.bind (Comp.emit .wordCmp (decide (!mv && F.augment.depth u ≤ j'))) fun inComp =>
  if inComp then
    -- Answer directly via the unmarked component's shape table
    Comp.bind (Comp.emit .arrayRead (idx.shapeCode u)) fun code =>
    Comp.bind (Comp.emit .arrayRead (idx.localIdx v')) fun li =>
    Comp.bind (Comp.emit .wordSub (j' - F.augment.depth u)) fun relD =>
    let relDFin : Fin idx.B := if h : relD < idx.B then ⟨relD, h⟩ else ⟨0, hBpos⟩
    Comp.bind (Comp.emit .arrayRead (idx.shapeTable code li relDFin)) fun ancLocal =>
    Comp.bind (Comp.emit .arrayRead (idx.localToGlobal u ancLocal)) fun ans =>
    Comp.pure (if h : ans.val < k then ⟨ans.val, h⟩ else v)
  else
    -- Start from marked vertex `p` (`v'` if marked, else marked parent of `compTop v'`)
    Comp.bind (if mv then Comp.pure v' else Comp.emit .arrayRead (idx.compMarkedPar v')) fun p =>
    Comp.bind (Comp.emit .wordSub (F.augment.depth p - j')) fun d =>
    Comp.bind (Comp.emit .wordCmp (decide (d = 0))) fun isZero =>
    if isZero then
      Comp.pure (if h : p.val < k then ⟨p.val, h⟩ else v)
    else
      let dFin : Fin (k + 2) := if hd : d < k + 2 then ⟨d, hd⟩ else ⟨0, by omega⟩
      Comp.bind (Comp.emit .arrayRead (idx.floorLog dFin)) fun i =>
      let iFin : Fin idx.jumpLevels :=
        if hi : i < idx.jumpLevels then ⟨i, hi⟩ else ⟨0, by rw [idx.hjumpLevels]; omega⟩
      Comp.bind (Comp.emit .wordShift (2 ^ iFin.val)) fun h =>
      Comp.bind (Comp.emit .arrayRead (idx.jumpTable p iFin)) fun x =>
      Comp.bind (Comp.emit .wordSub (d - h)) fun rem =>
      Comp.bind (Comp.emit .arrayRead (idx.pathTopArr x)) fun t =>
      Comp.bind (Comp.emit .arrayRead (idx.ladderPos x)) fun pos =>
      let lad := idx.ladder t
      Comp.bind (Comp.emit .arrayRead (if hidx : pos - rem < lad.size then lad[pos - rem] else x)) fun ans =>
      Comp.pure (if h : ans.val < k then ⟨ans.val, h⟩ else v)

/-- **Lemma 3.8 Query Cost**: every level-ancestor query takes at most `15` ops. -/
theorem queryLA_cost_le {k : ℕ} {F : RootedForest k} (idx : LAIndex F)
    (v : Fin k) (j : ℕ) (hj : j ≤ F.depth v) :
    (queryLA idx v j hj).cost ≤ 15 := by
  unfold queryLA
  simp only [bind_emit_cost]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (comp_ite_cost_le _ _ _ 12 ?_ ?_) 1) 1) 1) (by omega)
  · simp only [bind_emit_cost, Comp.pure_cost]; omega
  · rw [Comp.bind_cost']
    have hpcost : (if idx.marked (Fin.castSucc v) = true then Comp.pure (Fin.castSucc v)
        else Comp.emit Op.arrayRead (idx.compMarkedPar (Fin.castSucc v))).cost ≤ 1 :=
      comp_ite_cost_le _ _ _ 1 (by simp) (by simp)
    simp only [bind_emit_cost]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (comp_ite_cost_le _ _ _ 9 ?_ ?_) 1) 1) _) (by omega)
    · simp only [Comp.pure_cost]; omega
    · simp only [bind_emit_cost, Comp.pure_cost]; omega

private theorem queryLA_ladder_step {k : ℕ} {F : RootedForest k} (idx : LAIndex F)
    (v : Fin k) (p x : Fin (k + 1)) (h rem : ℕ)
    (hx_eq : x = F.augment.ancestorUp p h)
    (hrem_lt_h : rem < h)
    (hh_le_dp : h ≤ F.augment.depth p)
    (hrem_dep : rem ≤ F.augment.depth x) :
    (if hidx : idx.ladderPos x - rem < (idx.ladder (idx.pathTopArr x)).size then
      (idx.ladder (idx.pathTopArr x))[idx.ladderPos x - rem] else x) =
      F.augment.ancestorUp p (h + rem) := by
  have hx_anc_p : F.augment.IsAncestor x p := by rw [hx_eq]; exact F.augment.isAncestor_ancestorUp p h
  have hx_dep : F.augment.depth x = F.augment.depth p - h := by rw [hx_eq]; exact F.augment.depth_ancestorUp p h
  have hht_x : h ≤ treeHeight F.augment x := by
    have hsub := depth_sub_le_treeHeight F.augment hx_anc_p
    omega
  have hrem_ht : rem ≤ treeHeight F.augment x := by omega
  obtain ⟨_, hlt_lad, hlad_val⟩ := extendedLadder_lookup F.augment x rem hrem_ht hrem_dep
  have hpos_eq : idx.ladderPos x =
      min (treeHeight F.augment (pathTopOf F.augment x) + 1) (F.augment.depth (pathTopOf F.augment x)) +
        (F.augment.depth x - F.augment.depth (pathTopOf F.augment x)) := by
    rw [idx.hladderPos x, idx.hpathTop x]
  have hlad_eq : idx.ladder (idx.pathTopArr x) = extendedLadder F.augment (pathTopOf F.augment x) := by
    rw [idx.hladder, idx.hpathTop x]
  have hidx_lt : idx.ladderPos x - rem < (idx.ladder (idx.pathTopArr x)).size := by
    rw [hpos_eq, hlad_eq]; exact hlt_lad
  rw [dif_pos hidx_lt]
  have hans_eq : (idx.ladder (idx.pathTopArr x))[idx.ladderPos x - rem]'hidx_lt =
      F.augment.ancestorUp x rem := by
    have hgen : ∀ (arr : Array (Fin (k + 1))) (pos : ℕ) (h1 : pos - rem < arr.size),
        arr = extendedLadder F.augment (pathTopOf F.augment x) →
        pos = min (treeHeight F.augment (pathTopOf F.augment x) + 1) (F.augment.depth (pathTopOf F.augment x)) +
          (F.augment.depth x - F.augment.depth (pathTopOf F.augment x)) →
        arr[pos - rem]'h1 = F.augment.ancestorUp x rem := by
      intro arr pos h1 harr hpos; subst harr; subst hpos; exact hlad_val
    exact hgen _ _ hidx_lt hlad_eq hpos_eq
  rw [hans_eq, hx_eq, F.augment.ancestorUp_add]

/-- **Lemma 3.8 Exact Correctness**: `queryLA` returns the exact ancestor `F.ancestorAt v j`. -/
theorem queryLA_val {k : ℕ} {F : RootedForest k} (idx : LAIndex F)
    (v : Fin k) (j : ℕ) (hj : j ≤ F.depth v) :
    (queryLA idx v j hj).val = F.ancestorAt v j := by
  unfold queryLA
  simp only [bind_emit_val]
  set v' : Fin (k + 1) := Fin.castSucc v
  set j' := j + 1
  have htarget_aug : F.augment.ancestorAt v' j' = Fin.castSucc (F.ancestorAt v j) :=
    F.augment_ancestorAt_castSucc v hj
  have hj'_le : j' ≤ F.augment.depth v' := by simp [v', j']; omega
  have hBpos : 0 < idx.B := by rw [idx.hB]; exact blockParam_pos (k + 1)
  set mv := idx.marked v'
  set u := idx.compTopArr v'
  by_cases hin : (!mv && decide (F.augment.depth u ≤ j')) = true
  · simp only [decide_eq_true hin, ↓reduceIte, bind_emit_val, Comp.pure_val]
    have hmv : mv = false := by
      have := (Bool.and_eq_true _ _).mp hin; simpa using this.1
    have hdu_le : F.augment.depth u ≤ j' := by
      have := (Bool.and_eq_true _ _).mp hin; exact of_decide_eq_true this.2
    have hmv' : isMarked F idx.B v' = false := by rw [← idx.hmarked v']; exact hmv
    have hu_eq : u = compTop F idx.B v' := idx.hcompTop v'
    have hct := compTop_spec F idx.B v' hmv'
    have hu_unm : isMarked F idx.B u = false := by rw [hu_eq]; exact hct.1
    have hu_marked : idx.marked u = false := by rw [idx.hmarked u]; exact hu_unm
    have hcode : (idx.shapeCode u).val = bitsToNat (unmarkedShapeBits F idx.B u) :=
      idx.hshapeCode u hu_marked
    obtain ⟨hli_lt, hli_eq⟩ := idx.hlocalIdx v' hmv
    change (idx.localIdx v').val < (unmarkedPreorder F idx.B u).length at hli_lt
    change (unmarkedPreorder F idx.B u)[(idx.localIdx v').val]'hli_lt = v' at hli_eq
    have hparse := parseShapeAux_unmarked F idx.B u [] 0 []
    dsimp only at hparse
    obtain ⟨_, _, newEntries, hres_eq, hlen_eq, hspec_ent⟩ := hparse
    simp only [List.nil_append] at hres_eq
    have hrow_spec := hspec_ent (idx.localIdx v').val hli_lt
    simp only [hli_eq, List.length_nil, zero_add] at hrow_spec
    obtain ⟨hanc_uv, hrow_len, _, hanc_d⟩ := hrow_spec
    set relD := j' - F.augment.depth u
    have hrelD_le : relD ≤ F.augment.depth v' - F.augment.depth u := by omega
    have hrelD_lt_B : relD < idx.B := by
      let g : Fin (F.augment.depth v' - F.augment.depth u + 1) → Fin (unmarkedPreorder F idx.B u).length :=
        fun d =>
          have hd := hanc_d d.val (by omega)
          ⟨Classical.choose hd, (Classical.choose_spec hd).1⟩
      have hg_inj : Function.Injective g := by
        intro d1 d2 hgd
        have h1 := (Classical.choose_spec (hanc_d d1.val (by omega))).2.2
        have h2 := (Classical.choose_spec (hanc_d d2.val (by omega))).2.2
        have hidx_eq : Classical.choose (hanc_d d1.val (by omega)) =
            Classical.choose (hanc_d d2.val (by omega)) := congrArg Fin.val hgd
        have hval_eq : F.augment.ancestorAt v' (F.augment.depth u + d1.val) =
            F.augment.ancestorAt v' (F.augment.depth u + d2.val) := by
          rw [← h1, ← h2]; congr 1
        have hdep_eq := congrArg F.augment.depth hval_eq
        rw [F.augment.depth_ancestorAt (by omega), F.augment.depth_ancestorAt (by omega)] at hdep_eq
        ext; omega
      have hcard := Fintype.card_le_of_injective g hg_inj
      simp only [Fintype.card_fin] at hcard
      have hltB := unmarkedPreorder_length_lt F idx.B u hu_unm
      omega
    simp only [hrelD_lt_B, ↓reduceDIte, idx.hshapeTable]
    unfold shapeTableLookup
    simp only [hcode, natToBits_bitsToNat, hres_eq]
    have hli_lt' : (idx.localIdx v').val < newEntries.length := by omega
    have hrel_lt' : relD < (newEntries[(idx.localIdx v').val]'hli_lt').length := by omega
    obtain ⟨ancIdx, hanc_lt, hval_anc, hnode_anc⟩ := hanc_d relD hrelD_le
    have hanc_lt_B : ancIdx < idx.B := lt_trans hanc_lt (unmarkedPreorder_length_lt F idx.B u hu_unm)
    simp only [hli_lt', hrel_lt', hval_anc, hanc_lt_B, ↓reduceDIte]
    have hltg := idx.hlocalToGlobal u ⟨ancIdx, hanc_lt_B⟩ hanc_lt
    have hdepth_add : F.augment.depth u + relD = j' := by omega
    rw [hnode_anc, hdepth_add, htarget_aug] at hltg
    simp only [hltg]
    simp [(F.ancestorAt v j).isLt]
  · simp only [decide_eq_false hin, Bool.false_eq_true, ↓reduceIte]
    rw [Comp.bind_val']
    simp only [bind_emit_val]
    generalize hp_def : (if mv = true then Comp.pure v' else Comp.emit .arrayRead (idx.compMarkedPar v')).val = p
    have hp_anc : F.augment.IsAncestor p v' ∧ j' ≤ F.augment.depth p := by
      rw [← hp_def]
      by_cases hmv : mv = true
      · simp only [hmv, ↓reduceIte, Comp.pure_val]
        exact ⟨F.augment.isAncestor_refl v', hj'_le⟩
      · have hmv' : mv = false := by cases h : mv <;> simp_all
        simp only [hmv', Bool.false_eq_true, ↓reduceIte, Comp.emit_val]
        have hdu_gt : j' < F.augment.depth u := by
          by_contra hle; push Not at hle
          exact hin (by simp [hmv', hle])
        have ⟨hpar_u, _⟩ := idx.hcompMarkedPar v' hmv'
        have hct := compTop_spec F idx.B v' (by rw [← idx.hmarked v']; exact hmv')
        have hu_anc : F.augment.IsAncestor u v' := by dsimp only [u]; rw [idx.hcompTop v']; exact hct.2.1
        have hdu_par := F.augment.depth_parent u (idx.compMarkedPar v') hpar_u
        exact ⟨F.augment.isAncestor_trans (F.augment.isAncestor_parent hpar_u) hu_anc, by omega⟩
    have hp_target : F.augment.ancestorAt p j' = Fin.castSucc (F.ancestorAt v j) := by
      rw [← htarget_aug, ← hp_anc.1.2, F.augment.ancestorAt_ancestorAt hp_anc.2 hp_anc.1.1]
    generalize hd_def : F.augment.depth p - j' = d
    have hp_up : F.augment.ancestorUp p d = Fin.castSucc (F.ancestorAt v j) := by
      rw [← hd_def]; exact hp_target
    by_cases hd0 : d = 0
    · simp only [decide_eq_true hd0, ↓reduceIte, Comp.pure_val]
      have hp_eq : p = Fin.castSucc (F.ancestorAt v j) := by
        simpa [hd0] using hp_up
      rw [hp_eq]; simp [(F.ancestorAt v j).isLt]
    · simp only [decide_eq_false hd0, Bool.false_eq_true, ↓reduceIte, bind_emit_val, Comp.pure_val]
      have hd_pos : 0 < d := by omega
      have hd_lt : d < k + 2 := by
        have := F.augment.depth_lt p; omega
      simp only [hd_lt, ↓reduceDIte]
      have hfl : idx.floorLog ⟨d, hd_lt⟩ = Nat.log 2 d := idx.hfloorLog ⟨d, hd_lt⟩
      generalize hi_def : Nat.log 2 d = i
      have hi_lt : i < idx.jumpLevels := by
        rw [idx.hjumpLevels, ← hi_def]
        have := Nat.log_mono_right (b := 2) (le_of_lt hd_lt)
        omega
      simp only [hfl, hi_def, hi_lt, ↓reduceDIte]
      have hh_le : 2 ^ i ≤ d := by rw [← hi_def]; exact Nat.pow_log_le_self 2 (by omega)
      have hh_gt : d < 2 ^ (i + 1) := by rw [← hi_def]; exact Nat.lt_pow_succ_log_self (by norm_num) d
      have hpow2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; ring
      have hx_eq : idx.jumpTable p ⟨i, hi_lt⟩ = F.augment.ancestorUp p (2 ^ i) := idx.hjumpTable p ⟨i, hi_lt⟩
      have hx_dep : F.augment.depth (idx.jumpTable p ⟨i, hi_lt⟩) = F.augment.depth p - 2 ^ i := by
        rw [hx_eq]; exact F.augment.depth_ancestorUp p (2 ^ i)
      have hstep := queryLA_ladder_step idx v p (idx.jumpTable p ⟨i, hi_lt⟩) (2 ^ i) (d - 2 ^ i)
        hx_eq (by omega) (by omega) (by omega)
      have hsum : 2 ^ i + (d - 2 ^ i) = d := by omega
      rw [hsum, hp_up] at hstep
      have hfin_ite : ∀ (a : Fin (k + 1)) (b : Fin k), a = Fin.castSucc b →
          (if h : a.val < k then ⟨a.val, h⟩ else v) = b := by
        intro a b hab; subst hab; simp [b.isLt]
      exact hfin_ite _ _ hstep

end LevelAncestors

/-! ## Section 6: Combined Tree Queries (Lemma 3.9 / `lem:trees`) -/

/-- Combined LCA and Level Ancestor index on a rooted forest `F : RootedForest k`
(Lemma 3.9). -/
structure TreeQueryIndex {k : ℕ} (F : RootedForest k) where
  lcaIdx : LCAIndex F
  laIdx : LAIndex F

/-- Build both the LCA and Level Ancestor indices in `O(k)` total operations (Lemma 3.9). -/
noncomputable def buildTreeQueries {k : ℕ} (F : RootedForest k) : Comp (TreeQueryIndex F) :=
  Comp.bind (buildLCA F) fun lcaIdx =>
  Comp.bind (buildLA F) fun laIdx =>
  Comp.pure ⟨lcaIdx, laIdx⟩

/-- **Lemma 3.9 Preprocessing Cost**: `O(k)` operations total. -/
theorem buildTreeQueries_cost_le {k : ℕ} (F : RootedForest k) :
    (buildTreeQueries F).cost ≤ 1100 * (k + 1) := by
  unfold buildTreeQueries
  simp only [Comp.bind_cost', Comp.pure_cost, add_zero]
  have h1 := buildLCA_cost_le F
  have h2 := buildLA_cost_le F
  omega

/-- Combined `O(1)` LCA query on `TreeQueryIndex`. -/
def TreeQueryIndex.queryLCA {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (u v : Fin k) : Comp (Option (Fin k)) :=
  SSSP.Primitives.queryLCA idx.lcaIdx u v

/-- Combined `O(1)` Level Ancestor query on `TreeQueryIndex`. -/
def TreeQueryIndex.queryLA {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (v : Fin k) (j : ℕ) (hj : j ≤ F.depth v) : Comp (Fin k) :=
  SSSP.Primitives.queryLA idx.laIdx v j hj

theorem TreeQueryIndex.queryLCA_val {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (u v : Fin k) :
    (idx.queryLCA u v).val = F.lca u v :=
  SSSP.Primitives.queryLCA_val idx.lcaIdx u v

theorem TreeQueryIndex.queryLCA_cost_le {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (u v : Fin k) :
    (idx.queryLCA u v).cost ≤ 20 :=
  SSSP.Primitives.queryLCA_cost_le idx.lcaIdx u v

theorem TreeQueryIndex.queryLA_val {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (v : Fin k) (j : ℕ) (hj : j ≤ F.depth v) :
    (idx.queryLA v j hj).val = F.ancestorAt v j :=
  SSSP.Primitives.queryLA_val idx.laIdx v j hj

theorem TreeQueryIndex.queryLA_cost_le {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (v : Fin k) (j : ℕ) (hj : j ≤ F.depth v) :
    (idx.queryLA v j hj).cost ≤ 15 :=
  SSSP.Primitives.queryLA_cost_le idx.laIdx v j hj

end SSSP.Primitives
