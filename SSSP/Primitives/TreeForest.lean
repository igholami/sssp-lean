import SSSP.Model.CostModel
import SSSP.Model.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Rooted forests, exact ancestry, and mathematical lowest common ancestors. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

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


end SSSP.Primitives
