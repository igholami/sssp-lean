import SSSP.Evaluation.FoldTraceCongruence
import SSSP.Evaluation.Hierarchy
import SSSP.Evaluation.RuntimeDoublingTable
import SSSP.Primitives.FoldProperties
import SSSP.Primitives.EulerTourConstruction
import SSSP.Primitives.TreeQueries
import SSSP.Primitives.SearchSelect
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Hierarchy Normalization and Mass Bound (Section 4.1, Lemma 4.3 / `lem:mass`)

Given an `OrderedHierarchy D` on `N` states and `M` arcs (with exact root ancestor
condition `H.IsExactAnc`):
1. Selects a certified physical spanning forest `F : RootedForest D.N` on states
   using `TreeQueryIndex` (LCA/LA) and child-quotient + per-root BFS in
   `O(N + links.length)` ops.
2. Computes subtree mass `S(C)` (selected `F`-edges + internal heights below `C`),
   identifies normalization links (`4 * S(C) ≥ h(P)`), builds connected power-of-two
   tables rounding `h(C)` down to `nu(C) ∈ (h(C)/2, h(C)]`, and proves the
   mass-charging bound `≤ 16 * c0 * N` on total table crossings.
3. Contracts equal-unit internal links, preserving light-arc acyclicity (`< nu(C)`),
   forest subtree connectivity, physical diameter bounds (`≤ S(C)`), strict parent
   unit doubling (`nu P ≥ 2 * nu C`), dyadic alignment or small mass
   (`(∃ j, nu P = 2^j * nu C) ∨ 2 * S C < nu P`), and
   `∑_{C internal} S(C) / nu(C) ≤ 8 * c0 * N`.
4. Exports `NormalizedHierarchy D`, `normalizeHierarchy`, and `normalizeHierarchy_cost_le`
   (`O(c0 * N + M + links.length)` ops).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SSSP.Evaluation

open SSSP.Model SSSP.Primitives

/-! ## Section 1: Basic Hierarchy Forest Lemmas and Geometric Series -/

private def compBindWith {α β : Type} (c : Comp α) (f : (a : α) → a = c.val → Comp β) : Comp β :=
  let next := f c.val rfl
  ⟨next.val, c.trace ++ next.trace⟩

@[simp] private theorem compBindWith_val {α β : Type} (c : Comp α)
    (f : (a : α) → a = c.val → Comp β) :
    (compBindWith c f).val = (f c.val rfl).val := rfl

@[simp] private theorem compBindWith_cost {α β : Type} (c : Comp α)
    (f : (a : α) → a = c.val → Comp β) :
    (compBindWith c f).cost = c.cost + (f c.val rfl).cost := List.length_append

/-- Exactness of `H.isAnc` at roots (satisfied by every laminar hierarchy, e.g.
`LocalHierarchyResult.isAnc_root`). -/
def OrderedHierarchy.IsExactAnc {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) : Prop :=
  ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r

/-- View an `OrderedHierarchy D` as a `RootedForest H.K`. -/
def OrderedHierarchy.toForest {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) : RootedForest H.K where
  parent := H.parent
  depth := H.depth
  depth_root := H.depth_root
  depth_parent := H.depth_child

@[simp] theorem OrderedHierarchy.toForest_parent {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) : H.toForest.parent = H.parent := rfl

@[simp] theorem OrderedHierarchy.toForest_depth {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) : H.toForest.depth = H.depth := rfl

@[simp] theorem OrderedHierarchy.toForest_ancestorAt_depth {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (v : Fin H.K) : H.toForest.ancestorAt v (H.depth v) = v :=
  RootedForest.ancestorAt_depth H.toForest v

theorem OrderedHierarchy.isAnc_of_forest {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) {a u : Fin H.K} (h : H.toForest.IsAncestor a u) :
    H.isAnc a u := by
  have hgen : ∀ (d : ℕ) (u : Fin H.K), H.depth u = d → H.toForest.IsAncestor a u → H.isAnc a u := by
    intro d
    induction d with
    | zero =>
      intro u hd ha
      have hda : H.depth a = 0 := by have := ha.1; simp only [OrderedHierarchy.toForest_depth] at this; omega
      have heq : a = u := by
        have h2 := ha.2
        simp only [OrderedHierarchy.toForest_depth] at h2
        rw [hda, ← hd] at h2
        have h3 := H.toForest_ancestorAt_depth u
        rw [h3] at h2; exact h2.symm
      subst heq; exact H.isAnc_refl a
    | succ d ih =>
      intro u hd ha
      cases hp : H.parent u with
      | none => have := H.depth_root u hp; omega
      | some p =>
        rw [H.isAnc_parent u p hp a]
        by_cases hau : a = u
        · exact Or.inl hau
        · right
          have hdp : H.depth p = d := by have := H.depth_child u p hp; omega
          exact ih p hdp (H.toForest.isAncestor_of_parent_ne hp ha hau)
  exact hgen (H.depth u) u rfl h

theorem OrderedHierarchy.isAnc_iff_forest {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (a u : Fin H.K) :
    H.isAnc a u ↔ H.toForest.IsAncestor a u := by
  constructor
  · have hgen : ∀ (d : ℕ) (u : Fin H.K), H.depth u = d → H.isAnc a u → H.toForest.IsAncestor a u := by
      intro d
      induction d with
      | zero =>
        intro u hd ha
        cases hp : H.parent u with
        | none =>
          have heq := hex u a hp ha
          subst heq; exact H.toForest.isAncestor_refl a
        | some p => have := H.depth_child u p hp; omega
      | succ d ih =>
        intro u hd ha
        cases hp : H.parent u with
        | none => have := H.depth_root u hp; omega
        | some p =>
          rw [H.isAnc_parent u p hp a] at ha
          rcases ha with rfl | hap
          · exact H.toForest.isAncestor_refl a
          · have hdp : H.depth p = d := by have := H.depth_child u p hp; omega
            exact H.toForest.isAncestor_trans (ih p hdp hap) (H.toForest.isAncestor_parent hp)
    exact hgen (H.depth u) u rfl
  · exact H.isAnc_of_forest

theorem OrderedHierarchy.rootOf_eq_forest {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (u : Fin H.K) :
    H.rootOf u = H.toForest.rootOf u := by
  have h1 : H.toForest.IsAncestor (H.rootOf u) u :=
    (H.isAnc_iff_forest hex _ _).mp (H.rootOf_anc u)
  have h2 : H.toForest.IsAncestor (H.toForest.rootOf u) u := H.toForest.isAncestor_rootOf u
  have hd1 : H.toForest.depth (H.rootOf u) = 0 := H.depth_root _ (H.rootOf_isRoot u)
  have hd2 : H.toForest.depth (H.toForest.rootOf u) = 0 := H.toForest.depth_rootOf u
  exact H.toForest.isAncestor_of_eq_depth h1 h2 (hd1.trans hd2.symm)

theorem OrderedHierarchy.isInternal_of_parent {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) {c p : Fin H.K} (hp : H.parent c = some p) :
    H.isInternal p = true := by
  rw [H.isInternal_iff]
  rintro ⟨x, rfl⟩
  exact H.leaf_is_leaf x c hp

theorem OrderedHierarchy.leaf_not_internal {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (x : Fin D.N) :
    H.isInternal (H.leaf x) = false := by
  cases h : H.isInternal (H.leaf x) with
  | false => rfl
  | true => exfalso; exact (H.isInternal_iff _).mp h ⟨x, rfl⟩

theorem OrderedHierarchy.exists_leaf_below {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (u : Fin H.K) :
    ∃ x : Fin D.N, H.toForest.IsAncestor u (H.leaf x) := by
  have hgen : ∀ (rem : ℕ) (u : Fin H.K), H.K - H.depth u ≤ rem →
      ∃ x : Fin D.N, H.toForest.IsAncestor u (H.leaf x) := by
    intro rem
    induction rem with
    | zero =>
      intro u hrem
      have hlt := H.toForest.depth_lt u; change H.depth u < H.K at hlt; omega
    | succ rem ih =>
      intro u hrem
      by_cases hint : H.isInternal u = true
      · have hdeg := H.internal_deg_ge_two u hint
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card)
        have hpc : H.parent c = some u := (Finset.mem_filter.mp hc).2
        have hdc : H.depth c = H.depth u + 1 := H.depth_child c u hpc
        have hlt := H.toForest.depth_lt c; change H.depth c < H.K at hlt
        obtain ⟨x, hx⟩ := ih c (by omega)
        exact ⟨x, H.toForest.isAncestor_trans (H.toForest.isAncestor_parent hpc) hx⟩
      · have hnot : ¬ (u ∉ Set.range H.leaf) := fun h => hint ((H.isInternal_iff u).mpr h)
        push Not at hnot
        obtain ⟨x, rfl⟩ := hnot
        exact ⟨x, H.toForest.isAncestor_refl _⟩
  exact hgen H.K u (by omega)

theorem OrderedHierarchy.card_counts {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) :
    let internals := Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true)
    let roots := Finset.univ.filter (fun u : Fin H.K => H.parent u = none)
    let deg : Fin H.K → ℕ := fun u => (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card
    internals.card + D.N = H.K ∧
    (∑ u ∈ internals, deg u) + roots.card = H.K ∧
    (∑ u ∈ internals, (deg u - 1)) + roots.card = D.N ∧
    H.K ≤ 2 * D.N := by
  intro internals roots deg
  set leaves := Finset.univ.filter (fun u : Fin H.K => H.isInternal u = false)
  have hleaves_eq : leaves = Finset.univ.image H.leaf := by
    ext u
    simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      have hnot : ¬ (H.isInternal u = true) := by simp [hf]
      rw [H.isInternal_iff] at hnot; push Not at hnot
      obtain ⟨x, rfl⟩ := hnot; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact H.leaf_not_internal x
  have hleaves_card : leaves.card = D.N := by
    rw [hleaves_eq, Finset.card_image_of_injective _ H.leaf_inj, Finset.card_univ, Fintype.card_fin]
  have hint_leaves : internals.card + D.N = H.K := by
    rw [← hleaves_card]
    have hdisj : Disjoint internals leaves := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [internals, leaves, Finset.mem_filter] at hu1 hu2
      rw [hu1.2] at hu2; exact Bool.noConfusion hu2.2
    have hunion : internals ∪ leaves = Finset.univ := by
      ext u; simp only [internals, leaves, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases H.isInternal u <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum_deg : (∑ u ∈ internals, deg u) + roots.card = H.K := by
    have hnonroots : (Finset.univ.filter fun c : Fin H.K => (H.parent c).isSome).card + roots.card = H.K := by
      have hdisj : Disjoint (Finset.univ.filter fun c : Fin H.K => (H.parent c).isSome) roots := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        simp only [roots, Finset.mem_filter] at hc1 hc2; rw [hc2.2] at hc1; simp at hc1
      have hunion : (Finset.univ.filter fun c : Fin H.K => (H.parent c).isSome) ∪ roots = Finset.univ := by
        ext c; simp only [roots, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases H.parent c <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hbi : (Finset.univ.filter fun c : Fin H.K => (H.parent c).isSome) =
        internals.biUnion (fun u => Finset.univ.filter fun c : Fin H.K => H.parent c = some u) := by
      ext c; simp only [internals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hs; obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs; exact ⟨p, H.isInternal_of_parent hp, hp⟩
      · rintro ⟨p, _, hp⟩; simp [hp]
    have hpair : Set.PairwiseDisjoint (internals : Set (Fin H.K))
        (fun u => Finset.univ.filter fun c : Fin H.K => H.parent c = some u) := by
      intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c hc1 hc2
      simp only [Finset.mem_filter] at hc1 hc2; rw [hc1.2] at hc2; exact hne (Option.some.inj hc2.2)
    have hcard_bi : (Finset.univ.filter fun c : Fin H.K => (H.parent c).isSome).card =
        ∑ u ∈ internals, deg u := by rw [hbi, Finset.card_biUnion hpair]
    omega
  have hsum_deg_sub : (∑ u ∈ internals, (deg u - 1)) + internals.card = ∑ u ∈ internals, deg u := by
    have h1 : ∀ u ∈ internals, deg u - 1 + 1 = deg u := by
      intro u hu; have := H.internal_deg_ge_two u (Finset.mem_filter.mp hu).2; dsimp only [deg]; omega
    calc (∑ u ∈ internals, (deg u - 1)) + internals.card
        = ∑ u ∈ internals, (deg u - 1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ u ∈ internals, deg u := Finset.sum_congr rfl h1
  have h2int : 2 * internals.card ≤ ∑ u ∈ internals, deg u := by
    calc 2 * internals.card = ∑ _u ∈ internals, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ internals, deg u :=
            Finset.sum_le_sum fun u hu => H.internal_deg_ge_two u (Finset.mem_filter.mp hu).2
  refine ⟨hint_leaves, hsum_deg, by omega, by omega⟩

theorem OrderedHierarchy.K_le_two_mul_N {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) : H.K ≤ 2 * D.N :=
  H.card_counts.2.2.2

theorem OrderedHierarchy.height_le_of_isAnc {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) {a u : Fin H.K}
    (hu : H.isInternal u = true) (hanc : H.toForest.IsAncestor a u) :
    H.height u ≤ H.height a := by
  have hgen : ∀ (t : ℕ) (u : Fin H.K), H.isInternal u = true →
      H.height u ≤ H.height (H.toForest.ancestorUp u t) := by
    intro t
    induction t with
    | zero => intro u _; simp
    | succ t ih =>
      intro u hu
      cases hp : H.parent u with
      | none => rw [H.toForest.ancestorUp_root hp]
      | some p =>
        rw [H.toForest.ancestorUp_parent hp]
        exact (H.height_mono u p hu hp).trans (ih p (H.isInternal_of_parent hp))
  obtain ⟨t, _, rfl⟩ := (H.toForest.isAncestor_iff_ancestorUp a u).mp hanc
  exact hgen t u hu

/-- Geometric series bound for any list of positive reals that at least double at every step. -/
theorem sum_inv_le_two_div {t0 : ℝ} (ht0 : 0 < t0) :
    ∀ (ts : List ℝ),
      (∀ t ∈ ts, t0 ≤ t) →
      (∀ (i : ℕ) (hi : i + 1 < ts.length), 2 * ts[i] ≤ ts[i + 1]) →
      (ts.map fun t => 1 / t).sum ≤ 2 / t0 := by
  intro ts
  induction ts generalizing t0 with
  | nil => intro _ _; simp only [List.map_nil, List.sum_nil]; positivity
  | cons a rest ih =>
    intro hge hdoub
    simp only [List.map_cons, List.sum_cons]
    have ha : t0 ≤ a := hge a List.mem_cons_self
    have ha_pos : 0 < a := lt_of_lt_of_le ht0 ha
    cases rest with
    | nil =>
      simp only [List.map_nil, List.sum_nil, add_zero]
      have h1 : 1 / a ≤ 1 / t0 := one_div_le_one_div_of_le ht0 ha
      have h2 : 1 / t0 ≤ 2 / t0 := by rw [div_le_div_iff_of_pos_right ht0]; norm_num
      linarith
    | cons b tl =>
      have hab : 2 * a ≤ b := hdoub 0 (by simp)
      have hb_pos : 0 < 2 * a := by linarith
      have htail_ge : ∀ t ∈ b :: tl, 2 * a ≤ t := by
        have hmono : ∀ (l : List ℝ) (x : ℝ), 0 ≤ x →
            (∀ (i : ℕ) (hi : i + 1 < l.length), 2 * l[i] ≤ l[i + 1]) →
            ∀ (j : ℕ) (hj : j < l.length), (∀ y, l[0]? = some y → x ≤ y) → x ≤ l[j] := by
          intro l x hx hd j
          induction j with
          | zero => intro hj h0; exact h0 _ (by simp [hj])
          | succ j ihj =>
            intro hj h0
            have hprev := ihj (by omega) h0
            have hstep := hd j hj; linarith
        intro t ht
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
        refine hmono (b :: tl) (2 * a) (by linarith) ?_ j hj (by simp [hab])
        intro i hi; exact hdoub (i + 1) (by simpa using Nat.succ_lt_succ hi)
      have htail_doub : ∀ (i : ℕ) (hi : i + 1 < (b :: tl).length),
          2 * (b :: tl)[i] ≤ (b :: tl)[i + 1] := by
        intro i hi; exact hdoub (i + 1) (by simpa using Nat.succ_lt_succ hi)
      have hrec := ih hb_pos htail_ge htail_doub
      have hdiv_eq : 1 / a + 2 / (2 * a) = 2 / a := by field_simp; ring
      have hle : 2 / a ≤ 2 / t0 := div_le_div_of_nonneg_left (by norm_num) ht0 ha
      linarith

/-- Any nonempty vertex subset `S` of a `RootedForest` connected by undirected forest edges
staying inside `S` is a rooted subtree of `F` with root `r ∈ S` of minimum depth. -/
theorem connected_subset_has_subtree_root {k : ℕ} (F : RootedForest k) (S : Finset (Fin k))
    (hne : S.Nonempty)
    (hconn : ∀ x ∈ S, ∀ y ∈ S,
      Relation.ReflTransGen
        (fun a b : Fin k => a ∈ S ∧ b ∈ S ∧ (F.parent a = some b ∨ F.parent b = some a)) x y) :
    ∃ r ∈ S,
      (∀ x ∈ S, F.IsAncestor r x) ∧
      (∀ x ∈ S, x ≠ r → ∀ p, F.parent x = some p → p ∈ S) := by
  obtain ⟨r, hrS, hrmin⟩ := S.exists_min_image F.depth hne
  have hA : ∀ x ∈ S, F.IsAncestor r x ∧ (∀ a, F.IsAncestor r a → F.IsAncestor a x → a ∈ S) := by
    intro x hxS
    have hpath := hconn r hrS x hxS
    induction hpath with
    | refl =>
      refine ⟨F.isAncestor_refl r, fun a h1 h2 => ?_⟩
      rw [F.isAncestor_antisymm h2 h1]; exact hrS
    | @tail u v _ hstep ih =>
      obtain ⟨huS, hvS, hedge⟩ := hstep
      obtain ⟨hru, hu_cl⟩ := ih huS
      rcases hedge with hpu | hpv
      · have hu_ne : r ≠ u := by
          intro heq; subst heq
          have hd := F.depth_parent r v hpu
          have hmin := hrmin v hvS; omega
        have hrv : F.IsAncestor r v := F.isAncestor_of_parent_ne hpu hru hu_ne
        refine ⟨hrv, fun a hra hav => hu_cl a hra (F.isAncestor_trans hav (F.isAncestor_parent hpu))⟩
      · have hrv : F.IsAncestor r v := F.isAncestor_trans hru (F.isAncestor_parent hpv)
        refine ⟨hrv, fun a hra hav => ?_⟩
        by_cases hav_eq : a = v
        · subst hav_eq; exact hvS
        · exact hu_cl a hra (F.isAncestor_of_parent_ne hpv hav hav_eq)
  refine ⟨r, hrS, fun x hx => (hA x hx).1, fun x hxS hne p hp => ?_⟩
  have ⟨hrx, hcl⟩ := hA x hxS
  exact hcl p (F.isAncestor_of_parent_ne hp hrx hne.symm) (F.isAncestor_parent hp)

/-- Physical triangle inequality along any rooted-forest subtree: if `S` is a rooted subtree
of `F` with root `r`, then `phys.dist (D.proj x) (D.proj y) ≤ ∑_{z ∈ S \ {r}} fWeight z`
for all `x, y ∈ S`. -/
theorem phys_dist_le_subtree_weight {phys : Multigraph} {D : StateGraph phys}
    (F : RootedForest D.N) (fWeight : Fin D.N → ℝ)
    (hnn : ∀ x, 0 ≤ fWeight x)
    (hcert : ∀ x p, F.parent x = some p → phys.dist (D.proj x) (D.proj p) ≤ (fWeight x : WithTop ℝ))
    (S : Finset (Fin D.N)) (r : Fin D.N)
    (hanc : ∀ x ∈ S, F.IsAncestor r x)
    (hpar : ∀ x ∈ S, x ≠ r → ∀ p, F.parent x = some p → p ∈ S)
    {x y : Fin D.N} (hx : x ∈ S) (hy : y ∈ S) :
    phys.dist (D.proj x) (D.proj y) ≤
      ((∑ z ∈ S.erase r, fWeight z : ℝ) : WithTop ℝ) := by
  -- Helper: walk up from u ∈ S to a ∈ S (with a ancestor of u) using only vertices strictly below a
  have hup : ∀ (t : ℕ) (u : Fin D.N), u ∈ S → ∀ (a : Fin D.N),
      F.IsAncestor r a → F.IsAncestor a u → F.depth u - F.depth a = t →
      phys.dist (D.proj u) (D.proj a) ≤
        ((∑ z ∈ S.filter (fun z => F.IsAncestor a z ∧ F.IsAncestor z u ∧ z ≠ a), fWeight z : ℝ) : WithTop ℝ) := by
    intro t
    induction t with
    | zero =>
      intro u hu a _ hau hdt
      have hdeq : F.depth a = F.depth u := by have := hau.1; omega
      have heq : a = u := by
        have := hau.2; rw [hdeq, F.ancestorAt_depth] at this; exact this.symm
      subst heq
      rw [phys.dist_self]
      exact WithTop.coe_le_coe.mpr (Finset.sum_nonneg fun z _ => hnn z)
    | succ t ih =>
      intro u hu a hra hau hdt
      have hu_ne_a : u ≠ a := by intro h; subst h; omega
      have hu_ne_r : u ≠ r := by
        intro h; subst h; have := hra.1; omega
      cases hp : F.parent u with
      | none => have := F.depth_root u hp; omega
      | some p =>
        have hpS : p ∈ S := hpar u hu hu_ne_r p hp
        have hap : F.IsAncestor a p := F.isAncestor_of_parent_ne hp hau hu_ne_a.symm
        have hdp : F.depth u = F.depth p + 1 := F.depth_parent u p hp
        have hrec := ih p hpS a hra hap (by omega)
        have hstep := hcert u p hp
        have htri := (phys.dist_triangle (D.proj u) (D.proj p) (D.proj a)).trans (add_le_add hstep hrec)
        rw [← WithTop.coe_add] at htri
        refine htri.trans (WithTop.coe_le_coe.mpr ?_)
        set A := S.filter (fun z => F.IsAncestor a z ∧ F.IsAncestor z u ∧ z ≠ a)
        set B := S.filter (fun z => F.IsAncestor a z ∧ F.IsAncestor z p ∧ z ≠ a)
        have huA : u ∈ A := Finset.mem_filter.mpr ⟨hu, hau, F.isAncestor_refl u, hu_ne_a⟩
        have hu_notB : u ∉ B := by
          simp only [B, Finset.mem_filter, not_and]
          intro _ _ hup' _; have := hup'.1; omega
        have hsub : insert u B ⊆ A := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzB
          · exact huA
          · obtain ⟨hzS, h1, h2, h3⟩ := Finset.mem_filter.mp hzB
            exact Finset.mem_filter.mpr ⟨hzS, h1, F.isAncestor_trans h2 (F.isAncestor_parent hp), h3⟩
        have hsum_ins : fWeight u + ∑ z ∈ B, fWeight z = ∑ z ∈ insert u B, fWeight z :=
          (Finset.sum_insert hu_notB).symm
        rw [hsum_ins]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnn z
  have hsame : F.sameComponent x y :=
    (F.sameComponent_iff_exists_common x y).mpr ⟨r, hanc x hx, hanc y hy⟩
  cases hlca : F.lca x y with
  | none => exact absurd ((F.lca_eq_none_iff x y).mp hlca) (not_not.mpr hsame)
  | some w =>
    have ⟨hwx, hwy⟩ := F.lca_is_common_ancestor hlca
    have hrw : F.IsAncestor r w := F.lca_isAncestor_of_common hlca (hanc x hx) (hanc y hy)
    have hpx := hup (F.depth x - F.depth w) x hx w hrw hwx rfl
    have hpy := hup (F.depth y - F.depth w) y hy w hrw hwy rfl
    rw [phys.dist_comm (D.proj y) (D.proj w)] at hpy
    have htri := (phys.dist_triangle (D.proj x) (D.proj w) (D.proj y)).trans (add_le_add hpx hpy)
    rw [← WithTop.coe_add] at htri
    refine htri.trans (WithTop.coe_le_coe.mpr ?_)
    set Ax := S.filter (fun z => F.IsAncestor w z ∧ F.IsAncestor z x ∧ z ≠ w)
    set Ay := S.filter (fun z => F.IsAncestor w z ∧ F.IsAncestor z y ∧ z ≠ w)
    have hdisj : Disjoint Ax Ay := by
      rw [Finset.disjoint_left]
      intro z hzx hzy
      obtain ⟨_, hwz, hzx', hne⟩ := Finset.mem_filter.mp hzx
      obtain ⟨_, _, hzy', _⟩ := Finset.mem_filter.mp hzy
      have hzw : F.IsAncestor z w := F.lca_isAncestor_of_common hlca hzx' hzy'
      exact hne (F.isAncestor_antisymm hzw hwz)
    have hsub : Ax ∪ Ay ⊆ S.erase r := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzx | hzy
      · obtain ⟨hzS, hwz, _, hne⟩ := Finset.mem_filter.mp hzx
        refine Finset.mem_erase.mpr ⟨?_, hzS⟩
        intro hzr; subst hzr
        exact hne (F.isAncestor_antisymm hrw hwz)
      · obtain ⟨hzS, hwz, _, hne⟩ := Finset.mem_filter.mp hzy
        refine Finset.mem_erase.mpr ⟨?_, hzS⟩
        intro hzr; subst hzr
        exact hne (F.isAncestor_antisymm hrw hwz)
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnn z

/-! ## Section 2: Certified Physical Spanning Forest Selection -/

private structure LinkRec {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D) where
  lca : Fin H.K
  c1 : Fin H.K
  c2 : Fin H.K
  lk : PhysLink D

/-- Classify all links in `H.links` to their LCA and immediate children via `TreeQueryIndex`. -/
private noncomputable def classifyLinks {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (idx : TreeQueryIndex H.toForest) :
    List (PhysLink D) → Comp (List (LinkRec H))
  | [] => Comp.pure []
  | lk :: rest =>
    Comp.bind (idx.queryLCA (H.leaf lk.x) (H.leaf lk.y)) fun oC =>
      match oC with
      | none => classifyLinks H idx rest
      | some C =>
        Comp.bind (Comp.emit .arrayRead (H.isInternal C)) fun isInt =>
          if isInt then
            Comp.bind (Comp.realLe lk.weight (H.linkBoundHeight C)) fun wOk =>
              if wOk then
                if h1 : H.depth C + 1 ≤ H.depth (H.leaf lk.x) then
                  if h2 : H.depth C + 1 ≤ H.depth (H.leaf lk.y) then
                    Comp.bind (idx.queryLA (H.leaf lk.x) (H.depth C + 1) h1) fun c1 =>
                    Comp.bind (idx.queryLA (H.leaf lk.y) (H.depth C + 1) h2) fun c2 =>
                    Comp.bind (Comp.emit .wordCmp (decide (c1 ≠ c2))) fun neq =>
                      if neq then
                        Comp.bind (classifyLinks H idx rest) fun tail =>
                          Comp.emit .arrayWrite (⟨C, c1, c2, lk⟩ :: tail)
                      else classifyLinks H idx rest
                  else classifyLinks H idx rest
                else classifyLinks H idx rest
              else classifyLinks H idx rest
          else classifyLinks H idx rest

private theorem classifyLinks_len_le {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (idx : TreeQueryIndex H.toForest) (ls : List (PhysLink D)) :
    (classifyLinks H idx ls).val.length ≤ ls.length := by
  induction ls with
  | nil => simp [classifyLinks]
  | cons lk rest ih =>
    unfold classifyLinks; simp only [H.linkBoundHeight_eq, Comp.bind_val', List.length_cons]
    cases (idx.queryLCA (H.leaf lk.x) (H.leaf lk.y)).val with
    | none => dsimp only; omega
    | some C =>
      dsimp only
      by_cases hInt : (Comp.emit .arrayRead (H.isInternal C)).val = true
      · simp only [Comp.bind_val', hInt, ↓reduceIte]
        by_cases hw : (Comp.realLe lk.weight (H.c0 * H.height C)).val = true
        · simp only [hw, ↓reduceIte]
          by_cases h1 : H.depth C + 1 ≤ H.depth (H.leaf lk.x)
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : H.depth C + 1 ≤ H.depth (H.leaf lk.y)
            · simp only [h2, ↓reduceDIte, Comp.bind_val']
              by_cases hne : (Comp.emit .wordCmp (decide ((idx.queryLA (H.leaf lk.x) (H.depth C + 1) h1).val ≠
                  (idx.queryLA (H.leaf lk.y) (H.depth C + 1) h2).val))).val = true
              · simp only [hne, ↓reduceIte, Comp.bind_val', Comp.emit_val, List.length_cons]; omega
              · simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [h2, ↓reduceDIte]; omega
          · simp only [h1, ↓reduceDIte]; omega
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [Comp.bind_val', hInt, Bool.false_eq_true, ↓reduceIte]; omega

private theorem classifyLinks_cost_le {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (idx : TreeQueryIndex H.toForest) (ls : List (PhysLink D)) :
    (classifyLinks H idx ls).cost ≤ 55 * treeQueryOverhead * ls.length := by
  induction ls with
  | nil => simp [classifyLinks]
  | cons lk rest ih =>
    unfold classifyLinks; simp only [H.linkBoundHeight_eq, Comp.bind_cost', List.length_cons]
    have hq := idx.queryLCA_cost_le (H.leaf lk.x) (H.leaf lk.y)
    cases (idx.queryLCA (H.leaf lk.x) (H.leaf lk.y)).val with
    | none => dsimp only; nlinarith [treeQueryOverhead_pos]
    | some C =>
      dsimp only; simp only [Comp.bind_cost', Comp.emit_cost]
      by_cases hInt : (Comp.emit .arrayRead (H.isInternal C)).val = true
      · simp only [hInt, ↓reduceIte, Comp.bind_cost', Comp.realLe_cost]
        by_cases hw : (Comp.realLe lk.weight (H.c0 * H.height C)).val = true
        · simp only [hw, ↓reduceIte]
          by_cases h1 : H.depth C + 1 ≤ H.depth (H.leaf lk.x)
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : H.depth C + 1 ≤ H.depth (H.leaf lk.y)
            · simp only [h2, ↓reduceDIte, Comp.bind_cost', Comp.emit_cost]
              have hla1 := idx.queryLA_cost_le (H.leaf lk.x) (H.depth C + 1) h1
              have hla2 := idx.queryLA_cost_le (H.leaf lk.y) (H.depth C + 1) h2
              by_cases hne : (Comp.emit .wordCmp (decide ((idx.queryLA (H.leaf lk.x) (H.depth C + 1) h1).val ≠
                  (idx.queryLA (H.leaf lk.y) (H.depth C + 1) h2).val))).val = true
              · simp only [hne, ↓reduceIte, Comp.bind_cost', Comp.emit_cost]; nlinarith [treeQueryOverhead_pos]
              · simp only [hne, Bool.false_eq_true, ↓reduceIte]; nlinarith [treeQueryOverhead_pos]
            · simp only [h2, ↓reduceDIte]; nlinarith [treeQueryOverhead_pos]
          · simp only [h1, ↓reduceDIte]; nlinarith [treeQueryOverhead_pos]
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]; nlinarith [treeQueryOverhead_pos]
      · simp only [hInt, Bool.false_eq_true, ↓reduceIte]; nlinarith [treeQueryOverhead_pos]

private theorem classifyLinks_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (idx : TreeQueryIndex H.toForest)
    (ls : List (PhysLink D)) :
    (∀ r ∈ (classifyLinks H idx ls).val,
      r.lk ∈ ls ∧
      H.isInternal r.lca = true ∧
      r.lk.weight ≤ H.c0 * H.height r.lca ∧
      H.toForest.lca (H.leaf r.lk.x) (H.leaf r.lk.y) = some r.lca ∧
      H.parent r.c1 = some r.lca ∧ H.parent r.c2 = some r.lca ∧ r.c1 ≠ r.c2 ∧
      H.toForest.IsAncestor r.c1 (H.leaf r.lk.x) ∧
      H.toForest.IsAncestor r.c2 (H.leaf r.lk.y)) ∧
    (∀ (C c1 c2 : Fin H.K) (lk : PhysLink D),
      lk ∈ ls → H.isInternal C = true → lk.weight ≤ H.c0 * H.height C →
      H.parent c1 = some C → H.parent c2 = some C → c1 ≠ c2 →
      H.isAnc c1 (H.leaf lk.x) → H.isAnc c2 (H.leaf lk.y) →
      ⟨C, c1, c2, lk⟩ ∈ (classifyLinks H idx ls).val) := by
  induction ls with
  | nil => simp [classifyLinks]
  | cons lk rest ih =>
    have hstep_par : ∀ (C v : Fin H.K), H.isInternal C = true →
        H.toForest.IsAncestor C v → H.isInternal v = false →
        H.depth C + 1 ≤ H.depth v ∧
        H.parent (H.toForest.ancestorAt v (H.depth C + 1)) = some C := by
      intro C v hInt hanc hv_leaf
      have hne : C ≠ v := fun heq => by subst heq; rw [hInt] at hv_leaf; exact Bool.noConfusion hv_leaf
      have hlt : H.depth C < H.depth v := by
        have h1 := hanc.1; simp only [OrderedHierarchy.toForest_depth] at h1
        rcases lt_or_eq_of_le h1 with h | h
        · exact h
        · exfalso; apply hne
          have h2 := hanc.2; simp only [OrderedHierarchy.toForest_depth] at h2
          rw [h, H.toForest_ancestorAt_depth] at h2; exact h2.symm
      refine ⟨by omega, ?_⟩
      set c := H.toForest.ancestorAt v (H.depth C + 1)
      have hdc : H.depth c = H.depth C + 1 := H.toForest.depth_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega)
      cases hp : H.parent c with
      | none => have := H.depth_root c hp; omega
      | some p =>
        have hdp : H.depth p = H.depth C := by have := H.depth_child c p hp; omega
        have hp_eq : p = H.toForest.ancestorAt v (H.depth C) := by
          have := H.toForest.ancestorAt_parent hp (le_refl (H.depth p))
          rw [H.toForest_ancestorAt_depth] at this
          rw [← this, hdp, H.toForest.ancestorAt_ancestorAt (by omega) (by simp only [OrderedHierarchy.toForest_depth]; omega)]
        have ha2 := hanc.2; simp only [OrderedHierarchy.toForest_depth] at ha2
        rw [hp_eq, ha2]
    have hval_lca := idx.queryLCA_val (H.leaf lk.x) (H.leaf lk.y)
    constructor
    · intro r hr
      unfold classifyLinks at hr; simp only [H.linkBoundHeight_eq, Comp.bind_val', hval_lca] at hr
      cases hlca : H.toForest.lca (H.leaf lk.x) (H.leaf lk.y) with
      | none =>
        rw [hlca] at hr; dsimp only at hr; obtain ⟨hm, hrest⟩ := ih.1 r hr
        exact ⟨List.mem_cons_of_mem _ hm, hrest⟩
      | some C =>
        rw [hlca] at hr; dsimp only at hr
        by_cases hInt : H.isInternal C = true
        · simp only [Comp.bind_val', Comp.emit_val, hInt, ↓reduceIte] at hr
          by_cases hw : lk.weight ≤ H.c0 * H.height C
          · have hleT : (Comp.realLe lk.weight (H.c0 * H.height C)).val = true := by simp [Comp.realLe, hw]
            rw [hleT] at hr; simp only [↓reduceIte] at hr
            have hancs := H.toForest.lca_is_common_ancestor hlca
            have ⟨h1, hp1⟩ := hstep_par C (H.leaf lk.x) hInt hancs.1 (H.leaf_not_internal lk.x)
            have ⟨h2, hp2⟩ := hstep_par C (H.leaf lk.y) hInt hancs.2 (H.leaf_not_internal lk.y)
            simp only [h1, h2, ↓reduceDIte, Comp.bind_val', Comp.emit_val] at hr
            have hq1 := idx.queryLA_val (H.leaf lk.x) (H.depth C + 1) h1
            have hq2 := idx.queryLA_val (H.leaf lk.y) (H.depth C + 1) h2
            rw [hq1, hq2] at hr
            by_cases hne : H.toForest.ancestorAt (H.leaf lk.x) (H.depth C + 1) ≠
                H.toForest.ancestorAt (H.leaf lk.y) (H.depth C + 1)
            · simp only [decide_eq_true hne, ↓reduceIte, Comp.bind_val', Comp.emit_val] at hr
              rcases List.mem_cons.mp hr with rfl | htl
              · exact ⟨List.mem_cons_self .., hInt, hw, hlca, hp1, hp2, hne,
                  H.toForest.isAncestor_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; exact h1),
                  H.toForest.isAncestor_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; exact h2)⟩
              · obtain ⟨hm, hrest⟩ := ih.1 r htl; exact ⟨List.mem_cons_of_mem _ hm, hrest⟩
            · simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hr
              obtain ⟨hm, hrest⟩ := ih.1 r hr; exact ⟨List.mem_cons_of_mem _ hm, hrest⟩
          · have hleF : (Comp.realLe lk.weight (H.c0 * H.height C)).val = false := by simp [Comp.realLe, hw]
            rw [hleF] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
            obtain ⟨hm, hrest⟩ := ih.1 r hr; exact ⟨List.mem_cons_of_mem _ hm, hrest⟩
        · have hIntF : H.isInternal C = false := Bool.eq_false_iff.mpr hInt
          simp only [Comp.bind_val', Comp.emit_val, hIntF, Bool.false_eq_true, ↓reduceIte] at hr
          obtain ⟨hm, hrest⟩ := ih.1 r hr; exact ⟨List.mem_cons_of_mem _ hm, hrest⟩
    · intro C c1 c2 lk' hmem hInt hw hp1 hp2 hne ha1 ha2
      unfold classifyLinks; simp only [H.linkBoundHeight_eq, Comp.bind_val', hval_lca]
      have hmem_tail : ∀ _ : ⟨C, c1, c2, lk'⟩ ∈ (classifyLinks H idx rest).val,
          ⟨C, c1, c2, lk'⟩ ∈
            (match H.toForest.lca (H.leaf lk.x) (H.leaf lk.y) with
             | none => classifyLinks H idx rest
             | some C0 =>
               Comp.bind (Comp.emit .arrayRead (H.isInternal C0)) fun isInt =>
                 if isInt then
                   Comp.bind (Comp.realLe lk.weight (H.c0 * H.height C0)) fun wOk =>
                     if wOk then
                       if h1 : H.depth C0 + 1 ≤ H.depth (H.leaf lk.x) then
                         if h2 : H.depth C0 + 1 ≤ H.depth (H.leaf lk.y) then
                           Comp.bind (idx.queryLA (H.leaf lk.x) (H.depth C0 + 1) h1) fun c1' =>
                           Comp.bind (idx.queryLA (H.leaf lk.y) (H.depth C0 + 1) h2) fun c2' =>
                           Comp.bind (Comp.emit .wordCmp (decide (c1' ≠ c2'))) fun neq =>
                             if neq then
                               Comp.bind (classifyLinks H idx rest) fun tail =>
                                 Comp.emit .arrayWrite (⟨C0, c1', c2', lk⟩ :: tail)
                             else classifyLinks H idx rest
                         else classifyLinks H idx rest
                       else classifyLinks H idx rest
                     else classifyLinks H idx rest
                 else classifyLinks H idx rest).val := by
        intro htl
        cases H.toForest.lca (H.leaf lk.x) (H.leaf lk.y) with
        | none => exact htl
        | some C0 =>
          dsimp only; simp only [Comp.bind_val', Comp.emit_val]
          by_cases hI0 : H.isInternal C0 = true
          · simp only [hI0, ↓reduceIte, Comp.bind_val']
            by_cases hw0 : (Comp.realLe lk.weight (H.c0 * H.height C0)).val = true
            · simp only [hw0, ↓reduceIte]
              by_cases h1 : H.depth C0 + 1 ≤ H.depth (H.leaf lk.x)
              · simp only [h1, ↓reduceDIte]
                by_cases h2 : H.depth C0 + 1 ≤ H.depth (H.leaf lk.y)
                · simp only [h2, ↓reduceDIte, Comp.bind_val', Comp.emit_val]
                  by_cases hne0 : (idx.queryLA (H.leaf lk.x) (H.depth C0 + 1) h1).val ≠
                      (idx.queryLA (H.leaf lk.y) (H.depth C0 + 1) h2).val
                  · simp only [decide_eq_true hne0, ↓reduceIte, Comp.bind_val', Comp.emit_val]
                    exact List.mem_cons_of_mem _ htl
                  · simp only [decide_eq_false hne0, Bool.false_eq_true, ↓reduceIte]; exact htl
                · simp only [h2, ↓reduceDIte]; exact htl
              · simp only [h1, ↓reduceDIte]; exact htl
            · simp only [hw0, Bool.false_eq_true, ↓reduceIte]; exact htl
          · simp only [hI0, Bool.false_eq_true, ↓reduceIte]; exact htl
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hf1 := (H.isAnc_iff_forest hex _ _).mp ha1
        have hf2 := (H.isAnc_iff_forest hex _ _).mp ha2
        have hCx := H.toForest.isAncestor_trans (H.toForest.isAncestor_parent hp1) hf1
        have hCy := H.toForest.isAncestor_trans (H.toForest.isAncestor_parent hp2) hf2
        have hlca_eq : H.toForest.lca (H.leaf lk'.x) (H.leaf lk'.y) = some C := by
          apply H.toForest.lca_unique hCx hCy
          intro a hax hay
          by_contra hgt; push Not at hgt
          simp only [OrderedHierarchy.toForest_depth] at hgt
          have hd1 : H.depth c1 = H.depth C + 1 := H.depth_child c1 C hp1
          have hd2 : H.depth c2 = H.depth C + 1 := H.depth_child c2 C hp2
          have ha_d : H.depth C + 1 ≤ H.depth a := by omega
          have hax2 := hax.2; simp only [OrderedHierarchy.toForest_depth] at hax2
          have hay2 := hay.2; simp only [OrderedHierarchy.toForest_depth] at hay2
          have hf12 := hf1.2; simp only [OrderedHierarchy.toForest_depth] at hf12
          have hf22 := hf2.2; simp only [OrderedHierarchy.toForest_depth] at hf22
          have heq1 : H.toForest.ancestorAt a (H.depth C + 1) = c1 := by
            rw [← hax2, H.toForest.ancestorAt_ancestorAt ha_d hax.1, ← hd1, hf12]
          have heq2 : H.toForest.ancestorAt a (H.depth C + 1) = c2 := by
            rw [← hay2, H.toForest.ancestorAt_ancestorAt ha_d hay.1, ← hd2, hf22]
          exact hne (heq1.symm.trans heq2)
        rw [hlca_eq]; dsimp only
        have hleT : (Comp.realLe lk'.weight (H.c0 * H.height C)).val = true := by simp [Comp.realLe, hw]
        have h1 : H.depth C + 1 ≤ H.depth (H.leaf lk'.x) := by
          have hf11 := hf1.1; simp only [OrderedHierarchy.toForest_depth] at hf11
          have := H.depth_child c1 C hp1; omega
        have h2 : H.depth C + 1 ≤ H.depth (H.leaf lk'.y) := by
          have hf21 := hf2.1; simp only [OrderedHierarchy.toForest_depth] at hf21
          have := H.depth_child c2 C hp2; omega
        have hc1_eq : H.toForest.ancestorAt (H.leaf lk'.x) (H.depth C + 1) = c1 := by
          rw [← H.depth_child c1 C hp1]; exact hf1.2
        have hc2_eq : H.toForest.ancestorAt (H.leaf lk'.y) (H.depth C + 1) = c2 := by
          rw [← H.depth_child c2 C hp2]; exact hf2.2
        simp only [Comp.bind_val', Comp.emit_val, hInt, ↓reduceIte, hleT, h1, h2, ↓reduceDIte]
        have hq1 := idx.queryLA_val (H.leaf lk'.x) (H.depth C + 1) h1
        have hq2 := idx.queryLA_val (H.leaf lk'.y) (H.depth C + 1) h2
        rw [hq1, hq2]
        simp only [hc1_eq, hc2_eq, decide_eq_true hne, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        exact List.mem_cons_self ..
      · exact hmem_tail (ih.2 C c1 c2 lk' hrest hInt hw hp1 hp2 hne ha1 ha2)

/-- Group a list into buckets indexed by `Fin k`, costing `O(k + xs.length)` ops. -/
private def bucketize {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) :
    Comp (Fin k → List α) :=
  Comp.bind (Comp.emitN .arrayWrite k (fun _ : Fin k => ([] : List α))) fun b0 =>
    Comp.foldlM (fun bkts x =>
      Comp.emitN .arrayWrite 2 (Function.update bkts (key x) (x :: bkts (key x)))) b0 xs

private theorem bucketize_cost_le {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) :
    (bucketize k key xs).cost ≤ k + 7 * xs.length + 1 := by
  unfold bucketize; simp only [Comp.bind_cost', Comp.emitN_cost, Comp.emitN_val]
  have h := Comp.foldlM_cost_le
    (fun (bkts : Fin k → List α) (x : α) =>
      Comp.emitN .arrayWrite 2 (Function.update bkts (key x) (x :: bkts (key x))))
    2 (fun _ _ => le_refl 2) (fun _ => []) xs
  omega

private theorem bucketize_mem {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) :
    ∀ j x, x ∈ (bucketize k key xs).val j ↔ x ∈ xs ∧ key x = j := by
  have hgen : ∀ (b : Fin k → List α) (ls : List α) (j : Fin k) (x : α),
      x ∈ (Comp.foldlM (fun bkts y =>
        Comp.emitN .arrayWrite 2 (Function.update bkts (key y) (y :: bkts (key y)))) b ls).val j ↔
      x ∈ b j ∨ (x ∈ ls ∧ key x = j) := by
    intro b ls
    induction ls generalizing b with
    | nil => intro j x; simp [Comp.foldlM]
    | cons y rest ih =>
      intro j x; simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.emitN_val]; rw [ih]
      by_cases hyj : key y = j
      · rw [hyj, Function.update_self]; simp only [List.mem_cons]
        constructor
        · rintro ((rfl | hb) | ⟨hr, hkx⟩)
          · exact Or.inr ⟨Or.inl rfl, hyj⟩
          · exact Or.inl hb
          · exact Or.inr ⟨Or.inr hr, hkx⟩
        · rintro (hb | ⟨rfl | hr, hkx⟩)
          · exact Or.inl (Or.inr hb)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hr, hkx⟩
      · rw [Function.update_of_ne (Ne.symm hyj)]; simp only [List.mem_cons]
        constructor
        · rintro (hb | ⟨hr, hkx⟩)
          · exact Or.inl hb
          · exact Or.inr ⟨Or.inr hr, hkx⟩
        · rintro (hb | ⟨rfl | hr, hkx⟩)
          · exact Or.inl hb
          · exact absurd hkx hyj
          · exact Or.inr ⟨hr, hkx⟩
  intro j x; unfold bucketize; simp only [Comp.bind_val', Comp.emitN_val]; rw [hgen]; simp

private theorem bucketize_sum_len {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) :
    (∑ j : Fin k, ((bucketize k key xs).val j).length) = xs.length := by
  have hgen : ∀ (b : Fin k → List α) (ls : List α),
      (∑ j : Fin k, ((Comp.foldlM (fun bkts y =>
        Comp.emitN .arrayWrite 2 (Function.update bkts (key y) (y :: bkts (key y)))) b ls).val j).length) =
      (∑ j : Fin k, (b j).length) + ls.length := by
    intro b ls
    induction ls generalizing b with
    | nil => simp [Comp.foldlM]
    | cons y rest ih =>
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.emitN_val, List.length_cons]; rw [ih]
      have hupd : (∑ j : Fin k, (Function.update b (key y) (y :: b (key y)) j).length) =
          (∑ j : Fin k, (b j).length) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (key y)),
            ← Finset.add_sum_erase _ (fun j => (b j).length) (Finset.mem_univ (key y))]
        simp only [Function.update_self, List.length_cons]
        have hcongr : ∑ j ∈ Finset.univ.erase (key y),
            (Function.update b (key y) (y :: b (key y)) j).length =
            ∑ j ∈ Finset.univ.erase (key y), (b j).length :=
          Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hcongr]; omega
      omega
  unfold bucketize; simp only [Comp.bind_val', Comp.emitN_val]; rw [hgen]; simp

private theorem bucketize_nodup {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α)
    (hnd : xs.Nodup) : ∀ j, ((bucketize k key xs).val j).Nodup := by
  have hgen : ∀ (b : Fin k → List α) (ls : List α),
      ls.Nodup → (∀ j, (b j).Nodup) → (∀ j x, x ∈ b j → x ∉ ls) →
      ∀ j, ((Comp.foldlM (fun bkts y =>
        Comp.emitN .arrayWrite 2 (Function.update bkts (key y) (y :: bkts (key y)))) b ls).val j).Nodup := by
    intro b ls
    induction ls generalizing b with
    | nil => intro _ hb _ j; simpa only [SSSP.Primitives.Fold.nil_val] using hb j
    | cons y rest ih =>
      intro hnd hb hdisj j
      obtain ⟨hy_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.emitN_val]
      apply ih _ hrest_nd
      · intro m
        by_cases hmy : m = key y
        · subst hmy; rw [Function.update_self, List.nodup_cons]
          exact ⟨fun hmem => hdisj _ y hmem (List.mem_cons_self ..), hb _⟩
        · rw [Function.update_of_ne hmy]; exact hb m
      · intro m x hx hxr
        by_cases hmy : m = key y
        · subst hmy; rw [Function.update_self, List.mem_cons] at hx
          rcases hx with rfl | hxb
          · exact hy_not hxr
          · exact hdisj _ x hxb (List.mem_cons_of_mem _ hxr)
        · rw [Function.update_of_ne hmy] at hx
          exact hdisj m x hx (List.mem_cons_of_mem _ hxr)
  unfold bucketize; simp only [Comp.bind_val', Comp.emitN_val]
  exact hgen _ xs hnd (fun _ => List.nodup_nil) (fun _ _ h => absurd h List.not_mem_nil)

/-- Build child lists for every node of `H` in `O(K)` ops. -/
private def buildChildren {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) : Comp (Fin H.K → List (Fin H.K)) :=
  Comp.bind (Comp.emitN .arrayWrite H.K (fun _ : Fin H.K => ([] : List (Fin H.K)))) fun b0 =>
    Comp.foldlM (fun bkts c =>
      match H.parent c with
      | none => Comp.emit .branch bkts
      | some p => Comp.emitN .arrayWrite 2 (Function.update bkts p (c :: bkts p)))
      b0 (List.finRange H.K)

private theorem buildChildren_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) :
    let ch := (buildChildren H).val
    (∀ p c, c ∈ ch p ↔ H.parent c = some p) ∧
    (∀ p, (ch p).Nodup) ∧
    (buildChildren H).cost ≤ 8 * H.K + 1 := by
  have hgen : ∀ (b : Fin H.K → List (Fin H.K)) (ls : List (Fin H.K)),
      ls.Nodup → (∀ p, (b p).Nodup) → (∀ p c, c ∈ b p → c ∉ ls) →
      let res := Comp.foldlM (fun bkts c =>
        match H.parent c with
        | none => Comp.emit .branch bkts
        | some p => Comp.emitN .arrayWrite 2 (Function.update bkts p (c :: bkts p))) b ls
      (∀ p c, c ∈ res.val p ↔ c ∈ b p ∨ (c ∈ ls ∧ H.parent c = some p)) ∧
      (∀ p, (res.val p).Nodup) ∧
      res.cost ≤ 7 * ls.length + 1 := by
    intro b ls
    induction ls generalizing b with
    | nil => intro _ hb _; refine ⟨fun p c => by simp [Comp.foldlM], by simpa only [SSSP.Primitives.Fold.nil_val] using hb, by simp [Comp.foldlM]⟩
    | cons x rest ih =>
      intro hnd hb hdisj
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      cases hpx : H.parent x with
      | none =>
        have hrec := ih b hrest_nd hb (fun p c hc hcr => hdisj p c hc (List.mem_cons_of_mem _ hcr))
        simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', hpx, Comp.emit_val, Comp.emit_cost, List.length_cons]
        refine ⟨?_, hrec.2.1, by have := hrec.2.2; omega⟩
        intro p c; rw [hrec.1]
        simp only [List.mem_cons]
        constructor
        · rintro (h | ⟨hr, hp⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr hr, hp⟩
        · rintro (h | ⟨rfl | hr, hp⟩)
          · exact Or.inl h
          · rw [hpx] at hp; cases hp
          · exact Or.inr ⟨hr, hp⟩
      | some p0 =>
        set b' := Function.update b p0 (x :: b p0)
        have hb' : ∀ p, (b' p).Nodup := by
          intro p; by_cases hp : p = p0
          · subst hp; simp only [b', Function.update_self, List.nodup_cons]
            exact ⟨fun hm => hdisj p x hm (List.mem_cons_self ..), hb p⟩
          · simp only [b', Function.update_of_ne hp]; exact hb p
        have hdisj' : ∀ p c, c ∈ b' p → c ∉ rest := by
          intro p c hc hcr; by_cases hp : p = p0
          · subst hp; simp only [b', Function.update_self, List.mem_cons] at hc
            rcases hc with rfl | hcb
            · exact hx_not hcr
            · exact hdisj p c hcb (List.mem_cons_of_mem _ hcr)
          · simp only [b', Function.update_of_ne hp] at hc
            exact hdisj p c hc (List.mem_cons_of_mem _ hcr)
        have hrec := ih b' hrest_nd hb' hdisj'
        simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', hpx, Comp.emitN_val, Comp.emitN_cost, List.length_cons]
        refine ⟨?_, hrec.2.1, by have h := hrec.2.2; dsimp only [b'] at h; omega⟩
        intro p c; rw [hrec.1]
        simp only [List.mem_cons]
        by_cases hp : p = p0
        · subst hp; simp only [b', Function.update_self, List.mem_cons]
          constructor
          · rintro ((rfl | hcb) | ⟨hr, hpc⟩)
            · exact Or.inr ⟨Or.inl rfl, hpx⟩
            · exact Or.inl hcb
            · exact Or.inr ⟨Or.inr hr, hpc⟩
          · rintro (hcb | ⟨rfl | hr, hpc⟩)
            · exact Or.inl (Or.inr hcb)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hr, hpc⟩
        · simp only [b', Function.update_of_ne hp]
          constructor
          · rintro (hcb | ⟨hr, hpc⟩)
            · exact Or.inl hcb
            · exact Or.inr ⟨Or.inr hr, hpc⟩
          · rintro (hcb | ⟨rfl | hr, hpc⟩)
            · exact Or.inl hcb
            · rw [hpx] at hpc; exact absurd (Option.some.inj hpc).symm hp
            · exact Or.inr ⟨hr, hpc⟩
  have h := hgen (fun _ => []) (List.finRange H.K) (List.nodup_finRange H.K)
    (fun _ => List.nodup_nil) (fun _ _ h => absurd h List.not_mem_nil)
  unfold buildChildren; simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  refine ⟨fun p c => by rw [h.1]; simp [List.mem_finRange], h.2.1, ?_⟩
  have hlen : (List.finRange H.K).length = H.K := List.length_finRange
  have := h.2.2; omega

private def buildLocalIdxGo {m : ℕ} (a : Fin m → ℕ) (i : ℕ) :
    List (Fin m) → Comp (Fin m → ℕ)
  | [] => Comp.pure a
  | c :: rest =>
    Comp.bind (Comp.emit .arrayWrite (Function.update a c i)) fun a' =>
      buildLocalIdxGo a' (i + 1) rest

/-- Given pairwise-disjoint lists `groups : Fin k → List (Fin m)`, assign each element its
index within its own list in `O(m + ∑ |groups j|)` ops. -/
private def buildGroupLocalIdx {k m : ℕ} (groups : Fin k → List (Fin m)) :
    Comp (Fin m → ℕ) :=
  Comp.bind (Comp.emitN .arrayWrite m (fun _ : Fin m => 0)) fun arr0 =>
    Comp.foldlM (fun arr u => buildLocalIdxGo arr 0 (groups u)) arr0 (List.finRange k)

private theorem buildLocalIdxGo_spec {m : ℕ} (a : Fin m → ℕ) (i : ℕ) (ls : List (Fin m))
    (hnd : ls.Nodup) :
    (∀ (j : ℕ) (hj : j < ls.length), (buildLocalIdxGo a i ls).val ls[j] = i + j) ∧
    (∀ x, x ∉ ls → (buildLocalIdxGo a i ls).val x = a x) ∧
    (buildLocalIdxGo a i ls).cost = ls.length := by
  induction ls generalizing a i with
  | nil => simp [buildLocalIdxGo]
  | cons c rest ih =>
    obtain ⟨hc_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hrec := ih (Function.update a c i) (i + 1) hrest_nd
    unfold buildLocalIdxGo
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.length_cons]
    refine ⟨?_, ?_, by omega⟩
    · intro j hj
      cases j with
      | zero => simp only [List.getElem_cons_zero, add_zero]; rw [hrec.2.1 c hc_not, Function.update_self]
      | succ j => simp only [List.getElem_cons_succ]; rw [hrec.1 j (by omega)]; omega
    · intro x hx
      have hxc : x ≠ c := fun h => hx (h ▸ List.mem_cons_self ..)
      have hxr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
      rw [hrec.2.1 x hxr, Function.update_of_ne hxc]

private theorem buildGroupLocalIdx_spec {k m : ℕ} (groups : Fin k → List (Fin m))
    (hnd : ∀ p, (groups p).Nodup)
    (hdisj : ∀ p1 p2 c, p1 ≠ p2 → c ∈ groups p1 → c ∉ groups p2) :
    let idx := (buildGroupLocalIdx groups).val
    (∀ (p : Fin k) (j : ℕ) (hj : j < (groups p).length), idx (groups p)[j] = j) ∧
    (buildGroupLocalIdx groups).cost = m + (∑ p : Fin k, (groups p).length) + 5*k + 1 := by
  have hgen : ∀ (a : Fin m → ℕ) (ps : List (Fin k)), ps.Nodup →
      let res := Comp.foldlM (fun arr u => buildLocalIdxGo arr 0 (groups u)) a ps
      (∀ p ∈ ps, ∀ (j : ℕ) (hj : j < (groups p).length), res.val (groups p)[j] = j) ∧
      (∀ p, p ∉ ps → ∀ c ∈ groups p, res.val c = a c) ∧
      res.cost = (ps.map fun p => (groups p).length).sum + 5*ps.length + 1 := by
    intro a ps
    induction ps generalizing a with
    | nil => intro _; simp [Comp.foldlM]
    | cons p0 rest ih =>
      intro hndp
      obtain ⟨hp0_not, hrest_nd⟩ := List.nodup_cons.mp hndp
      have hgo := buildLocalIdxGo_spec a 0 (groups p0) (hnd p0)
      have hrec := ih (buildLocalIdxGo a 0 (groups p0)).val hrest_nd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨?_, ?_, by omega⟩
      · intro p hp j hj
        rcases List.mem_cons.mp hp with rfl | hpr
        · rw [hrec.2.1 p hp0_not (groups p)[j] (List.getElem_mem hj)]; simpa using hgo.1 j hj
        · exact hrec.1 p hpr j hj
      · intro p hp c hc
        have hpp0 : p ≠ p0 := fun h => hp (h ▸ List.mem_cons_self ..)
        have hpr : p ∉ rest := fun h => hp (List.mem_cons_of_mem _ h)
        rw [hrec.2.1 p hpr c hc]; exact hgo.2.1 c (hdisj p p0 c hpp0 hc)
  have h := hgen (fun _ => 0) (List.finRange k) (List.nodup_finRange k)
  unfold buildGroupLocalIdx; simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  refine ⟨fun p j hj => h.1 p (List.mem_finRange p) j hj, ?_⟩
  rw [h.2.2, ← Fin.sum_univ_def,List.length_finRange]
  omega

/-- Build an undirected adjacency graph and edge-witness map on `Fin d` from indexed edge records. -/
private def buildUndirGraph {α : Type} (d : ℕ) (end1 end2 : α → ℕ) (recs : List α) :
    Comp ((Fin d → List (Fin d)) × (Fin d → Fin d → Option α)) :=
  Comp.bind (Comp.emitN .arrayWrite d ((fun _ : Fin d => ([] : List (Fin d))),
      (fun _ _ : Fin d => (none : Option α)))) fun init =>
    Comp.foldlM (fun st r =>
      let i1 := end1 r
      let i2 := end2 r
      if h1 : i1 < d then
        if h2 : i2 < d then
          let u : Fin d := ⟨i1, h1⟩
          let v : Fin d := ⟨i2, h2⟩
          let adj1 := Function.update st.1 u (v :: st.1 u)
          let adj2 := Function.update adj1 v (u :: adj1 v)
          let wit1 := Function.update st.2 u (Function.update (st.2 u) v (some r))
          let wit2 := Function.update wit1 v (Function.update (wit1 v) u (some r))
          Comp.emitN .arrayWrite 6 (adj2, wit2)
        else Comp.emit .branch st
      else Comp.emit .branch st) init recs

private theorem buildUndirGraph_spec {α : Type} (d : ℕ) (end1 end2 : α → ℕ) (recs : List α) :
    let res := (buildUndirGraph d end1 end2 recs).val
    (∑ u : Fin d, (res.1 u).length) ≤ 2 * recs.length ∧
    (∀ (u v : Fin d), v ∈ res.1 u →
      ∃ r ∈ recs, res.2 u v = some r ∧
        ((end1 r = u.val ∧ end2 r = v.val) ∨ (end2 r = u.val ∧ end1 r = v.val))) ∧
    (∀ r ∈ recs, ∀ (h1 : end1 r < d) (h2 : end2 r < d),
      ⟨end2 r, h2⟩ ∈ res.1 ⟨end1 r, h1⟩ ∧ ⟨end1 r, h1⟩ ∈ res.1 ⟨end2 r, h2⟩) ∧
    (buildUndirGraph d end1 end2 recs).cost ≤ d + 11 * recs.length + 1 := by
  let step : ((Fin d → List (Fin d)) × (Fin d → Fin d → Option α)) → α →
      Comp ((Fin d → List (Fin d)) × (Fin d → Fin d → Option α)) := fun st r =>
    let i1 := end1 r; let i2 := end2 r
    if h1 : i1 < d then
      if h2 : i2 < d then
        let u : Fin d := ⟨i1, h1⟩; let v : Fin d := ⟨i2, h2⟩
        let adj1 := Function.update st.1 u (v :: st.1 u)
        let adj2 := Function.update adj1 v (u :: adj1 v)
        let wit1 := Function.update st.2 u (Function.update (st.2 u) v (some r))
        let wit2 := Function.update wit1 v (Function.update (wit1 v) u (some r))
        Comp.emitN .arrayWrite 6 (adj2, wit2)
      else Comp.emit .branch st
    else Comp.emit .branch st
  have hgen : ∀ (st : (Fin d → List (Fin d)) × (Fin d → Fin d → Option α)) (ls : List α),
      (∀ u v, v ∈ st.1 u → ∃ r ∈ recs, st.2 u v = some r ∧
        ((end1 r = u.val ∧ end2 r = v.val) ∨ (end2 r = u.val ∧ end1 r = v.val))) →
      (∀ r ∈ ls, r ∈ recs) →
      let out := (Comp.foldlM step st ls).val
      (∑ u : Fin d, (out.1 u).length) ≤ (∑ u : Fin d, (st.1 u).length) + 2 * ls.length ∧
      (∀ u v, v ∈ st.1 u → v ∈ out.1 u) ∧
      (∀ u v, v ∈ out.1 u → ∃ r ∈ recs, out.2 u v = some r ∧
        ((end1 r = u.val ∧ end2 r = v.val) ∨ (end2 r = u.val ∧ end1 r = v.val))) ∧
      (∀ r ∈ ls, ∀ (h1 : end1 r < d) (h2 : end2 r < d),
        ⟨end2 r, h2⟩ ∈ out.1 ⟨end1 r, h1⟩ ∧ ⟨end1 r, h1⟩ ∈ out.1 ⟨end2 r, h2⟩) := by
    intro st ls
    induction ls generalizing st with
    | nil =>
      intro hinv _
      simp only [SSSP.Primitives.Fold.nil_val]
      refine ⟨by simp [Comp.foldlM], fun _ _ h => h, hinv, fun _ h => absurd h List.not_mem_nil⟩
    | cons r rest ih =>
      intro hinv hsub
      have hr_mem : r ∈ recs := hsub r (List.mem_cons_self ..)
      have hrest_sub : ∀ r' ∈ rest, r' ∈ recs := fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr')
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', List.length_cons]
      by_cases h1 : end1 r < d
      · by_cases h2 : end2 r < d
        · set u : Fin d := ⟨end1 r, h1⟩
          set v : Fin d := ⟨end2 r, h2⟩
          set adj1 := Function.update st.1 u (v :: st.1 u)
          set adj2 := Function.update adj1 v (u :: adj1 v)
          set wit1 := Function.update st.2 u (Function.update (st.2 u) v (some r))
          set wit2 := Function.update wit1 v (Function.update (wit1 v) u (some r))
          have hstep_val : (step st r).val = (adj2, wit2) := by
            simp [step, h1, h2, u, v, adj1, adj2, wit1, wit2]
          rw [hstep_val]
          have hsum_upd : ∀ (f : Fin d → List (Fin d)) (a b : Fin d),
              (∑ x : Fin d, (Function.update f a (b :: f a) x).length) =
              (∑ x : Fin d, (f x).length) + 1 := by
            intro f a b
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ (fun x => (f x).length) (Finset.mem_univ a)]
            simp only [Function.update_self, List.length_cons]
            have hc : ∑ x ∈ Finset.univ.erase a, (Function.update f a (b :: f a) x).length =
                ∑ x ∈ Finset.univ.erase a, (f x).length :=
              Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
            rw [hc]; omega
          have hsum2 : (∑ x : Fin d, (adj2 x).length) = (∑ x : Fin d, (st.1 x).length) + 2 := by
            dsimp only [adj2, adj1]; rw [hsum_upd, hsum_upd]
          have hmono : ∀ a b, b ∈ st.1 a → b ∈ adj2 a := by
            intro a b hab
            have h1' : b ∈ adj1 a := by
              dsimp only [adj1]; by_cases h : a = u
              · subst h; simp [hab]
              · rw [Function.update_of_ne h]; exact hab
            dsimp only [adj2]; by_cases h : a = v
            · subst h; simp [h1']
            · rw [Function.update_of_ne h]; exact h1'
          have huv : v ∈ adj2 u := by
            dsimp only [adj2, adj1]; by_cases h : u = v
            · rw [h]; simp
            · rw [Function.update_of_ne h, Function.update_self]; exact List.mem_cons_self ..
          have hvu : u ∈ adj2 v := by
            dsimp only [adj2]; rw [Function.update_self]; exact List.mem_cons_self ..
          have hinv' : ∀ a b, b ∈ adj2 a → ∃ r' ∈ recs, wit2 a b = some r' ∧
              ((end1 r' = a.val ∧ end2 r' = b.val) ∨ (end2 r' = a.val ∧ end1 r' = b.val)) := by
            intro a b hab
            by_cases h1ab : a = v ∧ b = u
            · rcases h1ab with ⟨rfl, rfl⟩
              exact ⟨r, hr_mem, by simp [wit2], Or.inr ⟨rfl, rfl⟩⟩
            · by_cases h2ab : a = u ∧ b = v
              · rcases h2ab with ⟨rfl, rfl⟩
                refine ⟨r, hr_mem, ?_, Or.inl ⟨rfl, rfl⟩⟩
                dsimp only [wit2, wit1]
                by_cases heq : u = v
                · rw [heq]; simp
                · rw [Function.update_of_ne heq, Function.update_self, Function.update_self]
              · have hab_old : b ∈ st.1 a := by
                  dsimp only [adj2] at hab
                  have hab1 : b ∈ adj1 a := by
                    by_cases hav : a = v
                    · subst hav; rw [Function.update_self, List.mem_cons] at hab
                      exact hab.resolve_left (fun hbu => h1ab ⟨rfl, hbu⟩)
                    · rwa [Function.update_of_ne hav] at hab
                  dsimp only [adj1] at hab1
                  by_cases hau : a = u
                  · subst hau; rw [Function.update_self, List.mem_cons] at hab1
                    exact hab1.resolve_left (fun hbv => h2ab ⟨rfl, hbv⟩)
                  · rwa [Function.update_of_ne hau] at hab1
                have hwit_eq : wit2 a b = st.2 a b := by
                  have h1w : wit1 a b = st.2 a b := by
                    dsimp only [wit1]; by_cases hau : a = u
                    · subst hau; rw [Function.update_self, Function.update_of_ne (fun h => h2ab ⟨rfl, h⟩)]
                    · rw [Function.update_of_ne hau]
                  dsimp only [wit2]; by_cases hav : a = v
                  · subst hav; rw [Function.update_self, Function.update_of_ne (fun h => h1ab ⟨rfl, h⟩), h1w]
                  · rw [Function.update_of_ne hav, h1w]
                rw [hwit_eq]; exact hinv a b hab_old
          have hrec := ih (adj2, wit2) hinv' hrest_sub
          have hrec1 := hrec.1; dsimp only at hrec1
          refine ⟨by omega, fun a b hab => hrec.2.1 a b (hmono a b hab), hrec.2.2.1, ?_⟩
          intro r' hr' h1' h2'
          rcases List.mem_cons.mp hr' with rfl | hrr
          · exact ⟨hrec.2.1 u v huv, hrec.2.1 v u hvu⟩
          · exact hrec.2.2.2 r' hrr h1' h2'
        · have hstep_val : (step st r).val = st := by simp [step, h1, h2]
          rw [hstep_val]; have hrec := ih st hinv hrest_sub
          refine ⟨by omega, hrec.2.1, hrec.2.2.1, ?_⟩
          intro r' hr' h1' h2'
          rcases List.mem_cons.mp hr' with rfl | hrr
          · exact absurd h2' h2
          · exact hrec.2.2.2 r' hrr h1' h2'
      · have hstep_val : (step st r).val = st := by simp [step, h1]
        rw [hstep_val]; have hrec := ih st hinv hrest_sub
        refine ⟨by omega, hrec.2.1, hrec.2.2.1, ?_⟩
        intro r' hr' h1' h2'
        rcases List.mem_cons.mp hr' with rfl | hrr
        · exact absurd h1' h1
        · exact hrec.2.2.2 r' hrr h1' h2'
  have hcost : (buildUndirGraph d end1 end2 recs).cost ≤ d + 11 * recs.length + 1 := by
    unfold buildUndirGraph; simp only [Comp.bind_cost', Comp.emitN_cost, Comp.emitN_val]
    have hfold := Comp.foldlM_cost_le step 6 (fun st r => by dsimp only [step]; split_ifs <;> simp)
      ((fun _ => []), (fun _ _ => none)) recs
    change d + (Comp.foldlM step ((fun _ => []), (fun _ _ => none)) recs).cost ≤ d + 11 * recs.length + 1
    omega
  have h := hgen ((fun _ => []), (fun _ _ => none)) recs (fun _ _ h => absurd h List.not_mem_nil)
    (fun _ h => h)
  have hval : (buildUndirGraph d end1 end2 recs).val = (Comp.foldlM step ((fun _ => []), (fun _ _ => none)) recs).val := rfl
  refine ⟨?_, hval ▸ h.2.2.1, hval ▸ h.2.2.2, hcost⟩
  have h0 : (∑ _u : Fin d, ([] : List (Fin d)).length) = 0 := by simp
  have h1 := h.1; dsimp only at h1; rw [hval]; omega

/-- Collect spanning-tree links from BFS parent pointers and edge witnesses. -/
private def collectTreeLinks {α β : Type} {d : ℕ}
    (par : Fin d → Option (Fin d)) (wit : Fin d → Fin d → Option α) (proj : α → β) :
    List (Fin d) → Comp (List β)
  | [] => Comp.pure []
  | v :: rest =>
    Comp.bind (collectTreeLinks par wit proj rest) fun tl =>
      match par v with
      | none => Comp.emit .branch tl
      | some p =>
        match wit p v with
        | none => Comp.emit .branch tl
        | some r => Comp.emitN .arrayRead 2 (proj r :: tl)

private theorem collectTreeLinks_cost_le {α β : Type} {d : ℕ}
    (par : Fin d → Option (Fin d)) (wit : Fin d → Fin d → Option α) (proj : α → β)
    (vs : List (Fin d)) :
    (collectTreeLinks par wit proj vs).cost ≤ 2 * vs.length := by
  induction vs with
  | nil => simp [collectTreeLinks]
  | cons v rest ih =>
    unfold collectTreeLinks; simp only [Comp.bind_cost', List.length_cons]
    cases par v with
    | none => dsimp only; simp only [Comp.emit_cost]; omega
    | some p =>
      dsimp only
      cases wit p v with
      | none => dsimp only; simp only [Comp.emit_cost]; omega
      | some _ => dsimp only; simp only [Comp.emitN_cost]; omega

private theorem collectTreeLinks_spec {α β : Type} {d : ℕ}
    (par : Fin d → Option (Fin d)) (wit : Fin d → Fin d → Option α) (proj : α → β)
    (hwit : ∀ v p, par v = some p → (wit p v).isSome) (vs : List (Fin d)) :
    (collectTreeLinks par wit proj vs).val.length = (vs.filter fun v => (par v).isSome).length ∧
    (∀ b, b ∈ (collectTreeLinks par wit proj vs).val ↔
      ∃ v ∈ vs, ∃ p r, par v = some p ∧ wit p v = some r ∧ proj r = b) := by
  induction vs with
  | nil => simp [collectTreeLinks]
  | cons v rest ih =>
    unfold collectTreeLinks; simp only [Comp.bind_val', List.filter_cons]
    cases hp : par v with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Comp.emit_val]
      refine ⟨ih.1, fun b => ?_⟩; rw [ih.2]
      constructor
      · rintro ⟨w, hw, p, r, hpw, hwr, hpb⟩; exact ⟨w, List.mem_cons_of_mem _ hw, p, r, hpw, hwr, hpb⟩
      · rintro ⟨w, hw, p, r, hpw, hwr, hpb⟩
        rcases List.mem_cons.mp hw with rfl | hwr'
        · rw [hp] at hpw; cases hpw
        · exact ⟨w, hwr', p, r, hpw, hwr, hpb⟩
    | some p =>
      obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp (hwit v p hp)
      simp only [Option.isSome_some, ↓reduceIte, hr0, Comp.emitN_val, List.length_cons]
      refine ⟨by omega, fun b => ?_⟩
      simp only [List.mem_cons, ih.2]
      constructor
      · rintro (rfl | ⟨w, hw, p', r', hpw, hwr, hpb⟩)
        · exact ⟨v, Or.inl rfl, p, r0, hp, hr0, rfl⟩
        · exact ⟨w, Or.inr hw, p', r', hpw, hwr, hpb⟩
      · rintro ⟨w, hw, p', r', hpw, hwr, hpb⟩
        rcases hw with rfl | hwr'
        · rw [hp] at hpw; cases Option.some.inj hpw; rw [hr0] at hwr; cases Option.some.inj hwr
          exact Or.inl hpb.symm
        · exact Or.inr ⟨w, hwr', p', r', hpw, hwr, hpb⟩

/-- Select a spanning tree of `deg(C) - 1` certified links at internal node `C`. -/
private def selectNodeTreeLinks {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (ch : Fin H.K → List (Fin H.K))
    (localIdx : Fin H.K → ℕ) (buckets : Fin H.K → List (LinkRec H))
    (C : Fin H.K) : Comp (List (PhysLink D)) :=
  if _hInt : H.isInternal C = true then
    let d := (ch C).length
    if hd : 0 < d then
      compBindWith (buildUndirGraph d (fun r => localIdx r.c1) (fun r => localIdx r.c2) (buckets C))
        fun qw hqw =>
        let G : Digraph :=
          { k := d
            l := 2 * (buckets C).length
            adj := qw.1
            adj_sum_len := by
              rw [hqw]; exact (buildUndirGraph_spec d (fun r => localIdx r.c1)
                (fun r => localIdx r.c2) (buckets C)).1 }
        Comp.bind (bfs G ⟨0, hd⟩) fun res =>
          collectTreeLinks res.parent qw.2 (·.lk) (List.finRange d)
    else Comp.pure []
  else Comp.pure []

private theorem selectNodeTreeLinks_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (ch : Fin H.K → List (Fin H.K))
    (hch_mem : ∀ p c, c ∈ ch p ↔ H.parent c = some p) (hch_nd : ∀ p, (ch p).Nodup)
    (localIdx : Fin H.K → ℕ)
    (hloc : ∀ (p : Fin H.K) (j : ℕ) (hj : j < (ch p).length), localIdx (ch p)[j] = j)
    (buckets : Fin H.K → List (LinkRec H))
    (hbkt_sound : ∀ C r, r ∈ buckets C →
      r.lca = C ∧ H.isInternal C = true ∧ r.lk.weight ≤ H.c0 * H.height C ∧
      H.toForest.lca (H.leaf r.lk.x) (H.leaf r.lk.y) = some C ∧
      H.parent r.c1 = some C ∧ H.parent r.c2 = some C ∧ r.c1 ≠ r.c2 ∧
      H.toForest.IsAncestor r.c1 (H.leaf r.lk.x) ∧
      H.toForest.IsAncestor r.c2 (H.leaf r.lk.y))
    (hbkt_comp : ∀ C c1 c2 lk, H.isInternal C = true → lk.weight ≤ H.c0 * H.height C →
      lk ∈ H.links → H.parent c1 = some C → H.parent c2 = some C → c1 ≠ c2 →
      H.isAnc c1 (H.leaf lk.x) → H.isAnc c2 (H.leaf lk.y) →
      ⟨C, c1, c2, lk⟩ ∈ buckets C)
    (C : Fin H.K) :
    let lks := (selectNodeTreeLinks H ch localIdx buckets C).val
    (H.isInternal C = false → lks = []) ∧
    (H.isInternal C = true →
      lks.length = (ch C).length - 1 ∧
      (∀ lk ∈ lks, lk.weight ≤ H.c0 * H.height C ∧
        H.toForest.lca (H.leaf lk.x) (H.leaf lk.y) = some C) ∧
      (∀ c1 c2 : Fin H.K, H.parent c1 = some C → H.parent c2 = some C →
        Relation.ReflTransGen
          (fun a b : Fin H.K =>
            H.parent a = some C ∧ H.parent b = some C ∧
            ∃ lk ∈ lks,
              (H.toForest.IsAncestor a (H.leaf lk.x) ∧ H.toForest.IsAncestor b (H.leaf lk.y)) ∨
              (H.toForest.IsAncestor b (H.leaf lk.x) ∧ H.toForest.IsAncestor a (H.leaf lk.y)))
          c1 c2)) ∧
    (selectNodeTreeLinks H ch localIdx buckets C).cost ≤
      16 * (ch C).length + 24 * (buckets C).length := by
  by_cases hInt : H.isInternal C = true
  · have hdeg2 : 2 ≤ (ch C).length := by
      have hc : (ch C).length = (Finset.univ.filter fun c : Fin H.K => H.parent c = some C).card := by
        rw [← List.toFinset_card_of_nodup (hch_nd C)]; congr 1; ext c; simp [hch_mem]
      rw [hc]; exact H.internal_deg_ge_two C hInt
    have hd : 0 < (ch C).length := by omega
    set d := (ch C).length
    set qw := (buildUndirGraph d (fun r => localIdx r.c1) (fun r => localIdx r.c2) (buckets C)).val
    have hqspec := buildUndirGraph_spec d (fun r => localIdx r.c1) (fun r => localIdx r.c2) (buckets C)
    set G : Digraph := ⟨d, 2 * (buckets C).length, qw.1, hqspec.1⟩
    have hbfs := bfs_correct G ⟨0, hd⟩
    have hbfs_cost := bfs_cost_le G ⟨0, hd⟩
    set res := (bfs G ⟨0, hd⟩).val
    have hloc_of_par : ∀ c, H.parent c = some C →
        ∃ (j : Fin d), (ch C)[j.val] = c ∧ localIdx c = j.val := by
      intro c hpc
      obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp ((hch_mem C c).mpr hpc)
      exact ⟨⟨j, hj⟩, hcj, by rw [← hcj]; exact hloc C j hj⟩
    have hall_reach : ∀ v : Fin d, G.Reachable ⟨0, hd⟩ v := by
      intro v
      set c0 := (ch C)[0]'hd
      set cv := (ch C)[v.val]'v.isLt
      have hp0 : H.parent c0 = some C := (hch_mem C c0).mp (List.getElem_mem hd)
      have hpv : H.parent cv = some C := (hch_mem C cv).mp (List.getElem_mem v.isLt)
      have hconn := H.children_connected C hInt c0 cv hp0 hpv
      have hstep : ∀ a b : Fin H.K,
          Relation.ReflTransGen
            (fun a b : Fin H.K => H.parent a = some C ∧ H.parent b = some C ∧
              ∃ lk ∈ H.links, lk.weight ≤ H.c0 * H.height C ∧
                ((H.isAnc a (H.leaf lk.x) ∧ H.isAnc b (H.leaf lk.y)) ∨
                 (H.isAnc b (H.leaf lk.x) ∧ H.isAnc a (H.leaf lk.y)))) a b →
          ∀ (ia ib : Fin d), (ch C)[ia.val] = a → (ch C)[ib.val] = b → G.Reachable ia ib := by
        intro a b hr
        induction hr with
        | refl =>
          intro ia ib ha hb
          have heq : ia = ib := by
            ext; have h1 := hloc C ia.val ia.isLt; have h2 := hloc C ib.val ib.isLt
            rw [ha] at h1; rw [hb] at h2; omega
          subst heq; exact G.reachable_refl ia
        | @tail mid b' _ hab ih =>
          intro ia ib ha hb
          obtain ⟨hpm, hpb, lk, hlk_mem, hlk_w, hdir⟩ := hab
          obtain ⟨im, him_eq, him_loc⟩ := hloc_of_par mid hpm
          have hreach_m := ih ia im ha him_eq
          by_cases hmb : mid = b'
          · have heq : im = ib := by
              ext; have h1 := hloc C ib.val ib.isLt; rw [hb, ← hmb] at h1; omega
            rw [← heq]; exact hreach_m
          · have hloc_b : localIdx b' = ib.val := by rw [← hb]; exact hloc C ib.val ib.isLt
            have hedge : ib ∈ G.adj im := by
              rcases hdir with ⟨hm1, hb1⟩ | ⟨hb1, hm1⟩
              · have hrec_mem := hbkt_comp C mid b' lk hInt hlk_w hlk_mem hpm hpb hmb hm1 hb1
                have hq := hqspec.2.2.1 _ hrec_mem (by dsimp only; omega) (by dsimp only; omega)
                have h1 : (⟨localIdx mid, by omega⟩ : Fin d) = im := by ext; exact him_loc
                have h2 : (⟨localIdx b', by omega⟩ : Fin d) = ib := by ext; exact hloc_b
                dsimp only at hq; rw [h1, h2] at hq; exact hq.1
              · have hrec_mem := hbkt_comp C b' mid lk hInt hlk_w hlk_mem hpb hpm (Ne.symm hmb) hb1 hm1
                have hq := hqspec.2.2.1 _ hrec_mem (by dsimp only; omega) (by dsimp only; omega)
                have h1 : (⟨localIdx b', by omega⟩ : Fin d) = ib := by ext; exact hloc_b
                have h2 : (⟨localIdx mid, by omega⟩ : Fin d) = im := by ext; exact him_loc
                dsimp only at hq; rw [h1, h2] at hq; exact hq.2
            exact G.reachable_step hreach_m hedge
      exact hstep c0 cv hconn ⟨0, hd⟩ v rfl rfl
    have hwit : ∀ v p, res.parent v = some p → (qw.2 p v).isSome := by
      intro v p hp; obtain ⟨_, hdep⟩ := hbfs.2.2.2.2.2
      obtain ⟨r, _, hr, _⟩ := hqspec.2.1 p v (hdep v p hp).1; rw [hr]; rfl
    have hcoll := collectTreeLinks_spec res.parent qw.2 (·.lk) hwit (List.finRange d)
    have hcoll_cost := collectTreeLinks_cost_le res.parent qw.2 (·.lk) (List.finRange d)
    have hval_eq : (selectNodeTreeLinks H ch localIdx buckets C).val =
        (collectTreeLinks res.parent qw.2 (·.lk) (List.finRange d)).val := by
      simp [selectNodeTreeLinks, hInt, hd, d, qw, G, res]
    have hcost_eq : (selectNodeTreeLinks H ch localIdx buckets C).cost =
        (buildUndirGraph d (fun r => localIdx r.c1) (fun r => localIdx r.c2) (buckets C)).cost +
        (bfs G ⟨0, hd⟩).cost +
        (collectTreeLinks res.parent qw.2 (·.lk) (List.finRange d)).cost := by
      simp [selectNodeTreeLinks, hInt, hd, d, qw, G, res, add_assoc]
    refine ⟨fun hf => by rw [hInt] at hf; exact Bool.noConfusion hf, fun _ => ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [hval_eq, hcoll.1]
        have hfilt : ((List.finRange d).filter fun v => (res.parent v).isSome).length =
            ((Finset.univ : Finset (Fin d)).filter fun v => (res.parent v).isSome).card := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _)]
          congr 1; ext v; simp
        rw [hfilt]
        have hset : (Finset.univ : Finset (Fin d)).filter (fun v => (res.parent v).isSome) =
            Finset.univ.erase ⟨0, hd⟩ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hv0 : v = ⟨0, hd⟩
          · subst hv0; simp [hbfs.2.2.2.1]
          · constructor
            · intro _; exact ⟨hv0, trivial⟩
            · intro _; exact (hbfs.2.2.2.2.1 v hv0).mpr (hall_reach v)
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · intro lk hlk
        rw [hval_eq, hcoll.2] at hlk
        obtain ⟨v, _, p, r, hpv, hwp, rfl⟩ := hlk
        obtain ⟨_, hdep⟩ := hbfs.2.2.2.2.2
        obtain ⟨r', hr'_mem, hr'_w, _⟩ := hqspec.2.1 p v (hdep v p hpv).1
        rw [hr'_w] at hwp; cases Option.some.inj hwp
        have hsb := hbkt_sound C r hr'_mem
        exact ⟨hsb.2.2.1, hsb.2.2.2.1⟩
      · have hto_root : ∀ v : Fin d,
            Relation.ReflTransGen
              (fun a b : Fin H.K =>
                H.parent a = some C ∧ H.parent b = some C ∧
                ∃ lk ∈ (selectNodeTreeLinks H ch localIdx buckets C).val,
                  (H.toForest.IsAncestor a (H.leaf lk.x) ∧ H.toForest.IsAncestor b (H.leaf lk.y)) ∨
                  (H.toForest.IsAncestor b (H.leaf lk.x) ∧ H.toForest.IsAncestor a (H.leaf lk.y)))
              (ch C)[v.val] (ch C)[0] := by
          obtain ⟨bdep, hbdep⟩ := hbfs.2.2.2.2.2
          have hgen : ∀ (m : ℕ) (v : Fin d), bdep v ≤ m →
              Relation.ReflTransGen
                (fun a b : Fin H.K =>
                  H.parent a = some C ∧ H.parent b = some C ∧
                  ∃ lk ∈ (selectNodeTreeLinks H ch localIdx buckets C).val,
                    (H.toForest.IsAncestor a (H.leaf lk.x) ∧ H.toForest.IsAncestor b (H.leaf lk.y)) ∨
                    (H.toForest.IsAncestor b (H.leaf lk.x) ∧ H.toForest.IsAncestor a (H.leaf lk.y)))
                (ch C)[v.val] (ch C)[0] := by
            intro m
            induction m with
            | zero =>
              intro v hm
              by_cases hv0 : v = ⟨0, hd⟩
              · subst hv0; exact Relation.ReflTransGen.refl
              · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((hbfs.2.2.2.2.1 v hv0).mpr (hall_reach v))
                have := (hbdep v p hp).2; omega
            | succ m ih =>
              intro v hm
              by_cases hv0 : v = ⟨0, hd⟩
              · subst hv0; exact Relation.ReflTransGen.refl
              · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((hbfs.2.2.2.2.1 v hv0).mpr (hall_reach v))
                have hdp := (hbdep v p hp).2
                obtain ⟨r, hr_mem, hr_w, hdirs⟩ := hqspec.2.1 p v (hbdep v p hp).1
                have hlk_in : r.lk ∈ (selectNodeTreeLinks H ch localIdx buckets C).val := by
                  rw [hval_eq, hcoll.2]; exact ⟨v, List.mem_finRange v, p, r, hp, hr_w, rfl⟩
                have hsb := hbkt_sound C r hr_mem
                have huniq : ∀ (u : Fin H.K) (i : Fin d), H.parent u = some C → localIdx u = i.val →
                    u = (ch C)[i.val] := by
                  intro u i hpu hiu; obtain ⟨j, hjeq, hjloc⟩ := hloc_of_par u hpu
                  rw [← hjeq]; congr 1; omega
                have hstep1 : (fun a b : Fin H.K =>
                    H.parent a = some C ∧ H.parent b = some C ∧
                    ∃ lk ∈ (selectNodeTreeLinks H ch localIdx buckets C).val,
                      (H.toForest.IsAncestor a (H.leaf lk.x) ∧ H.toForest.IsAncestor b (H.leaf lk.y)) ∨
                      (H.toForest.IsAncestor b (H.leaf lk.x) ∧ H.toForest.IsAncestor a (H.leaf lk.y)))
                    (ch C)[v.val] (ch C)[p.val] := by
                  refine ⟨(hch_mem C _).mp (List.getElem_mem v.isLt),
                    (hch_mem C _).mp (List.getElem_mem p.isLt), r.lk, hlk_in, ?_⟩
                  rcases hdirs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · right
                    rw [← huniq r.c1 p hsb.2.2.2.2.1 h1, ← huniq r.c2 v hsb.2.2.2.2.2.1 h2]
                    exact ⟨hsb.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2⟩
                  · left
                    rw [← huniq r.c1 v hsb.2.2.2.2.1 h2, ← huniq r.c2 p hsb.2.2.2.2.2.1 h1]
                    exact ⟨hsb.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2⟩
                exact Relation.ReflTransGen.head hstep1 (ih p (by omega))
          intro v; exact hgen (bdep v) v (le_refl _)
        have hsymm : ∀ a b,
            Relation.ReflTransGen
              (fun a b : Fin H.K =>
                H.parent a = some C ∧ H.parent b = some C ∧
                ∃ lk ∈ (selectNodeTreeLinks H ch localIdx buckets C).val,
                  (H.toForest.IsAncestor a (H.leaf lk.x) ∧ H.toForest.IsAncestor b (H.leaf lk.y)) ∨
                  (H.toForest.IsAncestor b (H.leaf lk.x) ∧ H.toForest.IsAncestor a (H.leaf lk.y))) a b →
            Relation.ReflTransGen
              (fun a b : Fin H.K =>
                H.parent a = some C ∧ H.parent b = some C ∧
                ∃ lk ∈ (selectNodeTreeLinks H ch localIdx buckets C).val,
                  (H.toForest.IsAncestor a (H.leaf lk.x) ∧ H.toForest.IsAncestor b (H.leaf lk.y)) ∨
                  (H.toForest.IsAncestor b (H.leaf lk.x) ∧ H.toForest.IsAncestor a (H.leaf lk.y))) b a := by
          intro a b hr
          induction hr with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨h1, h2, lk, hlk, hdir⟩
            exact Relation.ReflTransGen.head ⟨h2, h1, lk, hlk, hdir.symm⟩ ih
        intro c1 c2 hp1 hp2
        obtain ⟨i1, hi1, _⟩ := hloc_of_par c1 hp1
        obtain ⟨i2, hi2, _⟩ := hloc_of_par c2 hp2
        rw [← hi1, ← hi2]
        exact (hto_root i1).trans (hsymm _ _ (hto_root i2))
    · rw [hcost_eq]
      have hlen : (List.finRange d).length = d := List.length_finRange
      have hq_cost := hqspec.2.2.2
      have hbfs_c : (bfs G ⟨0, hd⟩).cost ≤ 8 * d + 5 * (2 * (buckets C).length) + 2 := hbfs_cost
      omega
  · have hIntF : H.isInternal C = false := Bool.eq_false_iff.mpr hInt
    simp [selectNodeTreeLinks, hIntF]

private def selectAllNodeTreeLinks {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (ch : Fin H.K → List (Fin H.K))
    (localIdx : Fin H.K → ℕ) (buckets : Fin H.K → List (LinkRec H)) :
    List (Fin H.K) → Comp (Fin H.K → List (PhysLink D))
  | [] => Comp.pure (fun _ => [])
  | C :: rest =>
    Comp.bind (selectNodeTreeLinks H ch localIdx buckets C) fun lks =>
    Comp.bind (selectAllNodeTreeLinks H ch localIdx buckets rest) fun f =>
      Comp.emit .arrayWrite (Function.update f C lks)

private theorem selectAllNodeTreeLinks_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (ch : Fin H.K → List (Fin H.K))
    (localIdx : Fin H.K → ℕ) (buckets : Fin H.K → List (LinkRec H))
    (cs : List (Fin H.K)) (hnd : cs.Nodup) :
    (∀ C ∈ cs, (selectAllNodeTreeLinks H ch localIdx buckets cs).val C =
      (selectNodeTreeLinks H ch localIdx buckets C).val) ∧
    (selectAllNodeTreeLinks H ch localIdx buckets cs).cost =
      (cs.map fun C => (selectNodeTreeLinks H ch localIdx buckets C).cost + 1).sum := by
  induction cs with
  | nil => simp [selectAllNodeTreeLinks]
  | cons C rest ih =>
    obtain ⟨hC_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hrec := ih hrest_nd
    unfold selectAllNodeTreeLinks
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
      List.map_cons, List.sum_cons]
    refine ⟨?_, by omega⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hur
    · simp
    · rw [Function.update_of_ne (fun h => hC_not (by rw [← h]; exact hur))]; exact hrec.1 u hur

/-- Helper: every node's leaves are connected using only links chosen in its subtree. -/
private theorem rtg_mono {α : Type*} {r s : α → α → Prop}
    (h : ∀ a b, r a b → s a b) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction hab with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail (h _ _ hst)

private theorem subtree_leaves_connected {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (treeLinks : Fin H.K → List (PhysLink D))
    (hconn : ∀ C, H.isInternal C = true → ∀ c1 c2, H.parent c1 = some C → H.parent c2 = some C →
      Relation.ReflTransGen
        (fun a b : Fin H.K =>
          H.parent a = some C ∧ H.parent b = some C ∧
          ∃ lk ∈ treeLinks C,
            (H.toForest.IsAncestor a (H.leaf lk.x) ∧ H.toForest.IsAncestor b (H.leaf lk.y)) ∨
            (H.toForest.IsAncestor b (H.leaf lk.x) ∧ H.toForest.IsAncestor a (H.leaf lk.y)))
        c1 c2) :
    ∀ u : Fin H.K, ∀ x y : Fin D.N,
      H.toForest.IsAncestor u (H.leaf x) → H.toForest.IsAncestor u (H.leaf y) →
      Relation.ReflTransGen
        (fun a b : Fin D.N =>
          ∃ v : Fin H.K, H.toForest.IsAncestor u v ∧ H.isInternal v = true ∧
            ∃ lk ∈ treeLinks v, (lk.x = a ∧ lk.y = b) ∨ (lk.y = a ∧ lk.x = b))
        x y := by
  have hgen : ∀ (rem : ℕ) (u : Fin H.K), H.K - H.depth u ≤ rem →
      ∀ x y : Fin D.N,
        H.toForest.IsAncestor u (H.leaf x) → H.toForest.IsAncestor u (H.leaf y) →
        Relation.ReflTransGen
          (fun a b : Fin D.N =>
            ∃ v : Fin H.K, H.toForest.IsAncestor u v ∧ H.isInternal v = true ∧
              ∃ lk ∈ treeLinks v, (lk.x = a ∧ lk.y = b) ∨ (lk.y = a ∧ lk.x = b))
          x y := by
    intro rem
    induction rem with
    | zero =>
      intro u hrem; have := H.toForest.depth_lt u; change H.depth u < H.K at this; omega
    | succ rem ih =>
      intro u hrem x y hx hy
      by_cases hInt : H.isInternal u = true
      · have hchild_of : ∀ z : Fin D.N, H.toForest.IsAncestor u (H.leaf z) →
            ∃ c : Fin H.K, H.parent c = some u ∧ H.toForest.IsAncestor c (H.leaf z) := by
          intro z hz
          have hne : u ≠ H.leaf z := fun heq => by
            subst heq; have := H.leaf_not_internal z; rw [hInt] at this; exact Bool.noConfusion this
          have hlt : H.depth u < H.depth (H.leaf z) := by
            have hz1 := hz.1; simp only [OrderedHierarchy.toForest_depth] at hz1
            rcases lt_or_eq_of_le hz1 with h | h
            · exact h
            · exfalso; apply hne
              have hz2 := hz.2; simp only [OrderedHierarchy.toForest_depth] at hz2
              rw [h, H.toForest_ancestorAt_depth] at hz2; exact hz2.symm
          set c := H.toForest.ancestorAt (H.leaf z) (H.depth u + 1)
          have hdc : H.depth c = H.depth u + 1 :=
            H.toForest.depth_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega)
          cases hp : H.parent c with
          | none => have := H.depth_root c hp; omega
          | some p =>
            have hdp : H.depth p = H.depth u := by have := H.depth_child c p hp; omega
            have hpeq : p = u := by
              have h1 := H.toForest.ancestorAt_parent hp (le_refl (H.depth p))
              rw [H.toForest_ancestorAt_depth] at h1
              have hz2 := hz.2; simp only [OrderedHierarchy.toForest_depth] at hz2
              rw [← h1, hdp, H.toForest.ancestorAt_ancestorAt (by omega) (by simp only [OrderedHierarchy.toForest_depth]; omega), hz2]
            subst hpeq; exact ⟨c, hp, H.toForest.isAncestor_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega)⟩
        obtain ⟨cx, hpx, hcx⟩ := hchild_of x hx
        obtain ⟨cy, hpy, hcy⟩ := hchild_of y hy
        have hlift : ∀ c : Fin H.K, H.parent c = some u →
            ∀ a b : Fin D.N, H.toForest.IsAncestor c (H.leaf a) → H.toForest.IsAncestor c (H.leaf b) →
            Relation.ReflTransGen
              (fun a b : Fin D.N =>
                ∃ v : Fin H.K, H.toForest.IsAncestor u v ∧ H.isInternal v = true ∧
                  ∃ lk ∈ treeLinks v, (lk.x = a ∧ lk.y = b) ∨ (lk.y = a ∧ lk.x = b)) a b := by
          intro c hpc a b ha hb
          have hdc : H.depth c = H.depth u + 1 := H.depth_child c u hpc
          have hltc := H.toForest.depth_lt c; simp only [OrderedHierarchy.toForest_depth] at hltc
          exact rtg_mono (fun _ _ ⟨v, hcv, hvInt, lk, hlk, hdir⟩ =>
            ⟨v, H.toForest.isAncestor_trans (H.toForest.isAncestor_parent hpc) hcv, hvInt, lk, hlk, hdir⟩)
            (ih c (by omega) a b ha hb)
        have hwalk : ∀ c1 c2 : Fin H.K,
            Relation.ReflTransGen
              (fun a b : Fin H.K =>
                H.parent a = some u ∧ H.parent b = some u ∧
                ∃ lk ∈ treeLinks u,
                  (H.toForest.IsAncestor a (H.leaf lk.x) ∧ H.toForest.IsAncestor b (H.leaf lk.y)) ∨
                  (H.toForest.IsAncestor b (H.leaf lk.x) ∧ H.toForest.IsAncestor a (H.leaf lk.y))) c1 c2 →
            ∀ a b : Fin D.N, H.parent c1 = some u → H.parent c2 = some u →
              H.toForest.IsAncestor c1 (H.leaf a) → H.toForest.IsAncestor c2 (H.leaf b) →
              Relation.ReflTransGen
                (fun a b : Fin D.N =>
                  ∃ v : Fin H.K, H.toForest.IsAncestor u v ∧ H.isInternal v = true ∧
                    ∃ lk ∈ treeLinks v, (lk.x = a ∧ lk.y = b) ∨ (lk.y = a ∧ lk.x = b)) a b := by
          intro c1 c2 hr
          induction hr with
          | refl => intro a b hp _ ha hb; exact hlift c1 hp a b ha hb
          | @tail cm c2' _ hstep ihc =>
            intro a b hp1 hp2 ha hb
            obtain ⟨hpm, _, lk, hlk, hdir⟩ := hstep
            rcases hdir with ⟨hm, h2⟩ | ⟨h2, hm⟩
            · exact ((ihc a lk.x hp1 hpm ha hm).trans
                (Relation.ReflTransGen.single ⟨u, H.toForest.isAncestor_refl u, hInt, lk, hlk, Or.inl ⟨rfl, rfl⟩⟩)).trans
                (hlift c2' hp2 lk.y b h2 hb)
            · exact ((ihc a lk.y hp1 hpm ha hm).trans
                (Relation.ReflTransGen.single ⟨u, H.toForest.isAncestor_refl u, hInt, lk, hlk, Or.inr ⟨rfl, rfl⟩⟩)).trans
                (hlift c2' hp2 lk.x b h2 hb)
        exact hwalk cx cy (hconn u hInt cx cy hpx hpy) x y hpx hpy hcx hcy
      · have hnot : ¬ (u ∉ Set.range H.leaf) := fun h => hInt ((H.isInternal_iff u).mpr h)
        push Not at hnot; obtain ⟨z, rfl⟩ := hnot
        have hleaf_eq : ∀ w : Fin D.N, H.toForest.IsAncestor (H.leaf z) (H.leaf w) → w = z := by
          intro w hw
          apply H.leaf_inj
          by_contra hne
          have hne' : H.leaf z ≠ H.leaf w := fun h => hne h.symm
          have hlt : H.depth (H.leaf z) < H.depth (H.leaf w) := by
            have hw1 := hw.1; simp only [OrderedHierarchy.toForest_depth] at hw1
            rcases lt_or_eq_of_le hw1 with h | h
            · exact h
            · exfalso; apply hne'
              have hw2 := hw.2; simp only [OrderedHierarchy.toForest_depth] at hw2
              rw [h, H.toForest_ancestorAt_depth] at hw2; exact hw2.symm
          set c := H.toForest.ancestorAt (H.leaf w) (H.depth (H.leaf z) + 1)
          have hdc : H.depth c = H.depth (H.leaf z) + 1 :=
            H.toForest.depth_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega)
          cases hpc : H.parent c with
          | none => have := H.depth_root c hpc; omega
          | some p' =>
            have hdp' : H.depth p' = H.depth (H.leaf z) := by have := H.depth_child c p' hpc; omega
            have hp'eq : p' = H.leaf z := by
              have h2 := H.toForest.ancestorAt_parent hpc (le_refl (H.depth p'))
              rw [H.toForest_ancestorAt_depth] at h2
              have hw2 := hw.2; simp only [OrderedHierarchy.toForest_depth] at hw2
              rw [← h2, hdp', H.toForest.ancestorAt_ancestorAt (by omega) (by simp only [OrderedHierarchy.toForest_depth]; omega), hw2]
            rw [hp'eq] at hpc; exact H.leaf_is_leaf z c hpc
        rw [hleaf_eq x hx, hleaf_eq y hy]
  exact fun u => hgen H.K u (by omega)

/-- Sort nodes by increasing `H.depth` via `countingSort` in `O(K)` ops. -/
private def sortByDepth {k : ℕ} (F : RootedForest k) : Comp (List (Fin k)) :=
  countingSort k (fun u => ⟨F.depth u, F.depth_lt u⟩) (List.finRange k)

private theorem sortByDepth_spec {k : ℕ} (F : RootedForest k) :
    let ord := (sortByDepth F).val
    ord.Perm (List.finRange k) ∧
    ord.Pairwise (fun a b => F.depth a ≤ F.depth b) ∧
    (sortByDepth F).cost ≤ 14 * k := by
  unfold sortByDepth
  refine ⟨countingSort_perm k _ _, ?_, ?_⟩
  · exact (countingSort_sorted k (fun u : Fin k => (⟨F.depth u, F.depth_lt u⟩ : Fin k)) (List.finRange k)).imp
      fun h => Fin.mk_le_mk.mp h
  · have h := countingSort_cost_le k (fun u : Fin k => (⟨F.depth u, F.depth_lt u⟩ : Fin k)) (List.finRange k)
    rw [List.length_finRange] at h; omega

/-- Compute `rootOf` for every node top-down along `depthOrd` in `O(K)` ops. -/
private def computeRootOf {k : ℕ} (F : RootedForest k) (depthOrd : List (Fin k)) :
    Comp (Fin k → Fin k) :=
  Comp.foldlM (fun arr u =>
    match F.parent u with
    | none => Comp.emit .arrayWrite (Function.update arr u u)
    | some p => Comp.emitN .arrayWrite 2 (Function.update arr u (arr p)))
    (fun u => u) depthOrd

private theorem computeRootOf_spec {k : ℕ} (F : RootedForest k) (depthOrd : List (Fin k))
    (hperm : depthOrd.Perm (List.finRange k))
    (hsort : depthOrd.Pairwise (fun a b => F.depth a ≤ F.depth b)) :
    (∀ u : Fin k, (computeRootOf F depthOrd).val u = F.rootOf u) ∧
    (computeRootOf F depthOrd).cost ≤ 7 * k + 1 := by
  let step : (Fin k → Fin k) → Fin k → Comp (Fin k → Fin k) := fun arr u =>
    match F.parent u with
    | none => Comp.emit .arrayWrite (Function.update arr u u)
    | some p => Comp.emitN .arrayWrite 2 (Function.update arr u (arr p))
  have hcost : (computeRootOf F depthOrd).cost ≤ 7 * k + 1 := by
    unfold computeRootOf
    have h := Comp.foldlM_cost_le step 2 (fun arr u => by
      dsimp only [step]; cases F.parent u <;> simp) (fun u => u) depthOrd
    rw [hperm.length_eq, List.length_finRange] at h
    exact h.trans (by omega)
  have hnd : depthOrd.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange k)
  have hgen : ∀ (ls : List (Fin k)) (arr : Fin k → Fin k),
      ls.Nodup → ls.Pairwise (fun a b => F.depth a ≤ F.depth b) →
      (∀ u, u ∉ ls → arr u = F.rootOf u) →
      ∀ u, (Comp.foldlM step arr ls).val u = F.rootOf u := by
    intro ls
    induction ls with
    | nil => intro arr _ _ h u; simpa [Comp.foldlM] using h u (by simp)
    | cons x rest ih =>
      intro arr hnd_x hsort_x hnot u
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd_x
      obtain ⟨hx_le, hrest_sort⟩ := List.pairwise_cons.mp hsort_x
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      apply ih _ hrest_nd hrest_sort
      intro v hv
      by_cases hvx : v = x
      · subst hvx
        dsimp only [step]
        cases hp : F.parent v with
        | none =>
          simp only [Comp.emit_val, Function.update_self]
          unfold RootedForest.rootOf RootedForest.ancestorAt
          rw [F.depth_root v hp]; simp
        | some p =>
          simp only [Comp.emitN_val, Function.update_self]
          have hp_not : p ∉ v :: rest := by
            intro hm
            rcases List.mem_cons.mp hm with rfl | hpr
            · have := F.depth_parent p p hp; omega
            · have := hx_le p hpr; have := F.depth_parent v p hp; omega
          rw [hnot p hp_not, F.rootOf_parent hp]
      · have hvn : v ∉ x :: rest := fun hm => by
          rcases List.mem_cons.mp hm with rfl | hvr
          · exact hvx rfl
          · exact hv hvr
        dsimp only [step]
        cases F.parent x with
        | none => simp only [Comp.emit_val, Function.update_of_ne hvx]; exact hnot v hvn
        | some p => simp only [Comp.emitN_val, Function.update_of_ne hvx]; exact hnot v hvn
  refine ⟨hgen depthOrd (fun u => u) hnd hsort (fun u hu => absurd (hperm.mem_iff.mpr (List.mem_finRange u)) hu), hcost⟩

/-- Build one root `R`'s spanning tree on its leaves `rootLeaves R` from `rootLinks R`. -/
private def buildRootTree {phys : Multigraph} {D : StateGraph phys}
    (leaves : List (Fin D.N)) (leafIdx : Fin D.N → ℕ)
    (links : List (PhysLink D)) :
    Comp ((Fin D.N → Option (Fin D.N)) × (Fin D.N → ℝ) × (Fin D.N → ℕ)) :=
  let d := leaves.length
  if hd : 0 < d then
    compBindWith (buildUndirGraph d (fun lk => leafIdx lk.x) (fun lk => leafIdx lk.y) links)
      fun qw hqw =>
      let G : Digraph :=
        { k := d
          l := 2 * links.length
          adj := qw.1
          adj_sum_len := by
            rw [hqw]; exact (buildUndirGraph_spec d (fun lk => leafIdx lk.x)
              (fun lk => leafIdx lk.y) links).1 }
      compBindWith (bfs G ⟨0, hd⟩) fun res _ =>
        let parFn : Fin D.N → Option (Fin D.N) := fun x =>
          let i := leafIdx x
          if hi : i < d then
            match res.parent ⟨i, hi⟩ with
            | none => none
            | some p => some (leaves[p.val]'p.isLt)
          else none
        let wFn : Fin D.N → ℝ := fun x =>
          let i := leafIdx x
          if hi : i < d then
            match res.parent ⟨i, hi⟩ with
            | none => 0
            | some p =>
              match qw.2 p ⟨i, hi⟩ with
              | none => 0
              | some lk => lk.weight
          else 0
        let dFn : Fin D.N → ℕ := fun x =>
          let i := leafIdx x
          if hi : i < d then
            res.order.idxOf ⟨i, hi⟩
          else 0
        Comp.emitN .arrayWrite (3 * d) (parFn, wFn, dFn)
  else Comp.pure (fun _ => none, fun _ => 0, fun _ => 0)

/-- Merge per-root spanning trees into a global `RootedForest D.N` in `O(K + N)` ops. -/
private def buildAllRootTrees {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (rootLeaves : Fin H.K → List (Fin D.N))
    (leafIdx : Fin D.N → ℕ) (rootLinks : Fin H.K → List (PhysLink D))
    (roots : List (Fin H.K)) :
    Comp ((Fin D.N → Option (Fin D.N)) × (Fin D.N → ℝ)) :=
  Comp.foldlM (fun st R =>
    Comp.bind (buildRootTree (rootLeaves R) leafIdx (rootLinks R)) fun loc =>
      Comp.foldlM (fun acc x =>
        Comp.emitN .arrayWrite 2
          (Function.update acc.1 x (loc.1 x), Function.update acc.2 x (loc.2.1 x)))
        st (rootLeaves R))
    (fun _ => none, fun _ => 0) roots

private theorem buildRootTree_cost_le {phys : Multigraph} {D : StateGraph phys}
    (leaves : List (Fin D.N)) (leafIdx : Fin D.N → ℕ) (links : List (PhysLink D)) :
    (buildRootTree leaves leafIdx links).cost ≤ 18 * leaves.length + 24 * links.length + 1 := by
  unfold buildRootTree; dsimp only
  split_ifs with hd
  · simp only [compBindWith_cost, Comp.emitN_cost]
    have h1 := (buildUndirGraph_spec leaves.length (fun lk : PhysLink D => leafIdx lk.x)
      (fun lk => leafIdx lk.y) links).2.2.2
    have h2 := bfs_cost_le
      ⟨leaves.length, 2 * links.length,
        (buildUndirGraph leaves.length (fun lk : PhysLink D => leafIdx lk.x)
          (fun lk => leafIdx lk.y) links).val.1,
        (buildUndirGraph_spec leaves.length (fun lk : PhysLink D => leafIdx lk.x)
          (fun lk => leafIdx lk.y) links).1⟩ ⟨0, hd⟩
    dsimp only at h2; omega
  · simp

private noncomputable def rootedForestOfAcyclic {k : ℕ} (par : Fin k → Option (Fin k))
    (hacyc : ∃ wdep : Fin k → ℕ, ∀ v p, par v = some p → wdep p < wdep v) :
    RootedForest k :=
  let wdep := Classical.choose hacyc
  let hw := Classical.choose_spec hacyc
  let depthFn : Fin k → ℕ := fun v =>
    WellFounded.fix (InvImage.wf wdep wellFounded_lt)
      (fun u rec =>
        match h : par u with
        | none => 0
        | some p => rec p (hw u p h) + 1) v
  { parent := par
    depth := depthFn
    depth_root := fun v hv => by
      dsimp only [depthFn]; rw [WellFounded.fix_eq]; split <;> simp_all
    depth_parent := fun v p hp => by
      dsimp only [depthFn]; rw [WellFounded.fix_eq]; split <;> simp_all
      rename_i p' heq'; cases hp; rfl }

private theorem rootedForestOfAcyclic_parent {k : ℕ} (par : Fin k → Option (Fin k))
    (hacyc : ∃ wdep : Fin k → ℕ, ∀ v p, par v = some p → wdep p < wdep v) :
    (rootedForestOfAcyclic par hacyc).parent = par := rfl

/-- Result of Phase 1 (certified spanning forest selection). -/
private structure SelectedForestData {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) where
  depthOrd : List (Fin H.K)
  depthOrd_perm : depthOrd.Perm (List.finRange H.K)
  depthOrd_sorted : depthOrd.Pairwise (fun a b => H.depth a ≤ H.depth b)
  rootOfArr : Fin H.K → Fin H.K
  rootOfArr_eq : ∀ u, rootOfArr u = H.toForest.rootOf u
  ch : Fin H.K → List (Fin H.K)
  ch_mem : ∀ p c, c ∈ ch p ↔ H.parent c = some p
  ch_nd : ∀ p, (ch p).Nodup
  treeLinks : Fin H.K → List (PhysLink D)
  treeLinks_leaf : ∀ u, H.isInternal u = false → treeLinks u = []
  treeLinks_len : ∀ C, H.isInternal C = true → (treeLinks C).length = (ch C).length - 1
  treeLinks_bound : ∀ C, H.isInternal C = true → ∀ lk ∈ treeLinks C,
    lk.weight ≤ H.c0 * H.height C ∧ H.toForest.lca (H.leaf lk.x) (H.leaf lk.y) = some C
  F : RootedForest D.N
  fWeight : Fin D.N → ℝ
  fWeight_nonneg : ∀ x, 0 ≤ fWeight x
  fWeight_root : ∀ x, F.parent x = none → fWeight x = 0
  fWeight_certified : ∀ x p, F.parent x = some p →
    phys.dist (D.proj x) (D.proj p) ≤ (fWeight x : WithTop ℝ)
  fSubtree_spec : ∀ u : Fin H.K, ∃ r : Fin D.N,
    H.toForest.IsAncestor u (H.leaf r) ∧
    (∀ x : Fin D.N, H.toForest.IsAncestor u (H.leaf x) → F.IsAncestor r x) ∧
    (∀ x p : Fin D.N, H.toForest.IsAncestor u (H.leaf x) → x ≠ r → F.parent x = some p →
      H.toForest.IsAncestor u (H.leaf p)) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin D.N => H.toForest.IsAncestor u (H.leaf x) ∧ x ≠ r),
      fWeight x) ≤
    ∑ v ∈ Finset.univ.filter (fun v : Fin H.K => H.toForest.IsAncestor u v ∧ H.isInternal v = true),
      ((treeLinks v).map (·.weight)).sum

/-- Phase 1: Select the certified physical spanning forest `F` on states `Fin D.N` in
`O(N + links.length)` ops. -/
private noncomputable def selectSpanningForest {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) : Comp (SelectedForestData H) :=
  compBindWith (buildTreeQueries H.toForest) fun idx _ =>
  compBindWith (sortByDepth H.toForest) fun depthOrd hdo =>
  compBindWith (computeRootOf H.toForest depthOrd) fun rootOfArr hrof =>
  compBindWith (classifyLinks H idx H.links) fun recs hrecs =>
  compBindWith (bucketize H.K (·.lca) recs) fun buckets hbuckets =>
  compBindWith (buildChildren H) fun ch hch =>
  compBindWith (buildGroupLocalIdx ch) fun localIdx hlocal =>
  compBindWith (selectAllNodeTreeLinks H ch localIdx buckets (List.finRange H.K)) fun tLinks htLinks =>
  compBindWith (bucketize H.K (fun x : Fin D.N => rootOfArr (H.leaf x)) (List.finRange D.N))
    fun rootLeaves hrl =>
  compBindWith (buildGroupLocalIdx rootLeaves) fun leafIdx hleafIdx =>
    let allLinksWithRoot : List (Fin H.K × PhysLink D) :=
      (List.finRange H.K).flatMap fun C => (tLinks C).map fun lk => (rootOfArr C, lk)
  compBindWith (Comp.emitN .arrayRead (H.K + allLinksWithRoot.length) allLinksWithRoot) fun _ _ =>
  compBindWith (bucketize H.K Prod.fst allLinksWithRoot) fun rootLinkPairs hrlp =>
    let rootLinks : Fin H.K → List (PhysLink D) := fun R => (rootLinkPairs R).map Prod.snd
    let roots : List (Fin H.K) := (List.finRange H.K).filter fun u => decide (H.parent u = none)
  compBindWith (Comp.emitN .arrayRead (H.K + allLinksWithRoot.length) roots) fun _ _ =>
  compBindWith (buildAllRootTrees H rootLeaves leafIdx rootLinks roots) fun fw hfw =>
    -- Prove every property cleanly from the exact hypotheses!
    have hdo_s := sortByDepth_spec H.toForest
    have hdo_perm : depthOrd.Perm (List.finRange H.K) := hdo ▸ hdo_s.1
    have hdo_sort : depthOrd.Pairwise (fun a b => H.depth a ≤ H.depth b) := hdo ▸ hdo_s.2.1
    have hrof_eq : ∀ u, rootOfArr u = H.toForest.rootOf u := by
      rw [hrof]; exact (computeRootOf_spec H.toForest depthOrd hdo_perm hdo_sort).1
    have hch_m : ∀ p c, c ∈ ch p ↔ H.parent c = some p := by rw [hch]; exact (buildChildren_spec H).1
    have hch_n : ∀ p, (ch p).Nodup := by rw [hch]; exact (buildChildren_spec H).2.1
    have hch_disj : ∀ p1 p2 c, p1 ≠ p2 → c ∈ ch p1 → c ∉ ch p2 := fun p1 p2 c hne h1 h2 => by
      rw [hch_m] at h1 h2; rw [h1] at h2; exact hne (Option.some.inj h2)
    have hloc_s : ∀ (p : Fin H.K) (j : ℕ) (hj : j < (ch p).length), localIdx (ch p)[j] = j := by
      rw [hlocal]; exact (buildGroupLocalIdx_spec ch hch_n hch_disj).1
    have hcl := classifyLinks_spec H hex idx H.links
    have hb_s : ∀ C r, r ∈ buckets C →
        r.lca = C ∧ H.isInternal C = true ∧ r.lk.weight ≤ H.c0 * H.height C ∧
        H.toForest.lca (H.leaf r.lk.x) (H.leaf r.lk.y) = some C ∧
        H.parent r.c1 = some C ∧ H.parent r.c2 = some C ∧ r.c1 ≠ r.c2 ∧
        H.toForest.IsAncestor r.c1 (H.leaf r.lk.x) ∧
        H.toForest.IsAncestor r.c2 (H.leaf r.lk.y) := by
      intro C r hr; rw [hbuckets, bucketize_mem, hrecs] at hr
      have hs := hcl.1 r hr.1
      exact ⟨hr.2, hr.2 ▸ hs.2.1, hr.2 ▸ hs.2.2.1, hr.2 ▸ hs.2.2.2.1,
        hr.2 ▸ hs.2.2.2.2.1, hr.2 ▸ hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
    have hb_c : ∀ C c1 c2 lk, H.isInternal C = true → lk.weight ≤ H.c0 * H.height C →
        lk ∈ H.links → H.parent c1 = some C → H.parent c2 = some C → c1 ≠ c2 →
        H.isAnc c1 (H.leaf lk.x) → H.isAnc c2 (H.leaf lk.y) →
        ⟨C, c1, c2, lk⟩ ∈ buckets C := by
      intro C c1 c2 lk hI hw hlm hp1 hp2 hne ha1 ha2
      rw [hbuckets, bucketize_mem, hrecs]
      exact ⟨hcl.2 C c1 c2 lk hlm hI hw hp1 hp2 hne ha1 ha2, rfl⟩
    have ht_all : ∀ C, tLinks C = (selectNodeTreeLinks H ch localIdx buckets C).val := fun C => by
      have ht := (selectAllNodeTreeLinks_spec H ch localIdx buckets (List.finRange H.K)
        (List.nodup_finRange H.K)).1 C (List.mem_finRange C)
      rw [htLinks, ht]
    have ht_spec : ∀ C,
        (H.isInternal C = false → tLinks C = []) ∧
        (H.isInternal C = true →
          (tLinks C).length = (ch C).length - 1 ∧
          (∀ lk ∈ tLinks C, lk.weight ≤ H.c0 * H.height C ∧
            H.toForest.lca (H.leaf lk.x) (H.leaf lk.y) = some C) ∧
          (∀ c1 c2 : Fin H.K, H.parent c1 = some C → H.parent c2 = some C →
            Relation.ReflTransGen
              (fun a b : Fin H.K =>
                H.parent a = some C ∧ H.parent b = some C ∧
                ∃ lk ∈ tLinks C,
                  (H.toForest.IsAncestor a (H.leaf lk.x) ∧ H.toForest.IsAncestor b (H.leaf lk.y)) ∨
                  (H.toForest.IsAncestor b (H.leaf lk.x) ∧ H.toForest.IsAncestor a (H.leaf lk.y)))
              c1 c2)) := fun C => by
      rw [ht_all C]
      have hs := selectNodeTreeLinks_spec H ch hch_m hch_n localIdx hloc_s buckets hb_s hb_c C
      exact ⟨hs.1, hs.2.1⟩
    have hrl_mem : ∀ R x, x ∈ rootLeaves R ↔ H.toForest.rootOf (H.leaf x) = R := fun R x => by
      rw [hrl, bucketize_mem]; simp [List.mem_finRange, hrof_eq]
    have hrl_nd : ∀ R, (rootLeaves R).Nodup := by
      rw [hrl]; exact bucketize_nodup _ _ _ (List.nodup_finRange D.N)
    have hrl_disj : ∀ R1 R2 x, R1 ≠ R2 → x ∈ rootLeaves R1 → x ∉ rootLeaves R2 := fun R1 R2 x hne h1 h2 => by
      rw [hrl_mem] at h1 h2; exact hne (h1.symm.trans h2)
    have hleafIdx_s : ∀ (R : Fin H.K) (j : ℕ) (hj : j < (rootLeaves R).length),
        leafIdx (rootLeaves R)[j] = j := by
      rw [hleafIdx]; exact (buildGroupLocalIdx_spec rootLeaves hrl_nd hrl_disj).1
    have hrl_links_mem : ∀ R lk, lk ∈ rootLinks R ↔
        ∃ C : Fin H.K, H.toForest.rootOf C = R ∧ lk ∈ tLinks C := fun R lk => by
      dsimp only [rootLinks]
      rw [List.mem_map]
      constructor
      · rintro ⟨⟨R', lk'⟩, hp, rfl⟩
        rw [hrlp, bucketize_mem] at hp
        rcases hp with ⟨hall, rfl⟩
        dsimp only [allLinksWithRoot] at hall
        rw [List.mem_flatMap] at hall
        obtain ⟨C, _, hmap⟩ := hall
        rw [List.mem_map] at hmap
        obtain ⟨lk0, hlk0, heq⟩ := hmap
        cases heq
        exact ⟨C, (hrof_eq C).symm, hlk0⟩
      · rintro ⟨C, hC, hlk⟩
        refine ⟨(R, lk), ?_, rfl⟩
        rw [hrlp, bucketize_mem]
        refine ⟨?_, rfl⟩
        dsimp only [allLinksWithRoot]
        rw [List.mem_flatMap]
        refine ⟨C, List.mem_finRange C, List.mem_map.mpr ⟨lk, hlk, by rw [hrof_eq C, hC]⟩⟩
    have hsub_conn := subtree_leaves_connected H tLinks (fun C hC => (ht_spec C).2 hC |>.2.2)
    -- Analyze each root's `buildRootTree` result!
    have hroot_bfs_spec : ∀ R : Fin H.K, H.parent R = none →
        let d := (rootLeaves R).length
        0 < d ∧
        let loc := (buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val
        (∃ s ∈ rootLeaves R, loc.1 s = none ∧
          ∀ x ∈ rootLeaves R, x ≠ s → (loc.1 x).isSome) ∧
        (∃ wdep : Fin D.N → ℕ, ∀ x p, x ∈ rootLeaves R → loc.1 x = some p →
          p ∈ rootLeaves R ∧ wdep p < wdep x ∧
          ∃ lk ∈ rootLinks R, loc.2.1 x = lk.weight ∧
            ((lk.x = p ∧ lk.y = x) ∨ (lk.y = p ∧ lk.x = x))) ∧
        (∀ x ∈ rootLeaves R, loc.1 x = none → loc.2.1 x = 0) := by
      intro R hR
      obtain ⟨x0, hx0⟩ := H.exists_leaf_below R
      have hx0_R : x0 ∈ rootLeaves R := by
        rw [hrl_mem, H.toForest.rootOf_eq_of_isAncestor hx0]
        unfold RootedForest.rootOf RootedForest.ancestorAt
        simp only [OrderedHierarchy.toForest_depth, H.depth_root R hR]; simp
      have hd : 0 < (rootLeaves R).length := List.length_pos_of_mem hx0_R
      set d := (rootLeaves R).length
      set qw := (buildUndirGraph d (fun lk : PhysLink D => leafIdx lk.x)
        (fun lk => leafIdx lk.y) (rootLinks R)).val
      have hqspec := buildUndirGraph_spec d (fun lk : PhysLink D => leafIdx lk.x)
        (fun lk => leafIdx lk.y) (rootLinks R)
      set G : Digraph := ⟨d, 2 * (rootLinks R).length, qw.1, hqspec.1⟩
      have hbfs := bfs_correct G ⟨0, hd⟩
      set res := (bfs G ⟨0, hd⟩).val
      -- Every vertex in rootLeaves R is reachable from 0 in G
      have hidx_of : ∀ x ∈ rootLeaves R, ∃ i : Fin d, (rootLeaves R)[i.val] = x ∧ leafIdx x = i.val := by
        intro x hx; obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx
        exact ⟨⟨j, hj⟩, hxj, by rw [← hxj]; exact hleafIdx_s R j hj⟩
      have hall_reach : ∀ v : Fin d, G.Reachable ⟨0, hd⟩ v := by
        intro v
        set s0 := (rootLeaves R)[0]'hd
        set sv := (rootLeaves R)[v.val]'v.isLt
        have hs0_anc : H.toForest.IsAncestor R (H.leaf s0) := by
          have hr := (hrl_mem R s0).mp (List.getElem_mem hd); rw [← hr]; exact H.toForest.isAncestor_rootOf _
        have hsv_anc : H.toForest.IsAncestor R (H.leaf sv) := by
          have hr := (hrl_mem R sv).mp (List.getElem_mem v.isLt); rw [← hr]; exact H.toForest.isAncestor_rootOf _
        have hconn := hsub_conn R s0 sv hs0_anc hsv_anc
        have hstep : ∀ a b : Fin D.N,
            Relation.ReflTransGen
              (fun a b : Fin D.N =>
                ∃ v : Fin H.K, H.toForest.IsAncestor R v ∧ H.isInternal v = true ∧
                  ∃ lk ∈ tLinks v, (lk.x = a ∧ lk.y = b) ∨ (lk.y = a ∧ lk.x = b)) a b →
            ∀ (ia ib : Fin d), (rootLeaves R)[ia.val] = a → (rootLeaves R)[ib.val] = b →
              G.Reachable ia ib := by
          intro a b hr
          induction hr with
          | refl =>
            intro ia ib ha hb
            have heq : ia = ib := by
              ext; have h1 := hleafIdx_s R ia.val ia.isLt; have h2 := hleafIdx_s R ib.val ib.isLt
              rw [ha] at h1; rw [hb] at h2; omega
            subst heq; exact G.reachable_refl ia
          | @tail mid b' _ hst ih =>
            intro ia ib ha hb
            obtain ⟨C, hRC, hCInt, lk, hlk_C, hdir⟩ := hst
            have hC_root : H.toForest.rootOf C = R := by
              rw [H.toForest.rootOf_eq_of_isAncestor hRC]
              unfold RootedForest.rootOf RootedForest.ancestorAt
              simp only [OrderedHierarchy.toForest_depth, H.depth_root R hR]; simp
            have hlk_R : lk ∈ rootLinks R := (hrl_links_mem R lk).mpr ⟨C, hC_root, hlk_C⟩
            have hlca_lk := ((ht_spec C).2 hCInt).2.1 lk hlk_C |>.2
            have hanc_x := (H.toForest.lca_is_common_ancestor hlca_lk).1
            have hanc_y := (H.toForest.lca_is_common_ancestor hlca_lk).2
            have hx_R : lk.x ∈ rootLeaves R := by
              rw [hrl_mem, H.toForest.rootOf_eq_of_isAncestor hanc_x, hC_root]
            have hy_R : lk.y ∈ rootLeaves R := by
              rw [hrl_mem, H.toForest.rootOf_eq_of_isAncestor hanc_y, hC_root]
            have hmid_R : mid ∈ rootLeaves R := by
              rcases hdir with ⟨hm1, _⟩ | ⟨hm2, _⟩
              · rw [← hm1]; exact hx_R
              · rw [← hm2]; exact hy_R
            obtain ⟨im, him_eq, him_idx⟩ := hidx_of mid hmid_R
            have hrm := ih ia im ha him_eq
            have hidx_b : leafIdx b' = ib.val := by rw [← hb]; exact hleafIdx_s R ib.val ib.isLt
            have hedge : ib ∈ G.adj im := by
              rcases hdir with ⟨hx_mid, hy_b⟩ | ⟨hy_mid, hx_b⟩
              · have h1lt : leafIdx lk.x < d := by rw [hx_mid, him_idx]; exact im.isLt
                have h2lt : leafIdx lk.y < d := by rw [hy_b, hidx_b]; exact ib.isLt
                have hq := (hqspec.2.2.1 lk hlk_R h1lt h2lt).1
                have h1 : (⟨leafIdx lk.x, h1lt⟩ : Fin d) = im := by apply Fin.ext; dsimp only; rw [hx_mid, him_idx]
                have h2 : (⟨leafIdx lk.y, h2lt⟩ : Fin d) = ib := by apply Fin.ext; dsimp only; rw [hy_b, hidx_b]
                rw [h1, h2] at hq; exact hq
              · have h1lt : leafIdx lk.x < d := by rw [hx_b, hidx_b]; exact ib.isLt
                have h2lt : leafIdx lk.y < d := by rw [hy_mid, him_idx]; exact im.isLt
                have hq := (hqspec.2.2.1 lk hlk_R h1lt h2lt).2
                have h1 : (⟨leafIdx lk.x, h1lt⟩ : Fin d) = ib := by apply Fin.ext; dsimp only; rw [hx_b, hidx_b]
                have h2 : (⟨leafIdx lk.y, h2lt⟩ : Fin d) = im := by apply Fin.ext; dsimp only; rw [hy_mid, him_idx]
                rw [h1, h2] at hq; exact hq
            exact G.reachable_step hrm hedge
        exact hstep s0 sv hconn ⟨0, hd⟩ v rfl rfl
      have hloc_val : ∀ x ∈ rootLeaves R,
          let loc := (buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val
          ∃ i : Fin d, (rootLeaves R)[i.val] = x ∧ leafIdx x = i.val ∧
            loc.1 x = (res.parent i).map (fun p => (rootLeaves R)[p.val]'p.isLt) ∧
            loc.2.1 x = match res.parent i with
              | none => 0
              | some p => match qw.2 p i with | none => 0 | some lk => lk.weight := by
        intro x hx
        obtain ⟨i, hi_eq, hi_idx⟩ := hidx_of x hx
        have hilt : leafIdx x < d := by rw [hi_idx]; exact i.isLt
        have hfin_eq : (⟨leafIdx x, hilt⟩ : Fin d) = i := by apply Fin.ext; dsimp only; exact hi_idx
        refine ⟨i, hi_eq, hi_idx, ?_, ?_⟩
        · unfold buildRootTree
          simp only [d, hd, ↓reduceDIte, compBindWith_val, Comp.emitN_val, hilt, hfin_eq]
          cases res.parent i <;> rfl
        · unfold buildRootTree
          simp only [d, hd, ↓reduceDIte, compBindWith_val, Comp.emitN_val, hilt, hfin_eq]
          cases res.parent i <;> rfl
      refine ⟨hd, ?_, ?_, ?_⟩
      · refine ⟨(rootLeaves R)[0]'hd, List.getElem_mem hd, ?_, ?_⟩
        · obtain ⟨i, hi_eq, _, h1, _⟩ := hloc_val _ (List.getElem_mem hd)
          have hi0 : i = ⟨0, hd⟩ := by
            apply Fin.ext; dsimp only
            have h0 := hleafIdx_s R 0 hd
            have hi := hleafIdx_s R i.val i.isLt
            rw [hi_eq] at hi; omega
          rw [h1, hi0, hbfs.2.2.2.1]; rfl
        · intro x hx hne
          obtain ⟨i, hi_eq, _, h1, _⟩ := hloc_val x hx
          have hi_ne : i ≠ ⟨0, hd⟩ := fun heq => hne (by rw [← hi_eq, heq])
          rw [h1, Option.isSome_map]
          exact (hbfs.2.2.2.2.1 i hi_ne).mpr (hall_reach i)
      · obtain ⟨bdep, hbdep⟩ := hbfs.2.2.2.2.2
        refine ⟨fun x => if hi : leafIdx x < d then bdep ⟨leafIdx x, hi⟩ else 0, ?_⟩
        intro x p hx hp
        obtain ⟨i, hi_eq, hi_idx, h1, h2⟩ := hloc_val x hx
        rw [h1] at hp
        cases hrp : res.parent i with
        | none => rw [hrp, Option.map_none] at hp; cases hp
        | some pi =>
          rw [hrp] at hp; simp only [Option.map_some, Option.some.injEq] at hp
          have hp_mem : p ∈ rootLeaves R := hp ▸ List.getElem_mem pi.isLt
          have hp_idx : leafIdx p = pi.val := by rw [← hp]; exact hleafIdx_s R pi.val pi.isLt
          obtain ⟨hadj, hlt⟩ := hbdep i pi hrp
          obtain ⟨lk, hlk_R, hqw_eq, hends⟩ := hqspec.2.1 pi i hadj
          have hlk_in_R : lk.x ∈ rootLeaves R ∧ lk.y ∈ rootLeaves R := by
            obtain ⟨C, hCR, hlkC⟩ := (hrl_links_mem R lk).mp hlk_R
            have hCI : H.isInternal C = true := by
              cases hci : H.isInternal C with
              | true => rfl
              | false => rw [(ht_spec C).1 hci] at hlkC; exact absurd hlkC List.not_mem_nil
            have hlca := ((ht_spec C).2 hCI).2.1 lk hlkC |>.2
            have ha := H.toForest.lca_is_common_ancestor hlca
            exact ⟨(hrl_mem R lk.x).mpr (by rw [H.toForest.rootOf_eq_of_isAncestor ha.1, hCR]),
                   (hrl_mem R lk.y).mpr (by rw [H.toForest.rootOf_eq_of_isAncestor ha.2, hCR])⟩
          have huniq_leaf : ∀ y ∈ rootLeaves R, ∀ j : Fin d, leafIdx y = j.val → y = (rootLeaves R)[j.val] := by
            intro y hy j hj; obtain ⟨j', hj'_eq, hj'_idx⟩ := hidx_of y hy
            have hjeq : j' = j := Fin.ext (by omega)
            subst hjeq; exact hj'_eq.symm
          refine ⟨hp_mem, ?_, lk, hlk_R, ?_, ?_⟩
          · have hpi_lt : pi.val < d := pi.isLt
            simp only [hp_idx, hi_idx, hpi_lt, i.isLt, ↓reduceDIte, Fin.eta]; exact hlt
          · rw [h2, hrp]; dsimp only [qw]; rw [hqw_eq]
          · rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · left
              exact ⟨(huniq_leaf lk.x hlk_in_R.1 pi e1).trans hp,
                     (huniq_leaf lk.y hlk_in_R.2 i e2).trans hi_eq⟩
            · right
              exact ⟨(huniq_leaf lk.y hlk_in_R.2 pi e1).trans hp,
                     (huniq_leaf lk.x hlk_in_R.1 i e2).trans hi_eq⟩
      · intro x hx hnone
        obtain ⟨i, _, _, h1, h2⟩ := hloc_val x hx
        rw [h1] at hnone
        cases hrp : res.parent i with
        | none => rw [h2, hrp]
        | some _ => rw [hrp] at hnone; simp at hnone
    -- Connect `fw` (result of `buildAllRootTrees`) to each root's `buildRootTree`!
    have hfw_eq : ∀ R : Fin H.K, H.parent R = none → ∀ x ∈ rootLeaves R,
        fw.1 x = (buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val.1 x ∧
        fw.2 x = (buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val.2.1 x := by
      have hroots_nd : roots.Nodup := (List.nodup_finRange H.K).filter _
      have hgen_inner : ∀ (st : (Fin D.N → Option (Fin D.N)) × (Fin D.N → ℝ))
          (loc : (Fin D.N → Option (Fin D.N)) × (Fin D.N → ℝ) × (Fin D.N → ℕ))
          (xs : List (Fin D.N)),
          let out := (Comp.foldlM (fun acc x =>
            Comp.emitN .arrayWrite 2
              (Function.update acc.1 x (loc.1 x), Function.update acc.2 x (loc.2.1 x))) st xs).val
          (∀ x ∈ xs, out.1 x = loc.1 x ∧ out.2 x = loc.2.1 x) ∧
          (∀ x, x ∉ xs → out.1 x = st.1 x ∧ out.2 x = st.2 x) := by
        intro st loc xs
        induction xs generalizing st with
        | nil => simp [Comp.foldlM]
        | cons y rest ih =>
          simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.emitN_val]
          have hrec := ih (Function.update st.1 y (loc.1 y), Function.update st.2 y (loc.2.1 y))
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hxr
            · by_cases hxr' : x ∈ rest
              · exact hrec.1 x hxr'
              · have := hrec.2 x hxr'; simpa using this
            · exact hrec.1 x hxr
          · have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
            have hxr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
            have := hrec.2 x hxr; simpa [Function.update_of_ne hxy] using this
      have hgen_outer : ∀ (rs : List (Fin H.K)) (st : (Fin D.N → Option (Fin D.N)) × (Fin D.N → ℝ)),
          rs.Nodup →
          let out := (Comp.foldlM (fun acc R =>
            Comp.bind (buildRootTree (rootLeaves R) leafIdx (rootLinks R)) fun loc =>
              Comp.foldlM (fun acc' x =>
                Comp.emitN .arrayWrite 2
                  (Function.update acc'.1 x (loc.1 x), Function.update acc'.2 x (loc.2.1 x)))
                acc (rootLeaves R)) st rs).val
          (∀ R ∈ rs, ∀ x ∈ rootLeaves R,
            out.1 x = (buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val.1 x ∧
            out.2 x = (buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val.2.1 x) ∧
          (∀ R, R ∉ rs → ∀ x ∈ rootLeaves R, out.1 x = st.1 x ∧ out.2 x = st.2 x) := by
        intro rs
        induction rs with
        | nil => intro st _; rw [SSSP.Primitives.Fold.nil_val]; exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
        | cons R0 rest ih =>
          intro st hnd_r
          obtain ⟨hR0_not, hrest_nd⟩ := List.nodup_cons.mp hnd_r
          simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
          set loc0 := (buildRootTree (rootLeaves R0) leafIdx (rootLinks R0)).val
          have hin := hgen_inner st loc0 (rootLeaves R0)
          have hrec := ih (Comp.foldlM (fun acc' x =>
            Comp.emitN .arrayWrite 2
              (Function.update acc'.1 x (loc0.1 x), Function.update acc'.2 x (loc0.2.1 x)))
            st (rootLeaves R0)).val hrest_nd
          refine ⟨fun R hR x hx => ?_, fun R hR x hx => ?_⟩
          · rcases List.mem_cons.mp hR with rfl | hRr
            · have := hrec.2 R hR0_not x hx
              rw [this.1, this.2]; exact hin.1 x hx
            · exact hrec.1 R hRr x hx
          · have hRR0 : R ≠ R0 := fun h => hR (h ▸ List.mem_cons_self ..)
            have hRr : R ∉ rest := fun h => hR (List.mem_cons_of_mem _ h)
            have h1 := hrec.2 R hRr x hx
            have h2 := hin.2 x (hrl_disj R R0 x hRR0 hx)
            exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      intro R hR x hx
      have hmem_R : R ∈ roots := by simp [roots, List.mem_finRange, hR]
      rw [hfw]
      exact (hgen_outer roots (fun _ => none, fun _ => 0) hroots_nd).1 R hmem_R x hx
    -- Global acyclicity of `fw.1`!
    have hfw_acyc : ∃ wdep : Fin D.N → ℕ, ∀ x p, fw.1 x = some p → wdep p < wdep x := by
      let wdep : Fin D.N → ℕ := fun x =>
        let R := H.toForest.rootOf (H.leaf x)
        if hR : H.parent R = none then
          Classical.choose (hroot_bfs_spec R hR).2.2.1 x
        else 0
      refine ⟨wdep, fun x p hp => ?_⟩
      set R := H.toForest.rootOf (H.leaf x)
      have hR : H.parent R = none := H.toForest.parent_rootOf (H.leaf x)
      have hxR : x ∈ rootLeaves R := (hrl_mem R x).mpr rfl
      have hloc_x := hfw_eq R hR x hxR
      rw [hloc_x.1] at hp
      have hspec := Classical.choose_spec (hroot_bfs_spec R hR).2.2.1 x p hxR hp
      have hpR : H.toForest.rootOf (H.leaf p) = R := (hrl_mem R p).mp hspec.1
      have hR_p : H.parent (H.toForest.rootOf (H.leaf p)) = none := hpR ▸ hR
      have hR_x : H.parent (H.toForest.rootOf (H.leaf x)) = none := hR
      dsimp only [wdep]
      simp only [hR_p, hR_x, ↓reduceDIte]
      have hch_eq : ∀ R1 R2 (h1 : H.parent R1 = none) (h2 : H.parent R2 = none), R1 = R2 →
          Classical.choose (hroot_bfs_spec R1 h1).2.2.1 =
          Classical.choose (hroot_bfs_spec R2 h2).2.2.1 := by
        rintro R1 _ h1 h2 rfl; rfl
      rw [hch_eq _ _ hR_p hR_x hpR]
      exact hspec.2.1
    let F : RootedForest D.N := rootedForestOfAcyclic fw.1 hfw_acyc
    have hF_par : F.parent = fw.1 := rfl
    -- Exact bijection between F-edges and `allLinks`!
    have hF_edge_spec : ∀ x p, F.parent x = some p →
        ∃ C : Fin H.K, H.isInternal C = true ∧
        ∃ lk ∈ tLinks C, fw.2 x = lk.weight ∧
          ((lk.x = p ∧ lk.y = x) ∨ (lk.y = p ∧ lk.x = x)) := by
      intro x p hp
      set R := H.toForest.rootOf (H.leaf x)
      have hR : H.parent R = none := H.toForest.parent_rootOf (H.leaf x)
      have hxR : x ∈ rootLeaves R := (hrl_mem R x).mpr rfl
      have hloc_x := hfw_eq R hR x hxR
      rw [hF_par, hloc_x.1] at hp
      have hspec := Classical.choose_spec (hroot_bfs_spec R hR).2.2.1 x p hxR hp
      obtain ⟨lk, hlk_R, hw_eq, hends⟩ := hspec.2.2
      obtain ⟨C, _, hlkC⟩ := (hrl_links_mem R lk).mp hlk_R
      have hCI : H.isInternal C = true := by
        cases hci : H.isInternal C with
        | true => rfl
        | false => rw [(ht_spec C).1 hci] at hlkC; exact absurd hlkC List.not_mem_nil
      exact ⟨C, hCI, lk, hlkC, hloc_x.2.trans hw_eq, hends⟩
    Comp.pure
      { depthOrd := depthOrd
        depthOrd_perm := hdo_perm
        depthOrd_sorted := hdo_sort
        rootOfArr := rootOfArr
        rootOfArr_eq := hrof_eq
        ch := ch
        ch_mem := hch_m
        ch_nd := hch_n
        treeLinks := tLinks
        treeLinks_leaf := fun u hu => (ht_spec u).1 hu
        treeLinks_len := fun C hC => ((ht_spec C).2 hC).1
        treeLinks_bound := fun C hC => ((ht_spec C).2 hC).2.1
        F := F
        fWeight := fw.2
        fWeight_nonneg := fun x => by
          set R := H.toForest.rootOf (H.leaf x)
          have hR : H.parent R = none := H.toForest.parent_rootOf (H.leaf x)
          have hxR : x ∈ rootLeaves R := (hrl_mem R x).mpr rfl
          cases hp : F.parent x with
          | none =>
            have hloc_x := hfw_eq R hR x hxR
            rw [hF_par, hloc_x.1] at hp
            rw [hloc_x.2, (hroot_bfs_spec R hR).2.2.2 x hxR hp]
          | some p =>
            obtain ⟨_, _, lk, _, hw_eq, _⟩ := hF_edge_spec x p hp
            rw [hw_eq]; exact lk.weight_nonneg
        fWeight_root := fun x hx => by
          set R := H.toForest.rootOf (H.leaf x)
          have hR : H.parent R = none := H.toForest.parent_rootOf (H.leaf x)
          have hxR : x ∈ rootLeaves R := (hrl_mem R x).mpr rfl
          have hloc_x := hfw_eq R hR x hxR
          rw [hF_par, hloc_x.1] at hx
          rw [hloc_x.2, (hroot_bfs_spec R hR).2.2.2 x hxR hx]
        fWeight_certified := fun x p hp => by
          obtain ⟨_, _, lk, _, hw_eq, hends⟩ := hF_edge_spec x p hp
          rw [hw_eq]
          rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [phys.dist_comm]; exact lk.certified
          · exact lk.certified
        fSubtree_spec := by
          -- Pigeonhole bijection between F-edges and indexed `allLinks`!
          let allFlat : List (Fin H.K × PhysLink D) :=
            (List.finRange H.K).flatMap fun C => (tLinks C).map fun lk => (C, lk)
          have hallFlat_len : allFlat.length +
              (Finset.univ.filter fun u : Fin H.K => H.parent u = none).card = D.N := by
            have hflat : allFlat.length = ∑ C : Fin H.K, (tLinks C).length := by
              dsimp only [allFlat]
              rw [List.length_flatMap, ← Fin.sum_univ_def]
              simp [List.sum_ofFn, List.length_map]
            rw [hflat]
            have hsum_int : (∑ C : Fin H.K, (tLinks C).length) =
                ∑ C ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
                  ((Finset.univ.filter fun c : Fin H.K => H.parent c = some C).card - 1) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin H.K => H.isInternal u = true)]
              have hzero : ∑ C ∈ Finset.univ.filter (fun u : Fin H.K => ¬ H.isInternal u = true),
                  (tLinks C).length = 0 := Finset.sum_eq_zero fun C hC => by
                rw [(ht_spec C).1 (Bool.eq_false_iff.mpr (Finset.mem_filter.mp hC).2)]; rfl
              rw [hzero, add_zero]
              apply Finset.sum_congr rfl; intro C hC
              rw [((ht_spec C).2 (Finset.mem_filter.mp hC).2).1]; congr 1
              rw [← List.toFinset_card_of_nodup (hch_n C)]; congr 1; ext c; simp [hch_m]
            rw [hsum_int]; exact H.card_counts.2.2.1
          -- Count F-roots = #H-roots
          have hF_roots_card : (Finset.univ.filter fun x : Fin D.N => F.parent x = none).card =
              (Finset.univ.filter fun u : Fin H.K => H.parent u = none).card := by
            have hbij : ∀ R ∈ Finset.univ.filter (fun u : Fin H.K => H.parent u = none),
                ∃! x : Fin D.N, H.toForest.rootOf (H.leaf x) = R ∧ F.parent x = none := by
              intro R hR
              have hRp : H.parent R = none := (Finset.mem_filter.mp hR).2
              obtain ⟨s, hsR, hs_none, hs_uniq⟩ := (hroot_bfs_spec R hRp).2.1
              refine ⟨s, ⟨(hrl_mem R s).mp hsR, by rw [hF_par, (hfw_eq R hRp s hsR).1, hs_none]⟩, ?_⟩
              intro y ⟨hyR, hy_none⟩
              by_contra hys
              have hy_in : y ∈ rootLeaves R := (hrl_mem R y).mpr hyR
              have hsome := hs_uniq y hy_in hys
              rw [hF_par, (hfw_eq R hRp y hy_in).1] at hy_none
              rw [hy_none] at hsome; simp at hsome
            refine Finset.card_bij (fun x _ => H.toForest.rootOf (H.leaf x)) ?_ ?_ ?_
            · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.parent_rootOf _⟩
            · intro x1 hx1 x2 hx2 heq
              have h1 := (Finset.mem_filter.mp hx1).2
              have h2 := (Finset.mem_filter.mp hx2).2
              have hR : H.toForest.rootOf (H.leaf x1) ∈ Finset.univ.filter (fun u : Fin H.K => H.parent u = none) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.parent_rootOf _⟩
              obtain ⟨s, _, hs_u⟩ := hbij _ hR
              exact (hs_u x1 ⟨rfl, h1⟩).trans (hs_u x2 ⟨heq.symm, h2⟩).symm
            · intro R hR
              obtain ⟨s, ⟨hsR, hs_none⟩, _⟩ := hbij R hR
              exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_none⟩, hsR⟩
          set nonRoots := Finset.univ.filter (fun x : Fin D.N => (F.parent x).isSome)
          have hnonRoots_card : nonRoots.card = allFlat.length := by
            have hdisj : Disjoint nonRoots (Finset.univ.filter fun x : Fin D.N => F.parent x = none) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              simp only [nonRoots, Finset.mem_filter] at h1 h2; rw [h2.2] at h1; simp at h1
            have hunion : nonRoots ∪ (Finset.univ.filter fun x : Fin D.N => F.parent x = none) = Finset.univ := by
              ext x; simp only [nonRoots, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases F.parent x <;> simp
            have htot : nonRoots.card + (Finset.univ.filter fun x : Fin D.N => F.parent x = none).card = D.N := by
              rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
            omega
          -- Map each non-root x of F to an index in Fin allFlat.length
          have hex_idx : ∀ x : Fin D.N, ∀ p, F.parent x = some p →
              ∃ i : Fin allFlat.length,
                fw.2 x = (allFlat[i.val]'i.isLt).2.weight ∧
                H.toForest.lca (H.leaf (allFlat[i.val]'i.isLt).2.x) (H.leaf (allFlat[i.val]'i.isLt).2.y) =
                  some (allFlat[i.val]'i.isLt).1 ∧
                (((allFlat[i.val]'i.isLt).2.x = p ∧ (allFlat[i.val]'i.isLt).2.y = x) ∨
                 ((allFlat[i.val]'i.isLt).2.y = p ∧ (allFlat[i.val]'i.isLt).2.x = x)) := by
            intro x p hp
            obtain ⟨C, hCI, lk, hlkC, hw_eq, hends⟩ := hF_edge_spec x p hp
            have hmem : (C, lk) ∈ allFlat := by
              dsimp only [allFlat]; rw [List.mem_flatMap]
              exact ⟨C, List.mem_finRange C, List.mem_map.mpr ⟨lk, hlkC, rfl⟩⟩
            obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
            refine ⟨⟨j, hj⟩, ?_, ?_, ?_⟩
            · rw [hj_eq]; exact hw_eq
            · rw [hj_eq]; exact ((ht_spec C).2 hCI).2.1 lk hlkC |>.2
            · rw [hj_eq]; exact hends
          let edgeMap : (x : Fin D.N) → x ∈ nonRoots → Fin allFlat.length := fun x hx =>
            let hsome := (Finset.mem_filter.mp hx).2
            let p := Option.get (F.parent x) hsome
            Classical.choose (hex_idx x p (Option.some_get hsome).symm)
          have hedgeMap_spec : ∀ (x : Fin D.N) (hx : x ∈ nonRoots),
              let i := edgeMap x hx
              let p := Option.get (F.parent x) (Finset.mem_filter.mp hx).2
              fw.2 x = (allFlat[i.val]'i.isLt).2.weight ∧
              H.toForest.lca (H.leaf (allFlat[i.val]'i.isLt).2.x) (H.leaf (allFlat[i.val]'i.isLt).2.y) =
                some (allFlat[i.val]'i.isLt).1 ∧
              (((allFlat[i.val]'i.isLt).2.x = p ∧ (allFlat[i.val]'i.isLt).2.y = x) ∨
               ((allFlat[i.val]'i.isLt).2.y = p ∧ (allFlat[i.val]'i.isLt).2.x = x)) :=
            fun x hx => Classical.choose_spec (hex_idx x _ (Option.some_get (Finset.mem_filter.mp hx).2).symm)
          -- Injectivity of edgeMap: two distinct x1, x2 cannot share the same undirected edge!
          have hedgeMap_inj : ∀ x1 hx1 x2 hx2, edgeMap x1 hx1 = edgeMap x2 hx2 → x1 = x2 := by
            intro x1 hx1 x2 hx2 heq
            set p1 := Option.get (F.parent x1) (Finset.mem_filter.mp hx1).2
            set p2 := Option.get (F.parent x2) (Finset.mem_filter.mp hx2).2
            have hp1 : F.parent x1 = some p1 := (Option.some_get _).symm
            have hp2 : F.parent x2 = some p2 := (Option.some_get _).symm
            have h1 := (hedgeMap_spec x1 hx1).2.2
            have h2 := (hedgeMap_spec x2 hx2).2.2
            rw [heq] at h1
            rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
            · exact hb1.symm.trans hb2
            · exfalso
              have hxp1 : x1 = p2 := hb1.symm.trans ha2
              have hxp2 : x2 = p1 := hb2.symm.trans ha1
              have hd1 := F.depth_parent x1 p1 hp1
              have hd2 := F.depth_parent x2 p2 hp2
              rw [← hxp2] at hd1; rw [← hxp1] at hd2; omega
            · exfalso
              have hxp1 : x1 = p2 := hb1.symm.trans ha2
              have hxp2 : x2 = p1 := hb2.symm.trans ha1
              have hd1 := F.depth_parent x1 p1 hp1
              have hd2 := F.depth_parent x2 p2 hp2
              rw [← hxp2] at hd1; rw [← hxp1] at hd2; omega
            · exact hb1.symm.trans hb2
          -- Surjectivity by pigeonhole (nonRoots.card = allFlat.length)!
          have hedgeMap_surj : ∀ i : Fin allFlat.length, ∃ x, ∃ hx : x ∈ nonRoots, edgeMap x hx = i := by
            let img := nonRoots.attach.image (fun x => edgeMap x.1 x.2)
            have himg_card : img.card = allFlat.length := by
              rw [Finset.card_image_of_injective]
              · rw [Finset.card_attach, hnonRoots_card]
              · intro a b hab; exact Subtype.ext (hedgeMap_inj a.1 a.2 b.1 b.2 hab)
            have himg_univ : img = Finset.univ :=
              Finset.eq_univ_of_card img (by rw [himg_card, Fintype.card_fin])
            intro i
            have hi : i ∈ img := by rw [himg_univ]; exact Finset.mem_univ i
            obtain ⟨⟨x, hx⟩, _, heq⟩ := Finset.mem_image.mp hi
            exact ⟨x, hx, heq⟩
          -- Every link in tLinks v is an undirected F-edge!
          have hlink_is_F_edge : ∀ (v : Fin H.K) (lk : PhysLink D), lk ∈ tLinks v →
              (F.parent lk.x = some lk.y ∨ F.parent lk.y = some lk.x) := by
            intro v lk hlk
            have hmem : (v, lk) ∈ allFlat := by
              dsimp only [allFlat]; rw [List.mem_flatMap]
              exact ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨lk, hlk, rfl⟩⟩
            obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
            obtain ⟨x, hx, hmap⟩ := hedgeMap_surj ⟨j, hj⟩
            have hsp := (hedgeMap_spec x hx).2.2
            rw [hmap] at hsp; simp only [hj_eq] at hsp
            have hp : F.parent x = some (Option.get (F.parent x) (Finset.mem_filter.mp hx).2) :=
              (Option.some_get _).symm
            rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · right; rw [h2, h1]; exact hp
            · left; rw [h1, h2]; exact hp
          -- Now prove fSubtree_spec for any node u : Fin H.K!
          intro u
          set S_u := Finset.univ.filter (fun x : Fin D.N => H.toForest.IsAncestor u (H.leaf x))
          obtain ⟨x0, hx0⟩ := H.exists_leaf_below u
          have hS_ne : S_u.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
          have hS_conn : ∀ x ∈ S_u, ∀ y ∈ S_u,
              Relation.ReflTransGen
                (fun a b : Fin D.N => a ∈ S_u ∧ b ∈ S_u ∧ (F.parent a = some b ∨ F.parent b = some a)) x y := by
            intro x hx y hy
            have hc := hsub_conn u x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
            exact rtg_mono (fun a b ⟨v, huv, hvI, lk, hlk, hdir⟩ => by
              have hlca := ((ht_spec v).2 hvI).2.1 lk hlk |>.2
              have ha_v := H.toForest.lca_is_common_ancestor hlca
              have hx_S : lk.x ∈ S_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.isAncestor_trans huv ha_v.1⟩
              have hy_S : lk.y ∈ S_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.isAncestor_trans huv ha_v.2⟩
              have hf := hlink_is_F_edge v lk hlk
              rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hx_S, hy_S, hf⟩
              · exact ⟨hy_S, hx_S, hf.symm⟩) hc
          obtain ⟨r, hrS, hr_anc, hr_par⟩ := connected_subset_has_subtree_root F S_u hS_ne hS_conn
          refine ⟨r, (Finset.mem_filter.mp hrS).2,
            fun x hx => hr_anc x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩),
            fun x p hx hne hp => (Finset.mem_filter.mp (hr_par x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) hne p hp)).2,
            ?_⟩
          -- Bound sum of fWeight over S_u \ {r} using injectivity of edgeMap into allFlat!
          set E_u := Finset.univ.filter (fun x : Fin D.N => H.toForest.IsAncestor u (H.leaf x) ∧ x ≠ r)
          have hE_sub : E_u ⊆ nonRoots := by
            intro x hx
            obtain ⟨hux, hxr⟩ := (Finset.mem_filter.mp hx).2
            have hrx := hr_anc x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩)
            have hlt : F.depth r < F.depth x := by
              rcases lt_or_eq_of_le hrx.1 with h | h
              · exact h
              · exfalso; apply hxr
                have := hrx.2; rw [h, F.ancestorAt_depth] at this; exact this
            cases hp : F.parent x with
            | none => have := F.depth_root x hp; omega
            | some p => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩
          -- Sum over E_u = sum over image indices in Fin allFlat.length
          set I_u := E_u.attach.image (fun x => edgeMap x.1 (hE_sub x.2))
          have hsum_eq : (∑ x ∈ E_u, fw.2 x) = ∑ i ∈ I_u, (allFlat[i.val]'i.isLt).2.weight := by
            rw [← Finset.sum_attach E_u fw.2]
            rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext (hedgeMap_inj a.1 (hE_sub a.2) b.1 (hE_sub b.2) hab))]
            refine Finset.sum_congr rfl fun x _ => ?_
            exact (hedgeMap_spec x.1 (hE_sub x.2)).1
          rw [hsum_eq]
          set J_u := Finset.univ.filter (fun i : Fin allFlat.length =>
            H.toForest.IsAncestor u (allFlat[i.val]'i.isLt).1)
          have hIJ : I_u ⊆ J_u := by
            intro i hi
            obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hi
            have hsp := hedgeMap_spec x (hE_sub hx)
            obtain ⟨hux, hxr⟩ := (Finset.mem_filter.mp hx).2
            set p := Option.get (F.parent x) (Finset.mem_filter.mp (hE_sub hx)).2
            have hp : F.parent x = some p := (Option.some_get _).symm
            have hup : H.toForest.IsAncestor u (H.leaf p) :=
              (Finset.mem_filter.mp (hr_par x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩) hxr p hp)).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hsp.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact H.toForest.lca_isAncestor_of_common hsp.2.1 (by rw [h1]; exact hup) (by rw [h2]; exact hux)
            · exact H.toForest.lca_isAncestor_of_common hsp.2.1 (by rw [h2]; exact hux) (by rw [h1]; exact hup)
          have hle_J : (∑ i ∈ I_u, (allFlat[i.val]'i.isLt).2.weight) ≤
              ∑ i ∈ J_u, (allFlat[i.val]'i.isLt).2.weight :=
            Finset.sum_le_sum_of_subset_of_nonneg hIJ fun i _ _ => (allFlat[i.val]'i.isLt).2.weight_nonneg
          refine hle_J.trans (le_of_eq ?_)
          -- Relate ∑_{i ∈ J_u} weight to ∑_{v below u internal} (tLinks v).map weight |>.sum
          have hJ_sum : (∑ i ∈ J_u, (allFlat[i.val]'i.isLt).2.weight) =
              ((allFlat.filter fun p => decide (H.toForest.IsAncestor u p.1)).map fun p => p.2.weight).sum := by
            have h1 : (∑ i ∈ J_u, (allFlat[i.val]'i.isLt).2.weight) =
                ∑ i : Fin allFlat.length,
                  if H.toForest.IsAncestor u (allFlat[i.val]'i.isLt).1 then (allFlat[i.val]'i.isLt).2.weight else 0 := by
              rw [Finset.sum_filter]
            rw [h1]
            have hlist : ∀ (l : List (Fin H.K × PhysLink D)),
                (∑ i : Fin l.length, if H.toForest.IsAncestor u (l[i.val]'i.isLt).1 then (l[i.val]'i.isLt).2.weight else 0) =
                ((l.filter fun p => decide (H.toForest.IsAncestor u p.1)).map fun p => p.2.weight).sum := by
              intro l
              induction l with
              | nil => simp
              | cons a tl iht =>
                change (∑ i : Fin (tl.length + 1),
                  if H.toForest.IsAncestor u ((a :: tl)[i.val]'i.isLt).1 then ((a :: tl)[i.val]'i.isLt).2.weight else 0) = _
                rw [Fin.sum_univ_succ, List.filter_cons]
                simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
                by_cases ha : H.toForest.IsAncestor u a.1
                · simp [ha, iht]
                · simp [ha, iht]
            exact hlist allFlat
          rw [hJ_sum]
          dsimp only [allFlat]
          have hflat_sum : ∀ {α : Type} (l : List α) (f : α → List ℝ),
              (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
            intro α l f; induction l with | nil => simp | cons a tl ih => simp [ih]
          rw [List.filter_flatMap, List.map_flatMap, hflat_sum]
          have hmap_eq : ∀ C : Fin H.K,
              ((((tLinks C).map fun lk => (C, lk)).filter (fun p => decide (H.toForest.IsAncestor u p.1))).map
                fun p => p.2.weight).sum =
              if H.toForest.IsAncestor u C ∧ H.isInternal C = true then ((tLinks C).map (·.weight)).sum else 0 := by
            intro C
            by_cases huC : H.toForest.IsAncestor u C
            · have hf : (((tLinks C).map fun lk => (C, lk)).filter (fun p => decide (H.toForest.IsAncestor u p.1))) =
                  (tLinks C).map fun lk => (C, lk) := by
                rw [List.filter_eq_self]; intro p hp; obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hp; simp [huC]
              rw [hf, List.map_map]
              by_cases hCI : H.isInternal C = true
              · simp [huC, hCI]; rfl
              · have hCF : H.isInternal C = false := Bool.eq_false_iff.mpr hCI
                simp [huC, hCI, (ht_spec C).1 hCF]
            · have hf : (((tLinks C).map fun lk => (C, lk)).filter (fun p => decide (H.toForest.IsAncestor u p.1))) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp; obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hp; simp [huC]
              rw [hf]; simp [huC]
          have hsum_fin : (List.map (fun C =>
              ((((tLinks C).map fun lk => (C, lk)).filter (fun p => decide (H.toForest.IsAncestor u p.1))).map
                fun p => p.2.weight).sum) (List.finRange H.K)).sum =
              ∑ C : Fin H.K, if H.toForest.IsAncestor u C ∧ H.isInternal C = true then
                ((tLinks C).map (·.weight)).sum else 0 := by
            have hcon : List.map (fun C =>
                ((((tLinks C).map fun lk => (C, lk)).filter (fun p => decide (H.toForest.IsAncestor u p.1))).map
                  fun p => p.2.weight).sum) (List.finRange H.K) =
                List.map (fun C => if H.toForest.IsAncestor u C ∧ H.isInternal C = true then
                  ((tLinks C).map (·.weight)).sum else 0) (List.finRange H.K) :=
              List.map_congr_left fun C _ => hmap_eq C
            rw [hcon, ← Fin.sum_univ_def]
          rw [hsum_fin, Finset.sum_filter] }

private theorem selectSpanningForest_cost_le {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (hK : 1 ≤ H.K) :
    (selectSpanningForest H hex).cost ≤ 3600 * treeQueryOverhead * D.N + 100 * treeQueryOverhead * H.links.length := by
  have hK2N : H.K ≤ 2 * D.N := H.K_le_two_mul_N
  unfold selectSpanningForest
  simp only [compBindWith_cost, Comp.emitN_cost, Comp.pure_cost, add_zero]
  set idx := (buildTreeQueries H.toForest).val
  set depthOrd := (sortByDepth H.toForest).val
  set rootOfArr := (computeRootOf H.toForest depthOrd).val
  set recs := (classifyLinks H idx H.links).val
  set buckets := (bucketize H.K (·.lca) recs).val
  set ch := (buildChildren H).val
  set localIdx := (buildGroupLocalIdx ch).val
  set tLinks := (selectAllNodeTreeLinks H ch localIdx buckets (List.finRange H.K)).val
  set rootLeaves := (bucketize H.K (fun x : Fin D.N => rootOfArr (H.leaf x)) (List.finRange D.N)).val
  set leafIdx := (buildGroupLocalIdx rootLeaves).val
  set allLinksWithRoot := (List.finRange H.K).flatMap fun C => (tLinks C).map fun lk => (rootOfArr C, lk)
  set rootLinkPairs := (bucketize H.K Prod.fst allLinksWithRoot).val
  set rootLinks : Fin H.K → List (PhysLink D) := fun R => (rootLinkPairs R).map Prod.snd
  set roots := (List.finRange H.K).filter fun u => decide (H.parent u = none)
  have c1 : (buildTreeQueries H.toForest).cost ≤ 1100 * treeQueryOverhead * (H.K + 1) := buildTreeQueries_cost_le H.toForest
  have c2 : (sortByDepth H.toForest).cost ≤ 14 * H.K := (sortByDepth_spec H.toForest).2.2
  have c3 : (computeRootOf H.toForest depthOrd).cost ≤ 7 * H.K + 1 :=
    (computeRootOf_spec H.toForest depthOrd (sortByDepth_spec H.toForest).1 (sortByDepth_spec H.toForest).2.1).2
  have c4 : (classifyLinks H idx H.links).cost ≤ 55 * treeQueryOverhead * H.links.length := classifyLinks_cost_le H idx H.links
  have hrecs_len : recs.length ≤ H.links.length := classifyLinks_len_le H idx H.links
  have c5 : (bucketize H.K (·.lca) recs).cost ≤ H.K + 7 * recs.length + 1 := bucketize_cost_le H.K _ recs
  have c6 : (buildChildren H).cost ≤ 8 * H.K + 1 := (buildChildren_spec H).2.2
  have hch_m : ∀ p c, c ∈ ch p ↔ H.parent c = some p := (buildChildren_spec H).1
  have hch_n : ∀ p, (ch p).Nodup := (buildChildren_spec H).2.1
  have hch_disj : ∀ p1 p2 c, p1 ≠ p2 → c ∈ ch p1 → c ∉ ch p2 := fun p1 p2 c hne h1 h2 => by
    rw [hch_m] at h1 h2; rw [h1] at h2; exact hne (Option.some.inj h2)
  have hsum_ch : (∑ p : Fin H.K, (ch p).length) ≤ H.K := by
    have hcard : ∀ p : Fin H.K, (ch p).length =
        (Finset.univ.filter fun c : Fin H.K => H.parent c = some p).card := fun p => by
      rw [← List.toFinset_card_of_nodup (hch_n p)]; congr 1; ext c; simp [hch_m]
    simp_rw [hcard]
    have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin H.K)) : Set (Fin H.K))
        (fun p => Finset.univ.filter fun c : Fin H.K => H.parent c = some p) := by
      intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact hne (Option.some.inj h2.2)
    calc ∑ p : Fin H.K, (Finset.univ.filter fun c : Fin H.K => H.parent c = some p).card
        = ((Finset.univ : Finset (Fin H.K)).biUnion _).card := (Finset.card_biUnion hpair).symm
      _ ≤ (Finset.univ : Finset (Fin H.K)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = H.K := by simp
  have c7 : (buildGroupLocalIdx ch).cost ≤ 7 * H.K + 1 := by
    have := (buildGroupLocalIdx_spec ch hch_n hch_disj).2; omega
  have hsum_bkts : (∑ C : Fin H.K, (buckets C).length) = recs.length := bucketize_sum_len H.K _ recs
  have hloc_s : ∀ (p : Fin H.K) (j : ℕ) (hj : j < (ch p).length), localIdx (ch p)[j] = j :=
    (buildGroupLocalIdx_spec ch hch_n hch_disj).1
  have hcl := classifyLinks_spec H hex idx H.links
  have hb_s : ∀ C r, r ∈ buckets C →
      r.lca = C ∧ H.isInternal C = true ∧ r.lk.weight ≤ H.c0 * H.height C ∧
      H.toForest.lca (H.leaf r.lk.x) (H.leaf r.lk.y) = some C ∧
      H.parent r.c1 = some C ∧ H.parent r.c2 = some C ∧ r.c1 ≠ r.c2 ∧
      H.toForest.IsAncestor r.c1 (H.leaf r.lk.x) ∧
      H.toForest.IsAncestor r.c2 (H.leaf r.lk.y) := by
    intro C r hr; rw [bucketize_mem] at hr
    have hs := hcl.1 r hr.1
    exact ⟨hr.2, hr.2 ▸ hs.2.1, hr.2 ▸ hs.2.2.1, hr.2 ▸ hs.2.2.2.1,
      hr.2 ▸ hs.2.2.2.2.1, hr.2 ▸ hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
  have hb_c : ∀ C c1 c2 lk, H.isInternal C = true → lk.weight ≤ H.c0 * H.height C →
      lk ∈ H.links → H.parent c1 = some C → H.parent c2 = some C → c1 ≠ c2 →
      H.isAnc c1 (H.leaf lk.x) → H.isAnc c2 (H.leaf lk.y) →
      ⟨C, c1, c2, lk⟩ ∈ buckets C := fun C c1 c2 lk hI hw hlm hp1 hp2 hne ha1 ha2 => by
    rw [bucketize_mem]; exact ⟨hcl.2 C c1 c2 lk hlm hI hw hp1 hp2 hne ha1 ha2, rfl⟩
  have c8 : (selectAllNodeTreeLinks H ch localIdx buckets (List.finRange H.K)).cost ≤
      17 * H.K + 24 * recs.length := by
    rw [(selectAllNodeTreeLinks_spec H ch localIdx buckets (List.finRange H.K) (List.nodup_finRange H.K)).2]
    have hsum_eq : ((List.finRange H.K).map fun C => (selectNodeTreeLinks H ch localIdx buckets C).cost + 1).sum =
        ∑ C : Fin H.K, ((selectNodeTreeLinks H ch localIdx buckets C).cost + 1) := by
      rw [← Fin.sum_univ_def]
    rw [hsum_eq]
    calc ∑ C : Fin H.K, ((selectNodeTreeLinks H ch localIdx buckets C).cost + 1)
        ≤ ∑ C : Fin H.K, (16 * (ch C).length + 24 * (buckets C).length + 1) := by
            apply Finset.sum_le_sum; intro C _
            have := (selectNodeTreeLinks_spec H ch hch_m hch_n localIdx hloc_s buckets hb_s hb_c C).2.2
            omega
      _ = 16 * (∑ C : Fin H.K, (ch C).length) + 24 * (∑ C : Fin H.K, (buckets C).length) + H.K := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ 17 * H.K + 24 * recs.length := by omega
  have c9 : (bucketize H.K (fun x : Fin D.N => rootOfArr (H.leaf x)) (List.finRange D.N)).cost ≤
      H.K + 7 * D.N + 1 := by
    have := bucketize_cost_le H.K (fun x : Fin D.N => rootOfArr (H.leaf x)) (List.finRange D.N)
    rw [List.length_finRange] at this; omega
  have hsum_rl : (∑ R : Fin H.K, (rootLeaves R).length) = D.N := by
    have := bucketize_sum_len H.K (fun x : Fin D.N => rootOfArr (H.leaf x)) (List.finRange D.N)
    rw [List.length_finRange] at this; exact this
  have hrl_nd : ∀ R, (rootLeaves R).Nodup := bucketize_nodup _ _ _ (List.nodup_finRange D.N)
  have hrl_disj : ∀ R1 R2 x, R1 ≠ R2 → x ∈ rootLeaves R1 → x ∉ rootLeaves R2 := fun R1 R2 x hne h1 h2 => by
    rw [bucketize_mem] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have c10 : (buildGroupLocalIdx rootLeaves).cost = 2 * D.N + 5*H.K + 1 := by
    rw [(buildGroupLocalIdx_spec rootLeaves hrl_nd hrl_disj).2, hsum_rl]; omega
  have hall_len : allLinksWithRoot.length ≤ D.N := by
    have hflat : allLinksWithRoot.length = ∑ C : Fin H.K, (tLinks C).length := by
      dsimp only [allLinksWithRoot]
      rw [List.length_flatMap, ← Fin.sum_univ_def]; simp [List.sum_ofFn, List.length_map]
    rw [hflat]
    have hle : ∀ C : Fin H.K, (tLinks C).length ≤ (ch C).length := fun C => by
      have ht := (selectAllNodeTreeLinks_spec H ch localIdx buckets (List.finRange H.K)
        (List.nodup_finRange H.K)).1 C (List.mem_finRange C)
      dsimp only [tLinks]; rw [ht]
      have hs := selectNodeTreeLinks_spec H ch hch_m hch_n localIdx hloc_s buckets hb_s hb_c C
      by_cases hI : H.isInternal C = true
      · have := (hs.2.1 hI).1; omega
      · rw [hs.1 (Bool.eq_false_iff.mpr hI)]; simp
    have hsum_int : (∑ C : Fin H.K, (tLinks C).length) ≤ D.N := by
      have hcard : ∀ C : Fin H.K, (tLinks C).length =
          if H.isInternal C = true then ((Finset.univ.filter fun c : Fin H.K => H.parent c = some C).card - 1) else 0 := by
        intro C
        have ht := (selectAllNodeTreeLinks_spec H ch localIdx buckets (List.finRange H.K)
          (List.nodup_finRange H.K)).1 C (List.mem_finRange C)
        dsimp only [tLinks]; rw [ht]
        have hs := selectNodeTreeLinks_spec H ch hch_m hch_n localIdx hloc_s buckets hb_s hb_c C
        by_cases hI : H.isInternal C = true
        · simp only [hI, ↓reduceIte, (hs.2.1 hI).1]; congr 1
          rw [← List.toFinset_card_of_nodup (hch_n C)]; congr 1; ext c; simp [hch_m]
        · have hF : H.isInternal C = false := Bool.eq_false_iff.mpr hI
          simp [hF, hs.1 hF]
      simp_rw [hcard, ← Finset.sum_filter]
      have hcc := H.card_counts.2.2.1; dsimp only at hcc; omega
    exact hsum_int
  have c11 : (bucketize H.K Prod.fst allLinksWithRoot).cost ≤ H.K + 7 * allLinksWithRoot.length + 1 :=
    bucketize_cost_le H.K Prod.fst allLinksWithRoot
  have hsum_rlp : (∑ R : Fin H.K, (rootLinks R).length) = allLinksWithRoot.length := by
    have h1 : ∀ R : Fin H.K, (rootLinks R).length = (rootLinkPairs R).length := fun R => by simp [rootLinks]
    simp_rw [h1]; exact bucketize_sum_len H.K Prod.fst allLinksWithRoot
  have c12 : (buildAllRootTrees H rootLeaves leafIdx rootLinks roots).cost ≤
      25 * D.N + 24 * allLinksWithRoot.length + 7*H.K + 1 := by
    have hgen : ∀ (rs : List (Fin H.K)) (st : (Fin D.N → Option (Fin D.N)) × (Fin D.N → ℝ)),
        (Comp.foldlM (fun acc R =>
          Comp.bind (buildRootTree (rootLeaves R) leafIdx (rootLinks R)) fun loc =>
            Comp.foldlM (fun acc' x =>
              Comp.emitN .arrayWrite 2
                (Function.update acc'.1 x (loc.1 x), Function.update acc'.2 x (loc.2.1 x)))
              acc (rootLeaves R)) st rs).cost ≤
        (rs.map fun R => 25 * (rootLeaves R).length + 24 * (rootLinks R).length + 7).sum + 1 := by
      intro rs
      induction rs with
      | nil => intro st; simp [Comp.foldlM]
      | cons R rest ih =>
        intro st
        simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_cost', Comp.bind_val', List.map_cons, List.sum_cons]
        have h1 := buildRootTree_cost_le (rootLeaves R) leafIdx (rootLinks R)
        have h2 := Comp.foldlM_cost_le (fun (acc' : (Fin D.N → Option (Fin D.N)) × (Fin D.N → ℝ)) x =>
          Comp.emitN .arrayWrite 2
            (Function.update acc'.1 x ((buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val.1 x),
             Function.update acc'.2 x ((buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val.2.1 x)))
          2 (fun _ _ => le_refl 2) st (rootLeaves R)
        have h3 := ih (Comp.foldlM (fun acc' x =>
          Comp.emitN .arrayWrite 2
            (Function.update acc'.1 x ((buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val.1 x),
             Function.update acc'.2 x ((buildRootTree (rootLeaves R) leafIdx (rootLinks R)).val.2.1 x)))
          st (rootLeaves R)).val
        omega
    have hle := hgen roots (fun _ => none, fun _ => 0)
    have hnd_r : roots.Nodup := (List.nodup_finRange H.K).filter _
    have hsum_le : (roots.map fun R => 25 * (rootLeaves R).length + 24 * (rootLinks R).length + 7).sum ≤
        ∑ R : Fin H.K, (25 * (rootLeaves R).length + 24 * (rootLinks R).length + 7) := by
      have h1 : ∀ (ls : List (Fin H.K)), ls.Nodup →
          (ls.map fun R => 25 * (rootLeaves R).length + 24 * (rootLinks R).length + 7).sum =
          ∑ R ∈ ls.toFinset, (25 * (rootLeaves R).length + 24 * (rootLinks R).length + 7) := by
        intro ls hnd
        induction ls with
        | nil => simp
        | cons a tl iht =>
          obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (List.mem_toFinset.not.mpr ha), iht htl]
      rw [h1 roots hnd_r]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hsum_tot : (∑ R : Fin H.K, (25 * (rootLeaves R).length + 24 * (rootLinks R).length + 7)) =
        25 * D.N + 24 * allLinksWithRoot.length + 7*H.K := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,hsum_rl,hsum_rlp]
      ring
    dsimp only [buildAllRootTrees]; omega
  have hN : 1 ≤ D.N := by omega
  have hκK : treeQueryOverhead * H.K ≤ 2 * (treeQueryOverhead * D.N) := by
    calc treeQueryOverhead * H.K ≤ treeQueryOverhead * (2*D.N) := Nat.mul_le_mul_left _ hK2N
         _ = 2*(treeQueryOverhead*D.N) := by ring
  have hκN : treeQueryOverhead ≤ treeQueryOverhead * D.N := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left treeQueryOverhead hN
  have hNscale : D.N ≤ treeQueryOverhead * D.N := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right D.N treeQueryOverhead_pos
  have hLscale : H.links.length ≤ treeQueryOverhead * H.links.length := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right H.links.length treeQueryOverhead_pos
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at c1 c4 ⊢
  omega


/-! ## Section 3: Mass `S`, Normalization Links, Power-of-Two Tables, and Crossings Bound -/

/-- Sum a list of reals using `Comp.realAdd` (`l.length` ops). -/
private noncomputable def sumRealComp : List ℝ → Comp ℝ
  | [] => Comp.pure 0
  | x :: rest => Comp.bind (sumRealComp rest) fun s => Comp.realAdd x s

private theorem sumRealComp_val (l : List ℝ) : (sumRealComp l).val = l.sum := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [sumRealComp, ih]

private theorem sumRealComp_cost (l : List ℝ) : (sumRealComp l).cost = l.length := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [sumRealComp, ih]

/-- Compute local mass `wLoc u` and subtree mass `S u` bottom-up along `revDepthOrd`. -/
private noncomputable def computeMasses {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (ch : Fin H.K → List (Fin H.K))
    (tLinks : Fin H.K → List (PhysLink D)) (revDepthOrd : List (Fin H.K)) :
    Comp ((Fin H.K → ℝ) × (Fin H.K → ℝ)) :=
  Comp.foldlM (fun st u =>
    if H.isInternal u then
      Comp.bind (sumRealComp ((tLinks u).map (·.weight))) fun eSum =>
      Comp.bind (Comp.realAdd (H.height u) eSum) fun wLocU =>
      Comp.bind (sumRealComp ((ch u).map st.2)) fun chSum =>
      Comp.bind (Comp.realAdd wLocU chSum) fun sU =>
        Comp.emitN .arrayWrite 2 (Function.update st.1 u wLocU, Function.update st.2 u sU)
    else
      Comp.emitN .arrayWrite 2 (Function.update st.1 u 0, Function.update st.2 u 0))
    (fun _ => 0, fun _ => 0) revDepthOrd

private theorem computeMasses_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (sf : SelectedForestData H) :
    let res := (computeMasses H sf.ch sf.treeLinks sf.depthOrd.reverse).val
    (∀ u, res.1 u = if H.isInternal u = true then
      H.height u + ((sf.treeLinks u).map (·.weight)).sum else 0) ∧
    (∀ u, res.2 u = ∑ v ∈ Finset.univ.filter (fun v : Fin H.K =>
      H.toForest.IsAncestor u v ∧ H.isInternal v = true), res.1 v) ∧
    (computeMasses H sf.ch sf.treeLinks sf.depthOrd.reverse).cost ≤ 11 * H.K + D.N + 1 := by
  let wLocSpec : Fin H.K → ℝ := fun u =>
    if H.isInternal u = true then H.height u + ((sf.treeLinks u).map (·.weight)).sum else 0
  let sSpec : Fin H.K → ℝ := fun u =>
    ∑ v ∈ Finset.univ.filter (fun v : Fin H.K => H.toForest.IsAncestor u v ∧ H.isInternal v = true),
      wLocSpec v
  have hs_rec : ∀ u : Fin H.K,
      sSpec u = wLocSpec u + ((sf.ch u).map sSpec).sum := by
    intro u
    have hch_sum : ((sf.ch u).map sSpec).sum = ∑ c ∈ (sf.ch u).toFinset, sSpec c := by
      have h1 : ∀ (l : List (Fin H.K)), l.Nodup → (l.map sSpec).sum = ∑ c ∈ l.toFinset, sSpec c := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a tl ih =>
          obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih htl]
      exact h1 (sf.ch u) (sf.ch_nd u)
    rw [hch_sum]
    have hpair : Set.PairwiseDisjoint ((sf.ch u).toFinset : Set (Fin H.K))
        (fun c => Finset.univ.filter fun v : Fin H.K => H.toForest.IsAncestor c v ∧ H.isInternal v = true) := by
      intro c1 hc1 c2 hc2 hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv1 hv2
      have hp1 : H.parent c1 = some u := (sf.ch_mem u c1).mp (List.mem_toFinset.mp hc1)
      have hp2 : H.parent c2 = some u := (sf.ch_mem u c2).mp (List.mem_toFinset.mp hc2)
      have h1 := (Finset.mem_filter.mp hv1).2.1
      have h2 := (Finset.mem_filter.mp hv2).2.1
      have hd1 : H.depth c1 = H.depth u + 1 := H.depth_child c1 u hp1
      have hd2 : H.depth c2 = H.depth u + 1 := H.depth_child c2 u hp2
      exact hne (H.toForest.isAncestor_of_eq_depth h1 h2 (hd1.trans hd2.symm))
    have hbi_eq : ((sf.ch u).toFinset).biUnion
        (fun c => Finset.univ.filter fun v : Fin H.K => H.toForest.IsAncestor c v ∧ H.isInternal v = true) =
        (Finset.univ.filter fun v : Fin H.K => H.toForest.IsAncestor u v ∧ H.isInternal v = true).erase u := by
      ext v
      simp only [Finset.mem_biUnion, List.mem_toFinset, sf.ch_mem, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨c, hpc, hcv, hvI⟩
        have huv := H.toForest.isAncestor_trans (H.toForest.isAncestor_parent hpc) hcv
        have hvu : v ≠ u := fun h => by
          subst h; have h1 := hcv.1; have h2 := H.depth_child c v hpc
          simp only [OrderedHierarchy.toForest_depth] at h1; omega
        exact ⟨hvu, huv, hvI⟩
      · rintro ⟨hvu, huv, hvI⟩
        have hlt : H.depth u < H.depth v := by
          have hle := huv.1; simp only [OrderedHierarchy.toForest_depth] at hle
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exfalso; apply hvu
            have ha := huv.2; simp only [OrderedHierarchy.toForest_depth] at ha
            rw [h, H.toForest_ancestorAt_depth] at ha; exact ha
        set c := H.toForest.ancestorAt v (H.depth u + 1)
        have hdc : H.depth c = H.depth u + 1 := H.toForest.depth_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega)
        cases hp : H.parent c with
        | none => have := H.depth_root c hp; omega
        | some p =>
          have hdp : H.depth p = H.depth u := by have := H.depth_child c p hp; omega
          have hpeq : p = u := by
            have h1 := H.toForest.ancestorAt_parent hp (le_refl (H.depth p))
            rw [H.toForest_ancestorAt_depth] at h1
            have ha := huv.2; simp only [OrderedHierarchy.toForest_depth] at ha
            rw [← h1, hdp, H.toForest.ancestorAt_ancestorAt (by omega) (by simp only [OrderedHierarchy.toForest_depth]; omega), ha]
          subst hpeq
          exact ⟨c, hp, H.toForest.isAncestor_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega), hvI⟩
    have hsum_bi : ∑ c ∈ (sf.ch u).toFinset, sSpec c =
        ∑ v ∈ (Finset.univ.filter fun v : Fin H.K => H.toForest.IsAncestor u v ∧ H.isInternal v = true).erase u,
          wLocSpec v := by
      dsimp only [sSpec]; rw [← Finset.sum_biUnion hpair, hbi_eq]
    rw [hsum_bi]
    by_cases hI : H.isInternal u = true
    · have hu_mem : u ∈ Finset.univ.filter (fun v : Fin H.K => H.toForest.IsAncestor u v ∧ H.isInternal v = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.isAncestor_refl u, hI⟩
      exact (Finset.add_sum_erase _ wLocSpec hu_mem).symm
    · have hu_not : u ∉ Finset.univ.filter (fun v : Fin H.K => H.toForest.IsAncestor u v ∧ H.isInternal v = true) := by
        simp [hI]
      rw [Finset.erase_eq_of_notMem hu_not]
      have hw0 : wLocSpec u = 0 := by simp [wLocSpec, hI]
      rw [hw0, zero_add]
  have hrev_perm : sf.depthOrd.reverse.Perm (List.finRange H.K) :=
    (List.reverse_perm _).trans sf.depthOrd_perm
  have hrev_nd : sf.depthOrd.reverse.Nodup := hrev_perm.nodup_iff.mpr (List.nodup_finRange H.K)
  have hrev_sort : sf.depthOrd.reverse.Pairwise (fun a b => H.depth b ≤ H.depth a) :=
    List.pairwise_reverse.mpr sf.depthOrd_sorted
  let step : ((Fin H.K → ℝ) × (Fin H.K → ℝ)) → Fin H.K → Comp ((Fin H.K → ℝ) × (Fin H.K → ℝ)) :=
    fun st u =>
      if H.isInternal u then
        Comp.bind (sumRealComp ((sf.treeLinks u).map (·.weight))) fun eSum =>
        Comp.bind (Comp.realAdd (H.height u) eSum) fun wLocU =>
        Comp.bind (sumRealComp ((sf.ch u).map st.2)) fun chSum =>
        Comp.bind (Comp.realAdd wLocU chSum) fun sU =>
          Comp.emitN .arrayWrite 2 (Function.update st.1 u wLocU, Function.update st.2 u sU)
      else
        Comp.emitN .arrayWrite 2 (Function.update st.1 u 0, Function.update st.2 u 0)
  have hgen : ∀ (ls : List (Fin H.K)) (st : (Fin H.K → ℝ) × (Fin H.K → ℝ)),
      ls.Nodup → ls.Pairwise (fun a b => H.depth b ≤ H.depth a) →
      (∀ u, u ∉ ls → st.1 u = wLocSpec u ∧ st.2 u = sSpec u) →
      (∀ u, (Comp.foldlM step st ls).val.1 u = wLocSpec u ∧
            (Comp.foldlM step st ls).val.2 u = sSpec u) ∧
      (Comp.foldlM step st ls).cost ≤ (ls.map fun u => (sf.treeLinks u).length + (sf.ch u).length + 9).sum + 1 := by
    intro ls
    induction ls with
    | nil =>
      intro st _ _ hnot
      simp only [SSSP.Primitives.Fold.nil_val]
      exact ⟨fun u => hnot u (by simp), by simp [Comp.foldlM]⟩
    | cons x rest ih =>
      intro st hnd hsort hnot
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hx_ge, hrest_sort⟩ := List.pairwise_cons.mp hsort
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.map_cons, List.sum_cons]
      have hst_x : (step st x).val.1 x = wLocSpec x ∧ (step st x).val.2 x = sSpec x ∧
          (∀ v, v ≠ x → (step st x).val.1 v = st.1 v ∧ (step st x).val.2 v = st.2 v) ∧
          (step st x).cost ≤ (sf.treeLinks x).length + (sf.ch x).length + 4 := by
        dsimp only [step]
        by_cases hI : H.isInternal x = true
        · simp only [hI, ↓reduceIte, Comp.bind_val', Comp.bind_cost', sumRealComp_val,
            sumRealComp_cost, Comp.realAdd_val, Comp.realAdd_cost, Comp.emitN_val, Comp.emitN_cost,
            List.length_map, Function.update_self]
          have hch_eq : (sf.ch x).map st.2 = (sf.ch x).map sSpec := by
            apply List.map_congr_left
            intro c hc
            have hpc : H.parent c = some x := (sf.ch_mem x c).mp hc
            have hdc : H.depth c = H.depth x + 1 := H.depth_child c x hpc
            have hc_not : c ∉ x :: rest := by
              intro hm; rcases List.mem_cons.mp hm with rfl | hcr
              · omega
              · have := hx_ge c hcr; omega
            exact (hnot c hc_not).2
          refine ⟨by simp [wLocSpec, hI], ?_, fun v hv => by simp [Function.update_of_ne hv], by omega⟩
          rw [hch_eq, hs_rec x]; simp [wLocSpec, hI]
        · have hF : H.isInternal x = false := Bool.eq_false_iff.mpr hI
          simp only [hF, Bool.false_eq_true, ↓reduceIte, Comp.emitN_val, Comp.emitN_cost,
            Function.update_self]
          have hch_nil : sf.ch x = [] := by
            cases hc : sf.ch x with
            | nil => rfl
            | cons c _ =>
              have hpc : H.parent c = some x := (sf.ch_mem x c).mp (by rw [hc]; exact List.mem_cons_self ..)
              have := H.isInternal_of_parent hpc; rw [hF] at this; exact Bool.noConfusion this
          refine ⟨by simp [wLocSpec, hF], ?_, fun v hv => by simp [Function.update_of_ne hv], by omega⟩
          rw [hs_rec x, hch_nil]; simp [wLocSpec, hF]
      have hrec := ih (step st x).val hrest_nd hrest_sort (fun v hv => by
        by_cases hvx : v = x
        · subst hvx; exact ⟨hst_x.1, hst_x.2.1⟩
        · have hvn : v ∉ x :: rest := fun hm => by
            rcases List.mem_cons.mp hm with rfl | hvr
            · exact hvx rfl
            · exact hv hvr
          rw [(hst_x.2.2.1 v hvx).1, (hst_x.2.2.1 v hvx).2]; exact hnot v hvn)
      exact ⟨hrec.1, by omega⟩
  have h := hgen sf.depthOrd.reverse (fun _ => 0, fun _ => 0) hrev_nd hrev_sort
    (fun u hu => absurd (hrev_perm.mem_iff.mpr (List.mem_finRange u)) hu)
  refine ⟨fun u => (h.1 u).1, fun u => by
    change (Comp.foldlM step (fun _ => 0, fun _ => 0) sf.depthOrd.reverse).val.2 u =
      ∑ v with H.toForest.IsAncestor u v ∧ H.isInternal v = true,
        (Comp.foldlM step (fun _ => 0, fun _ => 0) sf.depthOrd.reverse).val.1 v
    rw [(h.1 u).2]; exact Finset.sum_congr rfl fun v _ => (h.1 v).1.symm, ?_⟩
  have hsum_eq : (sf.depthOrd.reverse.map fun u => (sf.treeLinks u).length + (sf.ch u).length + 9).sum =
      ∑ u : Fin H.K, ((sf.treeLinks u).length + (sf.ch u).length + 9) := by
    rw [(hrev_perm.map _).sum_eq, ← Fin.sum_univ_def]
  have hcost_le := h.2
  rw [hsum_eq] at hcost_le
  have hsum_ch : (∑ u : Fin H.K, (sf.ch u).length) ≤ H.K := by
    have hcard : ∀ u : Fin H.K, (sf.ch u).length =
        (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card := fun u => by
      rw [← List.toFinset_card_of_nodup (sf.ch_nd u)]; congr 1; ext c; simp [sf.ch_mem]
    simp_rw [hcard]
    have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin H.K)) : Set (Fin H.K))
        (fun u => Finset.univ.filter fun c : Fin H.K => H.parent c = some u) := by
      intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact hne (Option.some.inj h2.2)
    calc ∑ u : Fin H.K, (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card
        = ((Finset.univ : Finset (Fin H.K)).biUnion _).card := (Finset.card_biUnion hpair).symm
      _ ≤ (Finset.univ : Finset (Fin H.K)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = H.K := by simp
  have hsum_tl : (∑ u : Fin H.K, (sf.treeLinks u).length) ≤ D.N := by
    have h1 : ∀ u : Fin H.K, (sf.treeLinks u).length =
        if H.isInternal u = true then ((Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card - 1) else 0 := by
      intro u; by_cases hI : H.isInternal u = true
      · simp only [hI, ↓reduceIte, sf.treeLinks_len u hI]; congr 1
        rw [← List.toFinset_card_of_nodup (sf.ch_nd u)]; congr 1; ext c; simp [sf.ch_mem]
      · have hF : H.isInternal u = false := Bool.eq_false_iff.mpr hI
        simp [hF, sf.treeLinks_leaf u hF]
    simp_rw [h1, ← Finset.sum_filter]
    have hcc := H.card_counts.2.2.1; dsimp only at hcc; omega
  have hsum_split : (∑ u : Fin H.K, ((sf.treeLinks u).length + (sf.ch u).length + 9)) =
      (∑ u : Fin H.K, (sf.treeLinks u).length) + (∑ u : Fin H.K, (sf.ch u).length) + 9 * H.K := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  change (Comp.foldlM step (fun _ => 0, fun _ => 0) sf.depthOrd.reverse).cost ≤ _; omega

/-- Test normalization links `4 * S u ≥ H.height p` for every internal node `u` with parent `p`. -/
private noncomputable def computeNormLinks {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (S : Fin H.K → ℝ) : Comp (Fin H.K → Bool) :=
  Comp.foldlM (fun arr u =>
    if H.isInternal u then
      match H.parent u with
      | none => Comp.emit .arrayWrite (Function.update arr u false)
      | some p =>
        Comp.bind (Comp.realAdd (S u) (S u)) fun s2 =>
        Comp.bind (Comp.realAdd s2 s2) fun s4 =>
        Comp.bind (Comp.realLe (H.height p) s4) fun ok =>
          Comp.emit .arrayWrite (Function.update arr u ok)
    else Comp.emit .arrayWrite (Function.update arr u false))
    (fun _ => false) (List.finRange H.K)

private theorem computeNormLinks_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (S : Fin H.K → ℝ) :
    (∀ u : Fin H.K, (computeNormLinks H S).val u = true ↔
      H.isInternal u = true ∧ ∃ p, H.parent u = some p ∧ H.height p ≤ 4 * S u) ∧
    (computeNormLinks H S).cost ≤ 9 * H.K + 1 := by
  let step : (Fin H.K → Bool) → Fin H.K → Comp (Fin H.K → Bool) := fun arr u =>
    if H.isInternal u then
      match H.parent u with
      | none => Comp.emit .arrayWrite (Function.update arr u false)
      | some p =>
        Comp.bind (Comp.realAdd (S u) (S u)) fun s2 =>
        Comp.bind (Comp.realAdd s2 s2) fun s4 =>
        Comp.bind (Comp.realLe (H.height p) s4) fun ok =>
          Comp.emit .arrayWrite (Function.update arr u ok)
    else Comp.emit .arrayWrite (Function.update arr u false)
  have hcost : (computeNormLinks H S).cost ≤ 9 * H.K + 1 := by
    have h := Comp.foldlM_cost_le step 4 (fun arr u => by
      dsimp only [step]; split_ifs
      · cases H.parent u <;> simp
      · simp) (fun _ => false) (List.finRange H.K)
    rw [List.length_finRange] at h
    change (Comp.foldlM step (fun _ => false) (List.finRange H.K)).cost ≤ _; omega
  have hgen : ∀ (ls : List (Fin H.K)) (arr : Fin H.K → Bool), ls.Nodup →
      (∀ u ∈ ls, (Comp.foldlM step arr ls).val u = true ↔
        H.isInternal u = true ∧ ∃ p, H.parent u = some p ∧ H.height p ≤ 4 * S u) ∧
      (∀ u, u ∉ ls → (Comp.foldlM step arr ls).val u = arr u) := by
    intro ls
    induction ls with
    | nil => intro arr _; simp [Comp.foldlM]
    | cons x rest ih =>
      intro arr hnd
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      have hrec := ih (step arr x).val hrest_nd
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hur
        · rw [hrec.2 u hx_not]
          dsimp only [step]
          by_cases hI : H.isInternal u = true
          · simp only [hI, ↓reduceIte]
            cases hp : H.parent u with
            | none => simp
            | some p =>
              simp only [Comp.bind_val', Comp.realAdd_val, Comp.emit_val, Function.update_self]
              have h4 : S u + S u + (S u + S u) = 4 * S u := by ring
              simp only [Comp.realLe, Comp.emit_val, h4, decide_eq_true_eq]
              constructor
              · intro h; exact ⟨trivial, p, rfl, h⟩
              · rintro ⟨_, p', hp', hle⟩; cases Option.some.inj hp'; exact hle
          · have hF : H.isInternal u = false := Bool.eq_false_iff.mpr hI
            simp [hF]
        · exact hrec.1 u hur
      · have hux : u ≠ x := fun h => hu (h ▸ List.mem_cons_self ..)
        have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem _ h)
        rw [hrec.2 u hur]
        dsimp only [step]
        split_ifs
        · cases H.parent x <;> simp [Function.update_of_ne hux]
        · simp [Function.update_of_ne hux]
  exact ⟨fun u => (hgen (List.finRange H.K) (fun _ => false) (List.nodup_finRange H.K)).1 u (List.mem_finRange u), hcost⟩

/-- Compute normalization component root `compRoot` top-down along `depthOrd` (`O(K)` ops). -/
private def computeCompRoot {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (isNorm : Fin H.K → Bool) (depthOrd : List (Fin H.K)) :
    Comp (Fin H.K → Fin H.K) :=
  Comp.foldlM (fun arr u =>
    if isNorm u then
      match H.parent u with
      | none => Comp.emit .arrayWrite (Function.update arr u u)
      | some p => Comp.emitN .arrayWrite 2 (Function.update arr u (arr p))
    else Comp.emit .arrayWrite (Function.update arr u u))
    (fun u => u) depthOrd

/-- Compute component minimum height `compMinH` bottom-up along `revDepthOrd` (`O(K)` ops). -/
private noncomputable def computeCompMinH {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (ch : Fin H.K → List (Fin H.K))
    (isNorm : Fin H.K → Bool) (revDepthOrd : List (Fin H.K)) :
    Comp (Fin H.K → ℝ) :=
  Comp.foldlM (fun arr u =>
    if H.isInternal u then
      Comp.bind (Comp.foldlM (fun cur c =>
        if isNorm c then Comp.realMin cur (arr c) else Comp.emit .branch cur) (H.height u) (ch u))
        fun m => Comp.emit .arrayWrite (Function.update arr u m)
    else Comp.emit .branch arr)
    (fun _ => 0) revDepthOrd

/-- Build the doubling table `[h_min, 2*h_min, ..., 2^kMax * h_min]` up to `h_top`. -/
private noncomputable def buildDoublingTableAux (hTop : ℝ) : ℕ → ℝ → List ℝ → Comp (List ℝ)
  | 0, _, acc => Comp.pure acc.reverse
  | fuel + 1, cur, acc =>
    Comp.bind (Comp.realAdd cur cur) fun nxt =>
    Comp.bind (Comp.realLe nxt hTop) fun ok =>
      if ok then buildDoublingTableAux hTop fuel nxt (nxt :: acc)
      else Comp.emitN .arrayRead acc.length acc.reverse

private theorem buildDoublingTableAux_spec (hTop : ℝ) :
    ∀ (fuel : ℕ) (cur : ℝ) (acc : List ℝ) (h0 : ℝ) (k0 : ℕ),
      0 < h0 → cur = (2 : ℝ) ^ k0 * h0 → cur ≤ hTop →
      acc.length = k0 + 1 →
      (∀ (j : ℕ) (hj : j < acc.length), acc.reverse[j]'(by simp [hj]) = (2 : ℝ) ^ j * h0) →
      (2 : ℝ) ^ (k0 + fuel + 1) * h0 > hTop →
      let tbl := (buildDoublingTableAux hTop fuel cur acc).val
      k0 + 1 ≤ tbl.length ∧
      (∀ (j : ℕ) (hj : j < tbl.length), tbl[j] = (2 : ℝ) ^ j * h0) ∧
      (2 : ℝ) ^ (tbl.length - 1) * h0 ≤ hTop ∧
      hTop < (2 : ℝ) ^ tbl.length * h0 ∧
      (buildDoublingTableAux hTop fuel cur acc).cost ≤ 2 * (tbl.length - (k0 + 1)) + tbl.length + 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur acc h0 k0 hh0 hcur hle hlen hacc hbig
    unfold buildDoublingTableAux
    simp only [Comp.pure_val, Comp.pure_cost, List.length_reverse, hlen]
    refine ⟨by omega, fun j hj => hacc j (by omega), ?_, ?_, by omega⟩
    · simpa [hcur] using hle
    · simpa [Nat.add_zero] using hbig
  | succ fuel ih =>
    intro cur acc h0 k0 hh0 hcur hle hlen hacc hbig
    unfold buildDoublingTableAux
    simp only [Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost]
    simp only [Comp.realLe, Comp.emit_val, Comp.emit_cost]
    have hnxt : cur + cur = (2 : ℝ) ^ (k0 + 1) * h0 := by rw [hcur, pow_succ]; ring
    by_cases hok : cur + cur ≤ hTop
    · simp only [decide_eq_true hok, ↓reduceIte]
      have hacc' : ∀ (j : ℕ) (hj : j < ((cur + cur) :: acc).length),
          ((cur + cur) :: acc).reverse[j]'(by simp only [List.length_reverse]; exact hj) = (2 : ℝ) ^ j * h0 := by
        intro j hj
        simp only [List.reverse_cons]
        by_cases hjlt : j < acc.reverse.length
        · rw [List.getElem_append_left hjlt]
          exact hacc j (by simpa using hjlt)
        · have hjeq : j = acc.reverse.length := by
            rw [List.length_reverse]; simp only [List.length_cons] at hj
            rw [List.length_reverse] at hjlt; omega
          have hrev_len : acc.reverse.length = k0 + 1 := by simp [hlen]
          subst hjeq
          rw [List.getElem_append_right (le_refl _)]
          simp [hrev_len, hnxt]
      have hrec := ih (cur + cur) ((cur + cur) :: acc) h0 (k0 + 1) hh0 hnxt hok
        (by simp [hlen]) hacc' (by
          have heq : k0 + 1 + fuel + 1 = k0 + (fuel + 1) + 1 := by omega
          rw [heq]; exact hbig)
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
    · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte, Comp.emitN_val,
        Comp.emitN_cost, List.length_reverse, hlen]
      refine ⟨by omega, fun j hj => hacc j (by omega), ?_, ?_, by omega⟩
      · simpa [hcur] using hle
      · rw [← hnxt]; exact lt_of_not_ge hok

/-- Descend a power-of-two table from index `k` until `tbl[k] ≤ h`. -/
private noncomputable def descendTable (tbl : List ℝ) (h : ℝ) : ℕ → Comp ℕ
  | 0 => Comp.pure 0
  | k + 1 =>
    if hk : k + 1 < tbl.length then
      Comp.bind (Comp.realLe (tbl[k + 1]'hk) h) fun ok =>
        if ok then Comp.pure (k + 1)
        else Comp.bind (Comp.emit .wordSub ()) fun _ => descendTable tbl h k
    else descendTable tbl h k

private theorem descendTable_spec (tbl : List ℝ) (h0 : ℝ) (hh0 : 0 < h0)
    (htbl : ∀ (j : ℕ) (hj : j < tbl.length), tbl[j] = (2 : ℝ) ^ j * h0)
    (h : ℝ) (hh : h0 ≤ h) :
    ∀ (k : ℕ), k < tbl.length → h < (2 : ℝ) ^ (k + 1) * h0 →
      let j := (descendTable tbl h k).val
      j ≤ k ∧
      (2 : ℝ) ^ j * h0 ≤ h ∧
      h < (2 : ℝ) ^ (j + 1) * h0 ∧
      (descendTable tbl h k).cost ≤ 2 * (k - j) + 1 := by
  intro k
  induction k with
  | zero =>
    intro hk hlt
    unfold descendTable
    simp only [Comp.pure_val, Comp.pure_cost]
    exact ⟨le_refl 0, by simpa using hh, hlt, by omega⟩
  | succ k ih =>
    intro hk hlt
    unfold descendTable
    simp only [hk, ↓reduceDIte, Comp.bind_val', Comp.bind_cost', Comp.realLe, Comp.emit_val, Comp.emit_cost]
    rw [htbl (k + 1) hk]
    by_cases hok : (2 : ℝ) ^ (k + 1) * h0 ≤ h
    · simp only [decide_eq_true hok, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
      exact ⟨le_refl _, hok, hlt, by omega⟩
    · simp only [decide_eq_false hok, Bool.false_eq_true, ↓reduceIte, Comp.bind_val',
        Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      have hlt' : h < (2 : ℝ) ^ (k + 1) * h0 := lt_of_not_ge hok
      have hrec := ih (by omega) hlt'
      exact ⟨by omega, hrec.2.1, hrec.2.2.1, by omega⟩


/-- Build the doubling table for a component root `r` with `0 < h0 ≤ hTop`. -/
private noncomputable def buildDoublingTableReference (h0 hTop : ℝ) : Comp (List ℝ) :=
  let fuel := Nat.ceil (hTop / h0) + 1
  buildDoublingTableAux hTop fuel h0 [h0]

private theorem buildDoublingTableReference_spec {h0 hTop : ℝ} (hh0 : 0 < h0) (hle : h0 ≤ hTop) :
    let tbl := (buildDoublingTableReference h0 hTop).val
    1 ≤ tbl.length ∧
    (∀ (j : ℕ) (hj : j < tbl.length), tbl[j] = (2 : ℝ) ^ j * h0) ∧
    (2 : ℝ) ^ (tbl.length - 1) * h0 ≤ hTop ∧
    hTop < (2 : ℝ) ^ tbl.length * h0 ∧
    (buildDoublingTableReference h0 hTop).cost ≤ 3 * tbl.length := by
  have hbig : (2 : ℝ) ^ (0 + (Nat.ceil (hTop / h0) + 1) + 1) * h0 > hTop := by
    have hceil : hTop / h0 ≤ (Nat.ceil (hTop / h0) : ℝ) := Nat.le_ceil _
    have hpow : ((Nat.ceil (hTop / h0) : ℕ) : ℝ) < (2 : ℝ) ^ (0 + (Nat.ceil (hTop / h0) + 1) + 1) := by
      have hn : Nat.ceil (hTop / h0) < 2 ^ (0 + (Nat.ceil (hTop / h0) + 1) + 1) := by
        calc Nat.ceil (hTop / h0) < Nat.ceil (hTop / h0) + 2 := by omega
          _ < 2 ^ (Nat.ceil (hTop / h0) + 2) := Nat.lt_two_pow_self
          _ = 2 ^ (0 + (Nat.ceil (hTop / h0) + 1) + 1) := by ring_nf
      exact_mod_cast hn
    have hdiv : hTop / h0 < (2 : ℝ) ^ (0 + (Nat.ceil (hTop / h0) + 1) + 1) := lt_of_le_of_lt hceil hpow
    have := (div_lt_iff₀ hh0).mp hdiv
    linarith
  have h := buildDoublingTableAux_spec hTop (Nat.ceil (hTop / h0) + 1) h0 [h0] h0 0 hh0
    (by simp) hle rfl (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; simp) hbig
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have h1 := h.1; have hc := h.2.2.2.2
  dsimp only [buildDoublingTableReference]; omega

private theorem doublingTableAux_eq_bounded (top : ℝ) :
    ∀fuel cur acc,buildDoublingTableAux top fuel cur acc=doublingTableBounded top fuel cur acc :=by
  intro fuel
  induction fuel with
  | zero =>intro cur acc;rfl
  | succ fuel ih =>
    intro cur acc
    rw [buildDoublingTableAux,doublingTableBounded]
    simp only [Comp.bind]
    split_ifs <;> simp only [ih,List.append_assoc]

/-- The positivity test supplies the erased termination certificate. -/
private noncomputable def buildDoublingTable (h0 hTop : ℝ) : Comp (List ℝ) :=
  let positive:=Comp.realLt 0 h0
  let table:=if h:positive.val=true then runtimeDoublingTable h0 hTop (of_decide_eq_true h)
    else Comp.pure [h0]
  ⟨table.val,positive.trace++table.trace⟩

private theorem buildDoublingTable_val_reference (h0 hTop : ℝ) (hh0 : 0<h0) :
    (buildDoublingTable h0 hTop).val=(buildDoublingTableReference h0 hTop).val :=by
  have ht : (Comp.realLt 0 h0).val=true :=decide_eq_true hh0
  have he := (runtimeDoublingTable_eq_bounded h0 hTop hh0).trans
    (doublingTableAux_eq_bounded hTop (Nat.ceil (hTop/h0)+1) h0 [h0]).symm
  unfold buildDoublingTable
  simp only [ht,dite_true]
  change (runtimeDoublingTable h0 hTop hh0).val=_
  rw [he]
  rfl

private theorem buildDoublingTable_cost_reference (h0 hTop : ℝ) (hh0 : 0<h0) :
    (buildDoublingTable h0 hTop).cost=(buildDoublingTableReference h0 hTop).cost+1 :=by
  have ht : (Comp.realLt 0 h0).val=true :=decide_eq_true hh0
  have he := (runtimeDoublingTable_eq_bounded h0 hTop hh0).trans
    (doublingTableAux_eq_bounded hTop (Nat.ceil (hTop/h0)+1) h0 [h0]).symm
  unfold buildDoublingTable
  simp only [ht,dite_true,Comp.cost,List.length_append]
  change 1+(runtimeDoublingTable h0 hTop hh0).cost=_
  rw [he]
  change 1+(buildDoublingTableReference h0 hTop).trace.length=(buildDoublingTableReference h0 hTop).trace.length+1
  omega

private theorem buildDoublingTable_spec {h0 hTop : ℝ} (hh0 : 0<h0) (hle : h0≤hTop) :
    let tbl :=(buildDoublingTable h0 hTop).val
    1≤tbl.length ∧
    (∀(j : ℕ)(hj : j<tbl.length),tbl[j]=(2:ℝ)^j*h0) ∧
    (2:ℝ)^(tbl.length-1)*h0≤hTop ∧
    hTop<(2:ℝ)^tbl.length*h0 ∧
    (buildDoublingTable h0 hTop).cost≤3*tbl.length+1 :=by
  have hold:=buildDoublingTableReference_spec hh0 hle
  have hv:=buildDoublingTable_val_reference h0 hTop hh0
  have hc:=buildDoublingTable_cost_reference h0 hTop hh0
  dsimp only
  rw [hv]
  refine ⟨hold.1,hold.2.1,hold.2.2.1,hold.2.2.2.1,?_⟩
  rw [hc]
  exact Nat.add_le_add_right hold.2.2.2.2 1

/-- Assign tables, indices, and units `nuOrig` across all nodes top-down along `depthOrd`. -/
private noncomputable def assignUnits {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (isNorm : Fin H.K → Bool) (compRoot : Fin H.K → Fin H.K)
    (compMinH : Fin H.K → ℝ) (depthOrd : List (Fin H.K)) :
    Comp ((Fin H.K → List ℝ) × (Fin H.K → ℕ) × (Fin H.K → ℝ)) :=
  Comp.foldlM (fun st u =>
    if H.isInternal u then
      if isNorm u then
        match H.parent u with
        | none => Comp.emit .branch st
        | some p =>
          let r := compRoot u
          let tbl := st.1 r
          Comp.bind (descendTable tbl (H.height u) (st.2.1 p)) fun k =>
            let nuU := if hk : k < tbl.length then tbl[k]'hk else H.height u
            Comp.emitN .arrayWrite 2 (st.1, Function.update st.2.1 u k, Function.update st.2.2 u nuU)
      else
        Comp.bind (buildDoublingTable (compMinH u) (H.height u)) fun tbl =>
          let kMax := tbl.length - 1
          let nuU := if hk : kMax < tbl.length then tbl[kMax]'hk else H.height u
          Comp.emitN .arrayWrite 3
            (Function.update st.1 u tbl, Function.update st.2.1 u kMax, Function.update st.2.2 u nuU)
    else Comp.emit .branch st)
    (fun _ => [], fun _ => 0, fun _ => 0) depthOrd

private theorem computeCompRoot_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (isNorm : Fin H.K → Bool)
    (hisNorm_int : ∀ u, isNorm u = true → H.isInternal u = true ∧ (H.parent u).isSome)
    (depthOrd : List (Fin H.K))
    (hperm : depthOrd.Perm (List.finRange H.K))
    (hsort : depthOrd.Pairwise (fun a b => H.depth a ≤ H.depth b)) :
    let cr := (computeCompRoot H isNorm depthOrd).val
    (∀ u, isNorm u = false → cr u = u) ∧
    (∀ u p, isNorm u = true → H.parent u = some p → cr u = cr p) ∧
    (∀ u, isNorm (cr u) = false) ∧
    (∀ u, H.toForest.IsAncestor (cr u) u) ∧
    (∀ u, H.isInternal u = true → H.isInternal (cr u) = true) ∧
    (∀ u v, H.toForest.IsAncestor u v → cr u = cr v →
      ∀ a, H.toForest.IsAncestor u a → H.toForest.IsAncestor a v → a ≠ u → isNorm a = true) ∧
    (computeCompRoot H isNorm depthOrd).cost ≤ 7 * H.K + 1 := by
  let step : (Fin H.K → Fin H.K) → Fin H.K → Comp (Fin H.K → Fin H.K) := fun arr u =>
    if isNorm u then
      match H.parent u with
      | none => Comp.emit .arrayWrite (Function.update arr u u)
      | some p => Comp.emitN .arrayWrite 2 (Function.update arr u (arr p))
    else Comp.emit .arrayWrite (Function.update arr u u)
  have hcost : (computeCompRoot H isNorm depthOrd).cost ≤ 7 * H.K + 1 := by
    have h := Comp.foldlM_cost_le step 2 (fun arr u => by
      dsimp only [step]; split_ifs
      · cases H.parent u <;> simp
      · simp) (fun u => u) depthOrd
    rw [hperm.length_eq, List.length_finRange] at h
    change (Comp.foldlM step (fun u => u) depthOrd).cost ≤ _; omega
  -- Mathematical specification of compRoot by recursion on depth
  let crSpec : Fin H.K → Fin H.K := fun v =>
    WellFounded.fix (InvImage.wf H.depth wellFounded_lt)
      (fun u rec =>
        if isNorm u then
          match h : H.parent u with
          | none => u
          | some p => rec p (by change H.depth p < H.depth u; have := H.depth_child u p h; omega)
        else u) v
  have hcr_false : ∀ u, isNorm u = false → crSpec u = u := by
    intro u hf; dsimp only [crSpec]; rw [WellFounded.fix_eq]; simp [hf]
  have hcr_true : ∀ u p, isNorm u = true → H.parent u = some p → crSpec u = crSpec p := by
    intro u p ht hp; dsimp only [crSpec]; rw [WellFounded.fix_eq]; simp only [ht, ↓reduceIte]
    split <;> simp_all
    rename_i p' heq'; cases hp; rfl
  have hnd : depthOrd.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange H.K)
  have hgen : ∀ (ls : List (Fin H.K)) (arr : Fin H.K → Fin H.K),
      ls.Nodup → ls.Pairwise (fun a b => H.depth a ≤ H.depth b) →
      (∀ u, u ∉ ls → arr u = crSpec u) →
      ∀ u, (Comp.foldlM step arr ls).val u = crSpec u := by
    intro ls
    induction ls with
    | nil => intro arr _ _ h u; simpa [Comp.foldlM] using h u (by simp)
    | cons x rest ih =>
      intro arr hnd_x hsort_x hnot u
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd_x
      obtain ⟨hx_le, hrest_sort⟩ := List.pairwise_cons.mp hsort_x
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      apply ih _ hrest_nd hrest_sort
      intro v hv
      by_cases hvx : v = x
      · subst hvx; dsimp only [step]
        by_cases hn : isNorm v = true
        · simp only [hn, ↓reduceIte]
          cases hp : H.parent v with
          | none =>
            have := (hisNorm_int v hn).2; rw [hp] at this; simp at this
          | some p =>
            simp only [Comp.emitN_val, Function.update_self]
            have hp_not : p ∉ v :: rest := by
              intro hm; rcases List.mem_cons.mp hm with rfl | hpr
              · have := H.depth_child p p hp; omega
              · have := hx_le p hpr; have := H.depth_child v p hp; omega
            rw [hnot p hp_not, hcr_true v p hn hp]
        · have hf : isNorm v = false := Bool.eq_false_iff.mpr hn
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Comp.emit_val, Function.update_self]
          exact (hcr_false v hf).symm
      · have hvn : v ∉ x :: rest := fun hm => by
          rcases List.mem_cons.mp hm with rfl | hvr
          · exact hvx rfl
          · exact hv hvr
        dsimp only [step]; split_ifs
        · cases H.parent x <;> simp [Function.update_of_ne hvx, hnot v hvn]
        · simp [Function.update_of_ne hvx, hnot v hvn]
  have hcr_eq : (computeCompRoot H isNorm depthOrd).val = crSpec :=
    funext (hgen depthOrd (fun u => u) hnd hsort (fun u hu => absurd (hperm.mem_iff.mpr (List.mem_finRange u)) hu))
  have hprops : ∀ (d : ℕ) (u : Fin H.K), H.depth u = d →
      isNorm (crSpec u) = false ∧ H.toForest.IsAncestor (crSpec u) u ∧
      (H.isInternal u = true → H.isInternal (crSpec u) = true) := by
    intro d
    induction d with
    | zero =>
      intro u hd
      have hf : isNorm u = false := by
        cases hn : isNorm u with
        | false => rfl
        | true =>
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hisNorm_int u hn).2
          have := H.depth_child u p hp; omega
      rw [hcr_false u hf]
      exact ⟨hf, H.toForest.isAncestor_refl u, id⟩
    | succ d ih =>
      intro u hd
      by_cases hn : isNorm u = true
      · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hisNorm_int u hn).2
        have hdp : H.depth p = d := by have := H.depth_child u p hp; omega
        rw [hcr_true u p hn hp]
        obtain ⟨h1, h2, h3⟩ := ih p hdp
        exact ⟨h1, H.toForest.isAncestor_trans h2 (H.toForest.isAncestor_parent hp),
          fun _ => h3 (H.isInternal_of_parent hp)⟩
      · have hf : isNorm u = false := Bool.eq_false_iff.mpr hn
        rw [hcr_false u hf]
        exact ⟨hf, H.toForest.isAncestor_refl u, id⟩
  have hpath_norm : ∀ (u v : Fin H.K), H.toForest.IsAncestor u v → crSpec u = crSpec v →
      ∀ a, H.toForest.IsAncestor u a → H.toForest.IsAncestor a v → a ≠ u → isNorm a = true := by
    intro u v huv hcr a hua hav hau
    by_contra hnf
    have hf : isNorm a = false := Bool.eq_false_iff.mpr hnf
    -- Since crSpec v = crSpec u and crSpec is monotone along path from a to v:
    -- Actually, by induction on depth v - depth a, crSpec v is either below a (if no norm break)
    -- Wait: if isNorm a = false, then every node w below a has H.toForest.IsAncestor a (crSpec w) OR
    -- wait: walking up from v stops at or below a!
    have hstop : ∀ (t : ℕ) (w : Fin H.K), H.toForest.IsAncestor a w → H.depth w - H.depth a = t →
        H.toForest.IsAncestor a (crSpec w) := by
      intro t
      induction t with
      | zero =>
        intro w haw hdt
        have hdeq : H.depth a = H.depth w := by
          have h1 := haw.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
        have heq : a = w := by
          have := haw.2; change H.toForest.ancestorAt w (H.depth a) = a at this
          rw [hdeq, H.toForest_ancestorAt_depth] at this; exact this.symm
        subst heq; rw [hcr_false a hf]; exact H.toForest.isAncestor_refl a
      | succ t ih =>
        intro w haw hdt
        by_cases hnw : isNorm w = true
        · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hisNorm_int w hnw).2
          have hne : a ≠ w := fun h => by subst h; omega
          have hap : H.toForest.IsAncestor a p := H.toForest.isAncestor_of_parent_ne hp haw hne
          have hdp : H.depth w = H.depth p + 1 := H.depth_child w p hp
          rw [hcr_true w p hnw hp]
          exact ih p hap (by omega)
        · rw [hcr_false w (Bool.eq_false_iff.mpr hnw)]; exact haw
    have ha_crv : H.toForest.IsAncestor a (crSpec v) := hstop (H.depth v - H.depth a) v hav rfl
    rw [← hcr] at ha_crv
    have hcru_u := (hprops (H.depth u) u rfl).2.1
    have hcru_a := H.toForest.isAncestor_trans hcru_u hua
    have ha_u : H.toForest.IsAncestor a u := H.toForest.isAncestor_trans ha_crv hcru_u
    exact hau (H.toForest.isAncestor_antisymm ha_u hua)
  rw [hcr_eq]
  exact ⟨hcr_false, hcr_true, fun u => (hprops (H.depth u) u rfl).1,
    fun u => (hprops (H.depth u) u rfl).2.1, fun u => (hprops (H.depth u) u rfl).2.2,
    hpath_norm, hcost⟩

private theorem computeCompMinH_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (sf : SelectedForestData H) (isNorm : Fin H.K → Bool)
    (hisNorm_int : ∀ u, isNorm u = true → H.isInternal u = true ∧ (H.parent u).isSome)
    (cr : Fin H.K → Fin H.K)
    (hcr_f : ∀ u, isNorm u = false → cr u = u)
    (hcr_t : ∀ u p, isNorm u = true → H.parent u = some p → cr u = cr p)
    (hcr_anc : ∀ u, H.toForest.IsAncestor (cr u) u) :
    let cm := (computeCompMinH H sf.ch isNorm sf.depthOrd.reverse).val
    (∀ u, H.isInternal u = true →
      (∃ m : Fin H.K, H.isInternal m = true ∧ H.toForest.IsAncestor u m ∧ cr m = cr u ∧ H.height m = cm u) ∧
      (∀ v : Fin H.K, H.isInternal v = true → H.toForest.IsAncestor u v → cr v = cr u → cm u ≤ H.height v)) ∧
    (computeCompMinH H sf.ch isNorm sf.depthOrd.reverse).cost ≤ 15 * H.K + 1 := by
  -- Specification: min height over {v | H.toForest.IsAncestor u v ∧ cr v = cr u}
  have hcomp_ne : ∀ u : Fin H.K, H.isInternal u = true →
      (Finset.univ.filter fun v : Fin H.K => H.toForest.IsAncestor u v ∧ cr v = cr u).Nonempty :=
    fun u _ => ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.isAncestor_refl u, rfl⟩⟩
  let cmSpec : Fin H.K → ℝ := fun u =>
    if hI : H.isInternal u = true then
      let S := Finset.univ.filter fun v : Fin H.K => H.toForest.IsAncestor u v ∧ cr v = cr u
      let m := Classical.choose (S.exists_min_image H.height (hcomp_ne u hI))
      H.height m
    else 0
  have hcmSpec_props : ∀ u, H.isInternal u = true →
      (∃ m : Fin H.K, H.isInternal m = true ∧ H.toForest.IsAncestor u m ∧ cr m = cr u ∧ H.height m = cmSpec u) ∧
      (∀ v : Fin H.K, H.isInternal v = true → H.toForest.IsAncestor u v → cr v = cr u → cmSpec u ≤ H.height v) := by
    intro u hI
    set S := Finset.univ.filter fun v : Fin H.K => H.toForest.IsAncestor u v ∧ cr v = cr u
    have hsp := Classical.choose_spec (S.exists_min_image H.height (hcomp_ne u hI))
    set m := Classical.choose (S.exists_min_image H.height (hcomp_ne u hI))
    have hm_int : H.isInternal m = true := by
      have hmS := Finset.mem_filter.mp hsp.1
      by_cases hmu : m = u
      · rw [hmu]; exact hI
      · cases hnm : isNorm m with
        | true => exact (hisNorm_int m hnm).1
        | false =>
          exfalso
          have hcrm : cr m = m := hcr_f m hnm
          have hcru : cr u = m := hmS.2.2.symm.trans hcrm
          have hmu_anc : H.toForest.IsAncestor m u := hcru ▸ hcr_anc u
          exact hmu (H.toForest.isAncestor_antisymm hmu_anc hmS.2.1)
    have hcm_eq : cmSpec u = H.height m := by simp [cmSpec, hI, S, m]
    refine ⟨⟨m, hm_int, (Finset.mem_filter.mp hsp.1).2.1, (Finset.mem_filter.mp hsp.1).2.2, hcm_eq.symm⟩, ?_⟩
    intro v _ huv hcrv
    rw [hcm_eq]
    exact hsp.2 v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hcrv⟩)
  -- Helper: fold of realMin over children matches cmSpec
  have hfold_min : ∀ (u : Fin H.K), H.isInternal u = true →
      ∀ (cs : List (Fin H.K)) (init : ℝ),
        (∀ c ∈ cs, H.parent c = some u) →
        let out := (Comp.foldlM (fun cur c =>
          if isNorm c then Comp.realMin cur (cmSpec c) else Comp.emit .branch cur) init cs).val
        out ≤ init ∧
        (∀ c ∈ cs, isNorm c = true → out ≤ cmSpec c) ∧
        (out = init ∨ ∃ c ∈ cs, isNorm c = true ∧ out = cmSpec c) := by
    intro u hI cs
    induction cs with
    | nil => intro init _; simp [Comp.foldlM]
    | cons c rest ih =>
      intro init hcs
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      by_cases hnc : isNorm c = true
      · simp only [hnc, ↓reduceIte, Comp.realMin_val]
        have hrec := ih (min init (cmSpec c)) (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
        refine ⟨hrec.1.trans (min_le_left _ _), ?_, ?_⟩
        · intro c' hc' hnc'
          rcases List.mem_cons.mp hc' with rfl | hcr'
          · exact hrec.1.trans (min_le_right _ _)
          · exact hrec.2.1 c' hcr' hnc'
        · rcases hrec.2.2 with heq | ⟨c', hc', hnc', heq⟩
          · rcases min_choice init (cmSpec c) with hm | hm
            · exact Or.inl (heq.trans hm)
            · exact Or.inr ⟨c, List.mem_cons_self .., hnc, heq.trans hm⟩
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hnc', heq⟩
      · have hcf : isNorm c = false := Bool.eq_false_iff.mpr hnc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Comp.emit_val]
        have hrec := ih init (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
        refine ⟨hrec.1, ?_, ?_⟩
        · intro c' hc' hnc'
          rcases List.mem_cons.mp hc' with rfl | hcr'
          · rw [hcf] at hnc'; exact Bool.noConfusion hnc'
          · exact hrec.2.1 c' hcr' hnc'
        · rcases hrec.2.2 with heq | ⟨c', hc', hnc', heq⟩
          · exact Or.inl heq
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hnc', heq⟩
  have hrev_perm : sf.depthOrd.reverse.Perm (List.finRange H.K) :=
    (List.reverse_perm _).trans sf.depthOrd_perm
  have hrev_nd : sf.depthOrd.reverse.Nodup := hrev_perm.nodup_iff.mpr (List.nodup_finRange H.K)
  have hrev_sort : sf.depthOrd.reverse.Pairwise (fun a b => H.depth b ≤ H.depth a) :=
    List.pairwise_reverse.mpr sf.depthOrd_sorted
  let step : (Fin H.K → ℝ) → Fin H.K → Comp (Fin H.K → ℝ) := fun arr u =>
    if H.isInternal u then
      Comp.bind (Comp.foldlM (fun cur c =>
        if isNorm c then Comp.realMin cur (arr c) else Comp.emit .branch cur) (H.height u) (sf.ch u))
        fun m => Comp.emit .arrayWrite (Function.update arr u m)
    else Comp.emit .branch arr
  have hgen : ∀ (ls : List (Fin H.K)) (arr : Fin H.K → ℝ),
      ls.Nodup → ls.Pairwise (fun a b => H.depth b ≤ H.depth a) →
      (∀ u, u ∉ ls → H.isInternal u = true → arr u = cmSpec u) →
      (∀ u, H.isInternal u = true → (Comp.foldlM step arr ls).val u = cmSpec u) ∧
      (Comp.foldlM step arr ls).cost ≤ (ls.map fun u => 8 * (sf.ch u).length + 7).sum + 1 := by
    intro ls
    induction ls with
    | nil => intro arr _ _ h; simp only [SSSP.Primitives.Fold.nil_val]; exact ⟨fun u hu => h u (by simp) hu, by simp [Comp.foldlM]⟩
    | cons x rest ih =>
      intro arr hnd hsort hnot
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hx_ge, hrest_sort⟩ := List.pairwise_cons.mp hsort
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.map_cons, List.sum_cons]
      have hstep_cost : (step arr x).cost ≤ 8 * (sf.ch x).length + 2 := by
        dsimp only [step]
        split_ifs
        · simp only [Comp.bind_cost', Comp.emit_cost]
          have hfl := Comp.foldlM_cost_le (fun cur c =>
            if isNorm c then Comp.realMin cur (arr c) else Comp.emit .branch cur) 3
            (fun cur c => by split_ifs <;> simp [Comp.realMin_cost]) (H.height x) (sf.ch x)
          omega
        · simp
      have hstep_val : (H.isInternal x = true → (step arr x).val x = cmSpec x) ∧
          (∀ v, v ≠ x → (step arr x).val v = arr v) := by
        dsimp only [step]
        by_cases hI : H.isInternal x = true
        · simp only [hI, ↓reduceIte, Comp.bind_val', Comp.emit_val]
          refine ⟨fun _ => ?_, fun v hv => Function.update_of_ne hv _ _⟩
          rw [Function.update_self]
          have hch_eq : Comp.foldlM (fun cur c =>
              if isNorm c then Comp.realMin cur (arr c) else Comp.emit .branch cur) (H.height x) (sf.ch x) =
              Comp.foldlM (fun cur c =>
              if isNorm c then Comp.realMin cur (cmSpec c) else Comp.emit .branch cur) (H.height x) (sf.ch x) := by
            have hcon : ∀ (cs : List (Fin H.K)) (init : ℝ),
                (∀ c ∈ cs, H.parent c = some x) →
                Comp.foldlM (fun cur c =>
                  if isNorm c then Comp.realMin cur (arr c) else Comp.emit .branch cur) init cs =
                Comp.foldlM (fun cur c =>
                  if isNorm c then Comp.realMin cur (cmSpec c) else Comp.emit .branch cur) init cs := by
              intro cs init hcs
              apply foldlM_congr_on
              intro c hc current
              have hpc := hcs c hc
              have hdc := H.depth_child c x hpc
              have hc_not : c ∉ x :: rest := by
                intro hm
                rcases List.mem_cons.mp hm with rfl | hcr
                · omega
                · have := hx_ge c hcr
                  omega
              by_cases hnc : isNorm c = true
              · have hcI := (hisNorm_int c hnc).1
                simp only [hnc,ite_true,hnot c hc_not hcI]
              · simp only [hnc,Bool.false_eq_true,ite_false]
            exact hcon (sf.ch x) (H.height x) (fun c hc => (sf.ch_mem x c).mp hc)
          rw [hch_eq]
          have hm := hfold_min x hI (sf.ch x) (H.height x) (fun c hc => (sf.ch_mem x c).mp hc)
          set out := (Comp.foldlM (fun cur c =>
            if isNorm c then Comp.realMin cur (cmSpec c) else Comp.emit .branch cur) (H.height x) (sf.ch x)).val
          apply le_antisymm
          · -- out ≤ cmSpec x
            obtain ⟨m, hmI, hxm, hcrm, hhm⟩ := (hcmSpec_props x hI).1
            rw [← hhm]
            by_cases hmx : m = x
            · rw [hmx]; exact hm.1
            · have hlt : H.depth x < H.depth m := by
                have hle := hxm.1; simp only [OrderedHierarchy.toForest_depth] at hle
                rcases lt_or_eq_of_le hle with h | h
                · exact h
                · exfalso; apply hmx
                  have ha := hxm.2; simp only [OrderedHierarchy.toForest_depth] at ha
                  rw [h, H.toForest_ancestorAt_depth] at ha; exact ha
              set c := H.toForest.ancestorAt m (H.depth x + 1)
              have hdc : H.depth c = H.depth x + 1 := H.toForest.depth_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega)
              have hpc : H.parent c = some x := by
                cases hp : H.parent c with
                | none => have := H.depth_root c hp; omega
                | some p =>
                  have hdp : H.depth p = H.depth x := by have := H.depth_child c p hp; omega
                  have hpeq : p = x := by
                    have h1 := H.toForest.ancestorAt_parent hp (le_refl (H.depth p))
                    rw [H.toForest_ancestorAt_depth] at h1
                    have ha := hxm.2; simp only [OrderedHierarchy.toForest_depth] at ha
                    rw [← h1, hdp, H.toForest.ancestorAt_ancestorAt (by omega) (by simp only [OrderedHierarchy.toForest_depth]; omega), ha]
                  rw [hpeq]
              have hcm : H.toForest.IsAncestor c m := H.toForest.isAncestor_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega)
              have hnc : isNorm c = true := by
                by_contra hnf
                have hcf : isNorm c = false := Bool.eq_false_iff.mpr hnf
                have hstop : ∀ (t : ℕ) (w : Fin H.K), H.toForest.IsAncestor c w → H.depth w - H.depth c = t →
                    H.toForest.IsAncestor c (cr w) := by
                  intro t
                  induction t with
                  | zero =>
                    intro w hcw hdt
                    have hdeq : H.depth c = H.depth w := by
                      have h1 := hcw.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
                    have heq : c = w := by
                      have ha := hcw.2; simp only [OrderedHierarchy.toForest_depth] at ha
                      rw [hdeq, H.toForest_ancestorAt_depth] at ha; exact ha.symm
                    subst heq; rw [hcr_f c hcf]; exact H.toForest.isAncestor_refl c
                  | succ t iht =>
                    intro w hcw hdt
                    by_cases hnw : isNorm w = true
                    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hisNorm_int w hnw).2
                      have hne : c ≠ w := fun h => by subst h; omega
                      have hcp := H.toForest.isAncestor_of_parent_ne hp hcw hne
                      have hdp := H.depth_child w p hp
                      rw [hcr_t w p hnw hp]; exact iht p hcp (by omega)
                    · rw [hcr_f w (Bool.eq_false_iff.mpr hnw)]; exact hcw
                have hccrm := hstop (H.depth m - H.depth c) m hcm rfl
                rw [hcrm] at hccrm
                have hcx := H.toForest.isAncestor_trans hccrm (hcr_anc x)
                have h1 := hcx.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
              have hcrc : cr c = cr x := hcr_t c x hnc hpc
              have hle1 : out ≤ cmSpec c := hm.2.1 c ((sf.ch_mem x c).mpr hpc) hnc
              have hle2 : cmSpec c ≤ H.height m :=
                (hcmSpec_props c (hisNorm_int c hnc).1).2 m hmI hcm (hcrm.trans hcrc.symm)
              exact hle1.trans hle2
          · -- cmSpec x ≤ out
            rcases hm.2.2 with heq | ⟨c, hc, hnc, heq⟩
            · rw [heq]; exact (hcmSpec_props x hI).2 x hI (H.toForest.isAncestor_refl x) rfl
            · rw [heq]
              have hpc : H.parent c = some x := (sf.ch_mem x c).mp hc
              have hcI := (hisNorm_int c hnc).1
              obtain ⟨m, hmI, hcm, hcrm, hhm⟩ := (hcmSpec_props c hcI).1
              rw [← hhm]
              exact (hcmSpec_props x hI).2 m hmI
                (H.toForest.isAncestor_trans (H.toForest.isAncestor_parent hpc) hcm)
                (hcrm.trans (hcr_t c x hnc hpc))
        · have hF : H.isInternal x = false := Bool.eq_false_iff.mpr hI
          simp only [hF, Bool.false_eq_true, ↓reduceIte, Comp.emit_val]
          exact ⟨False.elim, fun _ _ => trivial⟩
      have hrec := ih (step arr x).val hrest_nd hrest_sort (fun v hv hvI => by
        by_cases hvx : v = x
        · subst hvx; exact hstep_val.1 hvI
        · rw [hstep_val.2 v hvx]
          exact hnot v (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hvr
            · exact hvx rfl
            · exact hv hvr) hvI)
      exact ⟨hrec.1, by omega⟩
  have h := hgen sf.depthOrd.reverse (fun _ => 0) hrev_nd hrev_sort
    (fun u hu _ => absurd (hrev_perm.mem_iff.mpr (List.mem_finRange u)) hu)
  refine ⟨fun u hu => ?_, ?_⟩
  · change (∃ m, H.isInternal m = true ∧ H.toForest.IsAncestor u m ∧ cr m = cr u ∧
        H.height m = (Comp.foldlM step (fun _ => 0) sf.depthOrd.reverse).val u) ∧
      ∀ v, H.isInternal v = true → H.toForest.IsAncestor u v → cr v = cr u →
        (Comp.foldlM step (fun _ => 0) sf.depthOrd.reverse).val u ≤ H.height v
    rw [h.1 u hu]; exact hcmSpec_props u hu
  · have hsum_eq : (sf.depthOrd.reverse.map fun u => 8 * (sf.ch u).length + 7).sum =
        ∑ u : Fin H.K, (8 * (sf.ch u).length + 7) := by
      rw [(hrev_perm.map _).sum_eq, ← Fin.sum_univ_def]
    have hcost_le := h.2; rw [hsum_eq] at hcost_le
    have hsum_ch : (∑ u : Fin H.K, (sf.ch u).length) ≤ H.K := by
      have hcard : ∀ u : Fin H.K, (sf.ch u).length =
          (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card := fun u => by
        rw [← List.toFinset_card_of_nodup (sf.ch_nd u)]; congr 1; ext c; simp [sf.ch_mem]
      simp_rw [hcard]
      have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin H.K)) : Set (Fin H.K))
          (fun u => Finset.univ.filter fun c : Fin H.K => H.parent c = some u) := by
        intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact hne (Option.some.inj h2.2)
      calc ∑ u : Fin H.K, (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card
          = ((Finset.univ : Finset (Fin H.K)).biUnion _).card := (Finset.card_biUnion hpair).symm
        _ ≤ (Finset.univ : Finset (Fin H.K)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = H.K := by simp
    have hsplit : (∑ u : Fin H.K, (8 * (sf.ch u).length + 7)) =
        8 * (∑ u : Fin H.K, (sf.ch u).length) + 7*H.K := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    change (Comp.foldlM step (fun _ => 0) sf.depthOrd.reverse).cost ≤ _; omega

/-- Core Lemma 4.3 Mass-Charging Bound: total table crossings across all normalization links
is at most `16 * H.c0 * D.N`. -/
private theorem total_crossings_le {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (sf : SelectedForestData H)
    (wLoc S : Fin H.K → ℝ)
    (hwLoc : ∀ u, wLoc u = if H.isInternal u = true then
      H.height u + ((sf.treeLinks u).map (·.weight)).sum else 0)
    (hS : ∀ u, S u = ∑ v ∈ Finset.univ.filter (fun v : Fin H.K =>
      H.toForest.IsAncestor u v ∧ H.isInternal v = true), wLoc v)
    (isNorm : Fin H.K → Bool)
    (hisNorm : ∀ u, isNorm u = true ↔ H.isInternal u = true ∧ ∃ p, H.parent u = some p ∧ H.height p ≤ 4 * S u)
    (cr : Fin H.K → Fin H.K)
    (hcr_f : ∀ u, isNorm u = false → cr u = u)
    (hcr_t : ∀ u p, isNorm u = true → H.parent u = some p → cr u = cr p)
    (hcr_anc : ∀ u, H.toForest.IsAncestor (cr u) u)
    (hcr_path : ∀ u v, H.toForest.IsAncestor u v → cr u = cr v →
      ∀ a, H.toForest.IsAncestor u a → H.toForest.IsAncestor a v → a ≠ u → isNorm a = true)
    (cm : Fin H.K → ℝ)
    (hcm_pos : ∀ r, H.isInternal r = true → isNorm r = false → 0 < cm r)
    (tblIdx : Fin H.K → ℕ)
    (htbl_bounds : ∀ u, H.isInternal u = true →
      (2 : ℝ) ^ (tblIdx u) * cm (cr u) ≤ H.height u ∧
      H.height u < (2 : ℝ) ^ (tblIdx u + 1) * cm (cr u)) :
    let normNodes := Finset.univ.filter (fun u : Fin H.K => isNorm u = true)
    let cross : Fin H.K → ℕ := fun u =>
      match H.parent u with
      | none => 0
      | some p => tblIdx p - tblIdx u
    ((∑ u ∈ normNodes, cross u : ℕ) : ℝ) ≤ 16 * H.c0 * (D.N : ℝ) := by
  intro normNodes cross
  have hwLoc_nn : ∀ u, 0 ≤ wLoc u := fun u => by
    rw [hwLoc u]; split_ifs with hI
    · exact add_nonneg (le_of_lt (H.height_pos u hI))
        (List.sum_nonneg fun x hx => by obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hx; exact lk.weight_nonneg)
    · exact le_refl 0
  have hS_mono : ∀ {a b : Fin H.K}, H.toForest.IsAncestor a b → S b ≤ S a := fun {a b} hab => by
    rw [hS a, hS b]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => hwLoc_nn v)
    intro v hv; obtain ⟨hbv, hvI⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.isAncestor_trans hab hbv, hvI⟩
  have hh_le_S : ∀ u, H.isInternal u = true → H.height u ≤ S u := fun u hI => by
    rw [hS u]
    have hu_mem : u ∈ Finset.univ.filter (fun v : Fin H.K => H.toForest.IsAncestor u v ∧ H.isInternal v = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.isAncestor_refl u, hI⟩
    have h1 : wLoc u ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin H.K => H.toForest.IsAncestor u v ∧ H.isInternal v = true), wLoc v :=
      Finset.single_le_sum (fun v _ => hwLoc_nn v) hu_mem
    have h2 : H.height u ≤ wLoc u := by
      rw [hwLoc u]; simp only [hI, ↓reduceIte]
      have hnn : 0 ≤ ((sf.treeLinks u).map (·.weight)).sum :=
        List.sum_nonneg fun x hx => by obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hx; exact lk.weight_nonneg
      linarith
    linarith
  -- Step 1: For each normNode C with parent P, each crossed point t = 2^j * cm(cr C) (tblIdx C < j ≤ tblIdx P)
  -- satisfies `1 ≤ ∑_{u below C internal} 4 * wLoc u / t` because `t ≤ H.height P ≤ 4 * S C`!
  have hcross_charge : ∀ C ∈ normNodes,
      (cross C : ℝ) ≤
        ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.toForest.IsAncestor C u ∧ H.isInternal u = true),
          4 * wLoc u *
            ((List.range (cross C)).map fun d => 1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum := by
    intro C hC
    have hCn : isNorm C = true := (Finset.mem_filter.mp hC).2
    obtain ⟨hCI, P, hP, hP4S⟩ := (hisNorm C).mp hCn
    have hPI : H.isInternal P = true := H.isInternal_of_parent hP
    have hcrCP : cr C = cr P := hcr_t C P hCn hP
    have hcm_p : 0 < cm (cr C) := by
      have hlt := (htbl_bounds C hCI).2
      have hpos := H.height_pos C hCI
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (tblIdx C + 1) := by positivity
      nlinarith
    have hcross_eq : cross C = tblIdx P - tblIdx C := by simp [cross, hP]
    rw [hcross_eq]
    have hterm : ∀ d ∈ List.range (tblIdx P - tblIdx C),
        (1 : ℝ) ≤ (4 * S C) * (1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))) := by
      intro d hd
      rw [List.mem_range] at hd
      have hjle : tblIdx C + 1 + d ≤ tblIdx P := by omega
      have ht_le_P : (2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C) ≤ H.height P := by
        have h1 : (2 : ℝ) ^ (tblIdx C + 1 + d) ≤ (2 : ℝ) ^ (tblIdx P) :=
          pow_le_pow_right₀ (by norm_num) hjle
        have h2 := (htbl_bounds P hPI).1
        rw [← hcrCP] at h2
        nlinarith
      have ht_pos : 0 < (2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C) := by positivity
      rw [mul_one_div, le_div_iff₀ ht_pos, one_mul]
      linarith
    have hsum_ge : ((tblIdx P - tblIdx C : ℕ) : ℝ) ≤
        (4 * S C) * ((List.range (tblIdx P - tblIdx C)).map fun d =>
          1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum := by
      have h1 : ((tblIdx P - tblIdx C : ℕ) : ℝ) = ((List.range (tblIdx P - tblIdx C)).map fun _ => (1 : ℝ)).sum := by
        simp
      rw [h1, ← List.sum_map_mul_left]
      have hle_list : ∀ (l : List ℕ) (f g : ℕ → ℝ), (∀ x ∈ l, f x ≤ g x) →
          (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons a tl iht =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg a List.mem_cons_self) (iht fun x hx => hfg x (List.mem_cons_of_mem _ hx))
      exact hle_list _ _ _ hterm
    refine hsum_ge.trans (le_of_eq ?_)
    rw [hS C, Finset.mul_sum, Finset.sum_mul]
  -- Step 2: Swap sums and bound per internal node `u` using `sum_inv_le_two_div`!
  have hswap : ((∑ C ∈ normNodes, cross C : ℕ) : ℝ) ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
        4 * wLoc u *
          ∑ C ∈ normNodes.filter (fun C => H.toForest.IsAncestor C u),
            ((List.range (cross C)).map fun d => 1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum := by
    calc ((∑ C ∈ normNodes, cross C : ℕ) : ℝ)
        = ∑ C ∈ normNodes, (cross C : ℝ) := by push_cast; rfl
      _ ≤ ∑ C ∈ normNodes,
            ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.toForest.IsAncestor C u ∧ H.isInternal u = true),
              4 * wLoc u *
                ((List.range (cross C)).map fun d => 1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum :=
          Finset.sum_le_sum hcross_charge
      _ = ∑ C ∈ normNodes, ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
            if H.toForest.IsAncestor C u then
              4 * wLoc u * ((List.range (cross C)).map fun d => 1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum
            else 0 := by
          apply Finset.sum_congr rfl; intro C _
          rw [← Finset.sum_filter]
          congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      _ = ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
            ∑ C ∈ normNodes,
              if H.toForest.IsAncestor C u then
                4 * wLoc u * ((List.range (cross C)).map fun d => 1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum
              else 0 := Finset.sum_comm
      _ = ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
            4 * wLoc u *
              ∑ C ∈ normNodes.filter (fun C => H.toForest.IsAncestor C u),
                ((List.range (cross C)).map fun d => 1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum := by
          apply Finset.sum_congr rfl; intro u _
          rw [← Finset.sum_filter, Finset.mul_sum]
  -- Step 3: For each internal node `u`, collect all crossed points along its ancestors in increasing order!
  have hper_u : ∀ u : Fin H.K, H.isInternal u = true →
      (∑ C ∈ normNodes.filter (fun C => H.toForest.IsAncestor C u),
        ((List.range (cross C)).map fun d => 1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum) ≤
      2 / H.height u := by
    intro u huI
    -- Build the list of all crossed points going up from u (t = 0, 1, ..., depth u)
    let ptsAt : Fin H.K → List ℝ := fun C =>
      if isNorm C = true then
        (List.range (cross C)).map fun d => (2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C)
      else []
    let allPts : List ℝ :=
      ((List.range (H.depth u + 1)).map (fun t => H.toForest.ancestorUp u t)).flatMap ptsAt
    -- First, the Finset sum equals `(allPts.map (1 / ·)).sum`
    have hsum_pts : (∑ C ∈ normNodes.filter (fun C => H.toForest.IsAncestor C u),
        ((List.range (cross C)).map fun d => 1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum) =
        (allPts.map fun t => 1 / t).sum := by
      have hancs_nd : ((List.range (H.depth u + 1)).map (fun t => H.toForest.ancestorUp u t)).Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro t1 ht1 t2 ht2 heq
        rw [List.mem_range] at ht1 ht2
        have hd := congrArg H.depth heq
        change H.toForest.depth (H.toForest.ancestorUp u t1) = H.toForest.depth (H.toForest.ancestorUp u t2) at hd
        rw [H.toForest.depth_ancestorUp, H.toForest.depth_ancestorUp] at hd
        simp only [OrderedHierarchy.toForest_depth] at hd; omega
      dsimp only [allPts]
      have hflat_sum : ∀ {α : Type} (l : List α) (f : α → List ℝ),
          (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
        intro α l f; induction l with | nil => simp | cons a tl ih => simp [ih]
      rw [List.map_flatMap, hflat_sum]
      have hfin : (List.map (fun x => ((ptsAt x).map fun t => 1 / t).sum)
          ((List.range (H.depth u + 1)).map (fun t => H.toForest.ancestorUp u t))).sum =
          ∑ C ∈ ((List.range (H.depth u + 1)).map (fun t => H.toForest.ancestorUp u t)).toFinset,
            ((ptsAt C).map fun t => 1 / t).sum := by
        have h1 : ∀ (l : List (Fin H.K)) (f : Fin H.K → ℝ), l.Nodup →
            (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
          intro l f hnd
          induction l with
          | nil => simp
          | cons a tl iht =>
            obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, List.sum_cons, List.toFinset_cons,
              Finset.sum_insert (List.mem_toFinset.not.mpr ha), iht htl]
        exact h1 _ _ hancs_nd
      rw [hfin]
      have hset_eq : ((List.range (H.depth u + 1)).map (fun t => H.toForest.ancestorUp u t)).toFinset =
          Finset.univ.filter (fun C : Fin H.K => H.toForest.IsAncestor C u) := by
        ext C
        simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_filter,
          Finset.mem_univ, true_and, H.toForest.isAncestor_iff_ancestorUp, OrderedHierarchy.toForest_depth]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
      rw [hset_eq]
      have hfilt_eq : normNodes.filter (fun C => H.toForest.IsAncestor C u) =
          (Finset.univ.filter (fun C : Fin H.K => H.toForest.IsAncestor C u)).filter (fun C => isNorm C = true) := by
        ext C; simp [normNodes, and_comm]
      rw [hfilt_eq, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro C _
      dsimp only [ptsAt]
      by_cases hC : isNorm C = true
      · simp only [hC, ↓reduceIte, List.map_map]; congr 1
      · simp [hC]
    rw [hsum_pts]
    -- Now prove every element of `allPts` is ≥ H.height u, and consecutive elements at least double!
    -- Track pairs `(C, t)` in `allPairs` to prove the doubling property cleanly!
    let pairsAt : Fin H.K → List (Fin H.K × ℝ) := fun C =>
      if isNorm C = true then
        (List.range (cross C)).map fun d => (C, (2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))
      else []
    let allPairs : List (Fin H.K × ℝ) :=
      ((List.range (H.depth u + 1)).map (fun t => H.toForest.ancestorUp u t)).flatMap pairsAt
    have hallPts_eq : allPts = allPairs.map Prod.snd := by
      dsimp only [allPts, allPairs]
      rw [List.map_flatMap]
      congr 1; funext C; dsimp only [ptsAt, pairsAt]
      split_ifs <;> simp [List.map_map]
    -- Each `(C, t)` in `allPairs` satisfies: `isNorm C = true`, `H.height C < t ≤ H.height P`, and `t = 2^j * cm(cr C)`
    -- Moreover `allPairs` is pairwise ordered so that if `(C1, t1)` precedes `(C2, t2)`, then `2 * t1 ≤ t2`!
    have hpair_ge : ∀ p ∈ allPairs, H.height u ≤ p.2 := by
      intro ⟨C, t⟩ hp
      dsimp only [allPairs] at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨C', hC'_m, hp'⟩ := hp
      rw [List.mem_map] at hC'_m
      obtain ⟨step, hstep, rfl⟩ := hC'_m
      dsimp only [pairsAt] at hp'
      split_ifs at hp' with hCn
      · rw [List.mem_map] at hp'
        obtain ⟨d, hd, heq⟩ := hp'
        cases heq
        have hCI : H.isInternal (H.toForest.ancestorUp u step) = true := ((hisNorm _).mp hCn).1
        have hltC : H.height (H.toForest.ancestorUp u step) <
            (2 : ℝ) ^ (tblIdx (H.toForest.ancestorUp u step) + 1) * cm (cr (H.toForest.ancestorUp u step)) :=
          (htbl_bounds _ hCI).2
        have hcm_p : 0 < cm (cr (H.toForest.ancestorUp u step)) := by
          have := H.height_pos _ hCI; have : (0 : ℝ) < (2 : ℝ) ^ (tblIdx (H.toForest.ancestorUp u step) + 1) := by positivity
          nlinarith
        have hpow_le : (2 : ℝ) ^ (tblIdx (H.toForest.ancestorUp u step) + 1) ≤
            (2 : ℝ) ^ (tblIdx (H.toForest.ancestorUp u step) + 1 + d) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hu_le_C : H.height u ≤ H.height (H.toForest.ancestorUp u step) :=
          H.height_le_of_isAnc huI (H.toForest.isAncestor_ancestorUp u step)
        nlinarith
      · exact absurd hp' List.not_mem_nil
    have hpair_doub : allPairs.Pairwise (fun p1 p2 => 2 * p1.2 ≤ p2.2) := by
      -- Prove via List.pairwise_flatMap on ancestor list ordered by increasing `t`!
      have hrange_pw : (List.range (H.depth u + 1)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
      have hflat_pw : ∀ (ts : List ℕ), ts.Pairwise (· < ·) → (∀ t ∈ ts, t ≤ H.depth u) →
          (ts.flatMap fun t => pairsAt (H.toForest.ancestorUp u t)).Pairwise (fun p1 p2 => 2 * p1.2 ≤ p2.2) := by
        intro ts hts_pw hts_le
        induction ts with
        | nil => simp
        | cons t0 rest ih =>
          obtain ⟨ht0_lt, hrest_pw⟩ := List.pairwise_cons.mp hts_pw
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨?_, ih hrest_pw (fun t ht => hts_le t (List.mem_cons_of_mem _ ht)), ?_⟩
          · -- Within a single node C0 = ancestorUp u t0: consecutive powers of 2 at least double!
            set C0 := H.toForest.ancestorUp u t0
            dsimp only [pairsAt]
            split_ifs with hCn
            · have hCI := ((hisNorm C0).mp hCn).1
              have hcm_p : 0 < cm (cr C0) := by
                have := (htbl_bounds C0 hCI).2
                have := H.height_pos C0 hCI
                have : (0 : ℝ) < (2 : ℝ) ^ (tblIdx C0 + 1) := by positivity
                nlinarith
              rw [List.pairwise_map]
              refine List.Pairwise.imp ?_ (by
                rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij] :
                (List.range (cross C0)).Pairwise (· < ·))
              intro d1 d2 hd12
              have hpow : (2 : ℝ) ^ (tblIdx C0 + 1 + d1 + 1) ≤ (2 : ℝ) ^ (tblIdx C0 + 1 + d2) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have h2eq : 2 * ((2 : ℝ) ^ (tblIdx C0 + 1 + d1) * cm (cr C0)) =
                  (2 : ℝ) ^ (tblIdx C0 + 1 + d1 + 1) * cm (cr C0) := by rw [pow_succ]; ring
              rw [h2eq]; nlinarith
            · exact List.Pairwise.nil
          · -- Between C1 = ancestorUp u t0 and C2 = ancestorUp u t2 with t0 < t2 ≤ depth u!
            intro ⟨C1, val1⟩ hp1 ⟨C2, val2⟩ hp2
            set A1 := H.toForest.ancestorUp u t0
            dsimp only [pairsAt] at hp1
            split_ifs at hp1 with hA1n
            · rw [List.mem_map] at hp1
              obtain ⟨d1, hd1, heq1⟩ := hp1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
              rw [List.mem_flatMap] at hp2
              obtain ⟨t2, ht2_m, hp2'⟩ := hp2
              set A2 := H.toForest.ancestorUp u t2
              dsimp only [pairsAt] at hp2'
              split_ifs at hp2' with hA2n
              · rw [List.mem_map] at hp2'
                obtain ⟨d2, hd2, heq2⟩ := hp2'
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
                obtain ⟨hA1I, P1, hP1, _⟩ := (hisNorm A1).mp hA1n
                obtain ⟨hA2I, P2, hP2, _⟩ := (hisNorm A2).mp hA2n
                have hP1I := H.isInternal_of_parent hP1
                have hcr1 : cr A1 = cr P1 := hcr_t A1 P1 hA1n hP1
                have hcm1_p : 0 < cm (cr A1) := by
                  have := (htbl_bounds A1 hA1I).2
                  have := H.height_pos A1 hA1I
                  have : (0 : ℝ) < (2 : ℝ) ^ (tblIdx A1 + 1) := by positivity
                  nlinarith
                have hcm2_p : 0 < cm (cr A2) := by
                  have := (htbl_bounds A2 hA2I).2
                  have := H.height_pos A2 hA2I
                  have : (0 : ℝ) < (2 : ℝ) ^ (tblIdx A2 + 1) := by positivity
                  nlinarith
                -- val1 ≤ H.height P1 and H.height A2 < val2
                rw [List.mem_range] at hd1 hd2
                have hcross1 : cross A1 = tblIdx P1 - tblIdx A1 := by simp [cross, hP1]
                rw [hcross1] at hd1
                have hval1_le_P1 : (2 : ℝ) ^ (tblIdx A1 + 1 + d1) * cm (cr A1) ≤ H.height P1 := by
                  have h1 : (2 : ℝ) ^ (tblIdx A1 + 1 + d1) ≤ (2 : ℝ) ^ (tblIdx P1) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                  have h2 := (htbl_bounds P1 hP1I).1; rw [← hcr1] at h2; nlinarith
                have hA2_lt_val2 : H.height A2 < (2 : ℝ) ^ (tblIdx A2 + 1 + d2) * cm (cr A2) := by
                  have h1 : (2 : ℝ) ^ (tblIdx A2 + 1) ≤ (2 : ℝ) ^ (tblIdx A2 + 1 + d2) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                  have h2 := (htbl_bounds A2 hA2I).2; nlinarith
                -- Also A2 is an ancestor of P1!
                have ht0_lt_t2 : t0 < t2 := ht0_lt t2 ht2_m
                have ht2_le : t2 ≤ H.depth u := hts_le t2 (List.mem_cons_of_mem _ ht2_m)
                have hP1_eq : P1 = H.toForest.ancestorUp u (t0 + 1) := by
                  have h1 : H.toForest.ancestorUp A1 1 = P1 := by simp [RootedForest.ancestorUp, hP1]
                  rw [← h1, H.toForest.ancestorUp_add]
                have hA2_anc_P1 : H.toForest.IsAncestor A2 P1 := by
                  rw [H.toForest.isAncestor_iff_ancestorUp]
                  refine ⟨t2 - (t0 + 1), ?_, ?_⟩
                  · rw [hP1_eq, H.toForest.depth_ancestorUp]; simp only [OrderedHierarchy.toForest_depth]; omega
                  · rw [hP1_eq, H.toForest.ancestorUp_add]; congr 1; omega
                have hP1_le_A2 : H.height P1 ≤ H.height A2 := H.height_le_of_isAnc hP1I hA2_anc_P1
                -- Case split: same table (`cr A1 = cr A2`) vs table break (`cr A1 ≠ cr A2`)!
                by_cases hsame : cr A1 = cr A2
                · -- Same table: both are powers of 2 times `cm (cr A1)` with strict `<`, hence at least double!
                  rw [← hsame] at hA2_lt_val2 ⊢
                  have hlt : (2 : ℝ) ^ (tblIdx A1 + 1 + d1) * cm (cr A1) <
                      (2 : ℝ) ^ (tblIdx A2 + 1 + d2) * cm (cr A1) :=
                    lt_of_le_of_lt (hval1_le_P1.trans hP1_le_A2) hA2_lt_val2
                  have hlt_pow : (2 : ℝ) ^ (tblIdx A1 + 1 + d1) < (2 : ℝ) ^ (tblIdx A2 + 1 + d2) :=
                    lt_of_mul_lt_mul_right hlt (le_of_lt hcm1_p)
                  have hexp_lt : tblIdx A1 + 1 + d1 < tblIdx A2 + 1 + d2 := by
                    by_contra hge; push Not at hge
                    have : (2 : ℝ) ^ (tblIdx A2 + 1 + d2) ≤ (2 : ℝ) ^ (tblIdx A1 + 1 + d1) :=
                      pow_le_pow_right₀ (by norm_num) hge
                    linarith
                  have hpow : (2 : ℝ) ^ (tblIdx A1 + 1 + d1 + 1) ≤ (2 : ℝ) ^ (tblIdx A2 + 1 + d2) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                  have h2eq : 2 * ((2 : ℝ) ^ (tblIdx A1 + 1 + d1) * cm (cr A1)) =
                      (2 : ℝ) ^ (tblIdx A1 + 1 + d1 + 1) * cm (cr A1) := by rw [pow_succ]; ring
                  rw [h2eq]; nlinarith
                · -- Table break! Between P1 and A2 there exists a non-norm link (B, Q) with 4 * S B < H.height Q!
                  -- Take B = cr P1! Since cr A1 = cr P1 ≠ cr A2 and A2 is ancestor of P1:
                  -- Can A2 be below cr P1? If cr P1 is ancestor of A2, then cr A2 = cr P1 (since path from cr P1 to P1 is all norm)!
                  -- Actually, we can find B along the path from P1 up to A2 with isNorm B = false!
                  have hex_break : ∃ B Q : Fin H.K, H.isInternal B = true ∧ isNorm B = false ∧
                      H.parent B = some Q ∧ H.toForest.IsAncestor B P1 ∧ H.toForest.IsAncestor A2 Q := by
                    -- By induction on `t2 - (t0 + 1)`, if every node on path from P1 to A2 (excluding A2) had isNorm = true,
                    -- then cr P1 = cr A2, contradiction!
                    have hwalk : ∀ (k : ℕ) (w : Fin H.K), H.isInternal w = true →
                        H.toForest.IsAncestor A2 w → H.depth w - H.depth A2 = k → cr w ≠ cr A2 →
                        ∃ B Q : Fin H.K, H.isInternal B = true ∧ isNorm B = false ∧
                          H.parent B = some Q ∧ H.toForest.IsAncestor B w ∧ H.toForest.IsAncestor A2 Q := by
                      intro k
                      induction k with
                      | zero =>
                        intro w _ haw hdk hne
                        have hdeq : H.depth A2 = H.depth w := by
                          have h1 := haw.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
                        have heq : A2 = w := by
                          have := haw.2; change H.toForest.ancestorAt w (H.depth A2) = A2 at this
                          rw [hdeq, H.toForest_ancestorAt_depth] at this; exact this.symm
                        exact absurd (congrArg cr heq.symm) hne
                      | succ k ihk =>
                        intro w hwI haw hdk hne
                        have hw_ne : w ≠ A2 := fun h => by subst h; omega
                        cases hpw : H.parent w with
                        | none => have := H.depth_root w hpw; omega
                        | some q =>
                          have haq : H.toForest.IsAncestor A2 q := H.toForest.isAncestor_of_parent_ne hpw haw hw_ne.symm
                          by_cases hnw : isNorm w = true
                          · have hcrw : cr w = cr q := hcr_t w q hnw hpw
                            obtain ⟨B, Q, hBI, hBn, hBQ, hBq, hA2Q⟩ :=
                              ihk q (H.isInternal_of_parent hpw) haq (by have := H.depth_child w q hpw; omega)
                                (hcrw ▸ hne)
                            exact ⟨B, Q, hBI, hBn, hBQ, H.toForest.isAncestor_trans hBq (H.toForest.isAncestor_parent hpw), hA2Q⟩
                          · exact ⟨w, q, hwI, Bool.eq_false_iff.mpr hnw, hpw, H.toForest.isAncestor_refl w, haq⟩
                    exact hwalk (H.depth P1 - H.depth A2) P1 hP1I hA2_anc_P1 rfl (hcr1 ▸ hsame)
                  obtain ⟨B, Q, hBI, hBn, hBQ, hBP1, hA2Q⟩ := hex_break
                  have h4SB : 4 * S B < H.height Q := by
                    by_contra hge; push Not at hge
                    have ht : isNorm B = true := (hisNorm B).mpr ⟨hBI, Q, hBQ, hge⟩
                    rw [hBn] at ht; exact Bool.noConfusion ht
                  have hP1_S : H.height P1 ≤ S B := (hh_le_S P1 hP1I).trans (hS_mono hBP1)
                  have hQ_A2 : H.height Q ≤ H.height A2 := H.height_le_of_isAnc (H.isInternal_of_parent hBQ) hA2Q
                  have hval1_nn : 0 ≤ (2 : ℝ) ^ (tblIdx A1 + 1 + d1) * cm (cr A1) := by positivity
                  linarith
              · exact absurd hp2' List.not_mem_nil
            · exact absurd hp1 List.not_mem_nil
      have h := hflat_pw (List.range (H.depth u + 1)) hrange_pw (fun t ht => by rw [List.mem_range] at ht; omega)
      simpa [allPairs, List.flatMap_map] using h
    rw [hallPts_eq]
    apply sum_inv_le_two_div (H.height_pos u huI)
    · intro t ht; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht; exact hpair_ge p hp
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (List.pairwise_iff_getElem.mp hpair_doub) i (i + 1) (by omega) hi (by omega)
  -- Step 4: Multiply by `4 * wLoc u` and sum over internal `u`!
  have hbound_u : ∀ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
      4 * wLoc u *
        (∑ C ∈ normNodes.filter (fun C => H.toForest.IsAncestor C u),
          ((List.range (cross C)).map fun d => 1 / ((2 : ℝ) ^ (tblIdx C + 1 + d) * cm (cr C))).sum) ≤
      8 * H.c0 * ((sf.ch u).length : ℝ) := by
    intro u hu
    have huI : H.isInternal u = true := (Finset.mem_filter.mp hu).2
    have hpos : 0 < H.height u := H.height_pos u huI
    have hw_le : wLoc u ≤ ((sf.ch u).length : ℝ) * H.c0 * H.height u := by
      rw [hwLoc u]; simp only [huI, ↓reduceIte]
      have hsum_lk : ((sf.treeLinks u).map (·.weight)).sum ≤
          ((sf.treeLinks u).length : ℝ) * (H.c0 * H.height u) := by
        have hgen : ∀ (ls : List (PhysLink D)), (∀ lk ∈ ls, lk.weight ≤ H.c0 * H.height u) →
            (ls.map (·.weight)).sum ≤ (ls.length : ℝ) * (H.c0 * H.height u) := by
          intro ls
          induction ls with
          | nil => intro _; simp
          | cons lk tl ih =>
            intro hlk
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := hlk lk List.mem_cons_self
            have h2 := ih (fun x hx => hlk x (List.mem_cons_of_mem _ hx))
            linarith
        exact hgen (sf.treeLinks u) (fun lk hlk => (sf.treeLinks_bound u huI lk hlk).1)
      have hlen : (sf.treeLinks u).length = (sf.ch u).length - 1 := sf.treeLinks_len u huI
      have hdeg2 : 1 ≤ (sf.ch u).length := by
        have hc : (sf.ch u).length = (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card := by
          rw [← List.toFinset_card_of_nodup (sf.ch_nd u)]; congr 1; ext c; simp [sf.ch_mem]
        have := H.internal_deg_ge_two u huI; omega
      have hcast : ((sf.treeLinks u).length : ℝ) = ((sf.ch u).length : ℝ) - 1 := by
        rw [hlen, Nat.cast_sub hdeg2, Nat.cast_one]
      have hc0 := H.c0_ge_one
      have hhc0 : H.height u ≤ H.c0 * H.height u := by nlinarith
      nlinarith
    have hinv := hper_u u huI
    have h4w_nn : 0 ≤ 4 * wLoc u := by linarith [hwLoc_nn u]
    calc 4 * wLoc u * (∑ C ∈ normNodes.filter (fun C => H.toForest.IsAncestor C u), _)
        ≤ 4 * wLoc u * (2 / H.height u) := mul_le_mul_of_nonneg_left hinv h4w_nn
      _ = 8 * (wLoc u / H.height u) := by ring
      _ ≤ 8 * (((sf.ch u).length : ℝ) * H.c0) := by
          gcongr
          rw [div_le_iff₀ hpos]; exact hw_le
      _ = 8 * H.c0 * ((sf.ch u).length : ℝ) := by ring
  have hsum_deg : (∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true), ((sf.ch u).length : ℝ)) ≤
      2 * (D.N : ℝ) := by
    have hnat : (∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true), (sf.ch u).length) ≤ 2 * D.N := by
      have hcard : ∀ u : Fin H.K, (sf.ch u).length =
          (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card := fun u => by
        rw [← List.toFinset_card_of_nodup (sf.ch_nd u)]; congr 1; ext c; simp [sf.ch_mem]
      simp_rw [hcard]
      have hcc := H.card_counts.2.1; dsimp only at hcc
      have hK := H.K_le_two_mul_N
      omega
    exact_mod_cast hnat
  calc ((∑ C ∈ normNodes, cross C : ℕ) : ℝ)
      ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
          4 * wLoc u * ∑ C ∈ normNodes.filter (fun C => H.toForest.IsAncestor C u), _ := hswap
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
          8 * H.c0 * ((sf.ch u).length : ℝ) := Finset.sum_le_sum hbound_u
    _ = 8 * H.c0 * ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
          ((sf.ch u).length : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 8 * H.c0 * (2 * (D.N : ℝ)) := by
          have hc0 : 0 ≤ 8 * H.c0 := by linarith [H.c0_ge_one]
          exact mul_le_mul_of_nonneg_left hsum_deg hc0
    _ = 16 * H.c0 * (D.N : ℝ) := by ring


private theorem assignUnits_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (sf : SelectedForestData H) (isNorm : Fin H.K → Bool)
    (hisNorm_int : ∀ u, isNorm u = true → H.isInternal u = true ∧ (H.parent u).isSome)
    (cr : Fin H.K → Fin H.K)
    (hcr_f : ∀ u, isNorm u = false → cr u = u)
    (hcr_t : ∀ u p, isNorm u = true → H.parent u = some p → cr u = cr p)
    (hcr_false : ∀ u, isNorm (cr u) = false)
    (hcr_anc : ∀ u, H.toForest.IsAncestor (cr u) u)
    (hcr_int : ∀ u, H.isInternal u = true → H.isInternal (cr u) = true)
    (cm : Fin H.K → ℝ)
    (hcm_ex : ∀ u, H.isInternal u = true →
      ∃ m : Fin H.K, H.isInternal m = true ∧ H.toForest.IsAncestor u m ∧ cr m = cr u ∧ H.height m = cm u)
    (hcm_min : ∀ u, H.isInternal u = true →
      ∀ v : Fin H.K, H.isInternal v = true → H.toForest.IsAncestor u v → cr v = cr u → cm u ≤ H.height v) :
    let res := (assignUnits H isNorm cr cm sf.depthOrd).val
    let tbls := res.1; let tblIdx := res.2.1; let nuOrig := res.2.2
    (∀ u, H.isInternal u = true →
      nuOrig u = (2 : ℝ) ^ (tblIdx u) * cm (cr u) ∧
      (2 : ℝ) ^ (tblIdx u) * cm (cr u) ≤ H.height u ∧
      H.height u < (2 : ℝ) ^ (tblIdx u + 1) * cm (cr u) ∧
      H.height u / 2 < nuOrig u ∧ nuOrig u ≤ H.height u) ∧
    (∀ u p, isNorm u = true → H.parent u = some p → tblIdx u ≤ tblIdx p) ∧
    (∀ r, H.isInternal r = true → isNorm r = false →
      tblIdx r ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => isNorm u = true ∧ cr u = r),
        match H.parent u with | none => 0 | some p => tblIdx p - tblIdx u) ∧
    (assignUnits H isNorm cr cm sf.depthOrd).cost ≤
      12 * H.K + 1 + 5 * ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => isNorm u = true),
        match H.parent u with | none => 0 | some p => tblIdx p - tblIdx u := by
  have hcm_pos : ∀ r, H.isInternal r = true → 0 < cm r := fun r hr => by
    obtain ⟨m, hmI, _, _, hhm⟩ := hcm_ex r hr; rw [← hhm]; exact H.height_pos m hmI
  have hcm_le_h : ∀ u, H.isInternal u = true → cm (cr u) ≤ H.height u := fun u hu =>
    hcm_min (cr u) (hcr_int u hu) u hu (hcr_anc u) (by rw [hcr_f (cr u) (hcr_false u)])
  -- Walk `assignUnits` over `sf.depthOrd` maintaining invariants for processed nodes!
  let step : ((Fin H.K → List ℝ) × (Fin H.K → ℕ) × (Fin H.K → ℝ)) → Fin H.K →
      Comp ((Fin H.K → List ℝ) × (Fin H.K → ℕ) × (Fin H.K → ℝ)) := fun st u =>
    if H.isInternal u then
      if isNorm u then
        match H.parent u with
        | none => Comp.emit .branch st
        | some p =>
          let r := cr u
          let tbl := st.1 r
          Comp.bind (descendTable tbl (H.height u) (st.2.1 p)) fun k =>
            let nuU := if hk : k < tbl.length then tbl[k]'hk else H.height u
            Comp.emitN .arrayWrite 2 (st.1, Function.update st.2.1 u k, Function.update st.2.2 u nuU)
      else
        Comp.bind (buildDoublingTable (cm u) (H.height u)) fun tbl =>
          let kMax := tbl.length - 1
          let nuU := if hk : kMax < tbl.length then tbl[kMax]'hk else H.height u
          Comp.emitN .arrayWrite 3
            (Function.update st.1 u tbl, Function.update st.2.1 u kMax, Function.update st.2.2 u nuU)
    else Comp.emit .branch st
  let Inv (ls : List (Fin H.K)) (st : (Fin H.K → List ℝ) × (Fin H.K → ℕ) × (Fin H.K → ℝ)) : Prop :=
    (∀ r, r ∉ ls → H.isInternal r = true → isNorm r = false →
      1 ≤ (st.1 r).length ∧
      (∀ (j : ℕ) (hj : j < (st.1 r).length), (st.1 r)[j] = (2 : ℝ) ^ j * cm r) ∧
      st.2.1 r = (st.1 r).length - 1) ∧
    (∀ u, u ∉ ls → H.isInternal u = true →
      st.2.1 u < (st.1 (cr u)).length ∧
      st.2.2 u = (2 : ℝ) ^ (st.2.1 u) * cm (cr u) ∧
      (2 : ℝ) ^ (st.2.1 u) * cm (cr u) ≤ H.height u ∧
      H.height u < (2 : ℝ) ^ (st.2.1 u + 1) * cm (cr u)) ∧
    (∀ u p, u ∉ ls → isNorm u = true → H.parent u = some p → st.2.1 u ≤ st.2.1 p)
  have hnd : sf.depthOrd.Nodup := sf.depthOrd_perm.nodup_iff.mpr (List.nodup_finRange H.K)
  have hgen : ∀ (ls : List (Fin H.K)) (st : (Fin H.K → List ℝ) × (Fin H.K → ℕ) × (Fin H.K → ℝ)),
      ls.Nodup → ls.Pairwise (fun a b => H.depth a ≤ H.depth b) →
      (∀ v ∈ ls, ∀ w, w ∉ ls → H.depth w ≤ H.depth v) → Inv ls st →
      let out := (Comp.foldlM step st ls).val
      Inv [] out ∧
      (∀ r, r ∉ ls → out.1 r = st.1 r) ∧
      (∀ u, u ∉ ls → out.2.1 u = st.2.1 u ∧ out.2.2 u = st.2.2 u) ∧
      (Comp.foldlM step st ls).cost ≤
        (ls.map fun u =>
          if H.isInternal u = true then
            if isNorm u = true then
              match H.parent u with | none => 1 | some p => 2 * (out.2.1 p - out.2.1 u) + 3
            else 3 * (out.2.1 u + 1) + 4
          else 1).sum + 5*ls.length + 1 := by
    intro ls
    induction ls with
    | nil =>
      intro st _ _ _ hinv
      rw [SSSP.Primitives.Fold.nil_val]
      exact ⟨hinv, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, by simp [Comp.foldlM]⟩
    | cons x rest ih =>
      intro st hnd_x hsort_x hdep_x hinv
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd_x
      obtain ⟨hx_le, hrest_sort⟩ := List.pairwise_cons.mp hsort_x
      have hdep_rest : ∀ v ∈ rest, ∀ w, w ∉ rest → H.depth w ≤ H.depth v := by
        intro v hv w hw
        by_cases hwx : w = x
        · subst hwx; exact hx_le v hv
        · exact hdep_x v (List.mem_cons_of_mem _ hv) w (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hwr
            · exact hwx rfl
            · exact hw hwr)
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.map_cons, List.sum_cons,List.length_cons]
      have hst' : Inv rest (step st x).val ∧
          (∀ r, r ≠ x → (step st x).val.1 r = st.1 r) ∧
          (∀ u, u ≠ x → (step st x).val.2.1 u = st.2.1 u ∧ (step st x).val.2.2 u = st.2.2 u) ∧
          (step st x).cost ≤
            if H.isInternal x = true then
              if isNorm x = true then
                match H.parent x with | none => 1 | some p => 2 * ((step st x).val.2.1 p - (step st x).val.2.1 x) + 3
              else 3 * ((step st x).val.2.1 x + 1) + 4
            else 1 := by
        dsimp only [step]
        by_cases hI : H.isInternal x = true
        · simp only [hI, ↓reduceIte]
          by_cases hN : isNorm x = true
          · simp only [hN, ↓reduceIte]
            obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hisNorm_int x hN).2
            simp only [hp, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
            have hp_not : p ∉ x :: rest := by
              intro hm; rcases List.mem_cons.mp hm with rfl | hpr
              · have := H.depth_child p p hp; omega
              · have := hx_le p hpr; have := H.depth_child x p hp; omega
            have hcr_xp : cr x = cr p := hcr_t x p hN hp
            have hcr_not : cr x ∉ x :: rest := by
              intro hm; rcases List.mem_cons.mp hm with heq | hcr_r
              · have := hcr_false x; rw [heq, hN] at this; exact Bool.noConfusion this
              · have := hx_le (cr x) hcr_r; have hanc := hcr_anc x
                have hdeq : H.depth (cr x) = H.depth x := le_antisymm hanc.1 this
                have heq : cr x = x := by
                  have := hanc.2; change H.toForest.ancestorAt x (H.depth (cr x)) = cr x at this
                  rw [hdeq, H.toForest_ancestorAt_depth] at this; exact this.symm
                have := hcr_false x; rw [heq, hN] at this; exact Bool.noConfusion this
            have hr_inv := hinv.1 (cr x) hcr_not (hcr_int x hI) (hcr_false x)
            have hp_inv := hinv.2.1 p hp_not (H.isInternal_of_parent hp)
            rw [← hcr_xp] at hp_inv
            have hhh : H.height x ≤ H.height p := H.height_mono x p hI hp
            have hdesc := descendTable_spec (st.1 (cr x)) (cm (cr x)) (hcm_pos (cr x) (hcr_int x hI))
              hr_inv.2.1 (H.height x) (hcm_le_h x hI) (st.2.1 p) hp_inv.1 (lt_of_le_of_lt hhh hp_inv.2.2.2)
            set k := (descendTable (st.1 (cr x)) (H.height x) (st.2.1 p)).val
            have hk_lt : k < (st.1 (cr x)).length := lt_of_le_of_lt hdesc.1 hp_inv.1
            have hnu_eq : (if hk : k < (st.1 (cr x)).length then (st.1 (cr x))[k]'hk else H.height x) =
                (2 : ℝ) ^ k * cm (cr x) := by
              simp only [hk_lt, ↓reduceDIte]; exact hr_inv.2.1 k hk_lt
            have hpx_ne : p ≠ x := fun h => by subst h; have := H.depth_child p p hp; omega
            refine ⟨⟨?_, ?_, ?_⟩, fun _ _ => trivial, fun u hu => by simp [Function.update_of_ne hu], ?_⟩
            · intro r hr hrI hrN
              have hr_old : r ∉ x :: rest := fun hm => by
                rcases List.mem_cons.mp hm with rfl | hrr
                · rw [hN] at hrN; exact Bool.noConfusion hrN
                · exact hr hrr
              have hne : r ≠ x := fun h => by subst h; rw [hN] at hrN; exact Bool.noConfusion hrN
              simpa [Function.update_of_ne hne] using hinv.1 r hr_old hrI hrN
            · intro u hu huI
              by_cases hux : u = x
              · subst hux; simp only [Function.update_self, hnu_eq]
                exact ⟨hk_lt, trivial, hdesc.2.1, hdesc.2.2.1⟩
              · have hu_old : u ∉ x :: rest := fun hm => by
                  rcases List.mem_cons.mp hm with rfl | hur
                  · exact hux rfl
                  · exact hu hur
                simpa [Function.update_of_ne hux] using hinv.2.1 u hu_old huI
            · intro u q hu huN hq
              by_cases hux : u = x
              · subst hux
                rw [hp] at hq; cases Option.some.inj hq
                simp only [Function.update_self, Function.update_of_ne hpx_ne]; exact hdesc.1
              · have hu_old : u ∉ x :: rest := fun hm => by
                  rcases List.mem_cons.mp hm with rfl | hur
                  · exact hux rfl
                  · exact hu hur
                have hqx : q ≠ x := fun heq => by
                  subst heq
                  have hdu := H.depth_child u q hq
                  have hle := hdep_x q (List.mem_cons_self ..) u hu_old; omega
                simpa [Function.update_of_ne hux, Function.update_of_ne hqx] using hinv.2.2 u q hu_old huN hq
            · simp only [Function.update_self, Function.update_of_ne hpx_ne]
              exact Nat.add_le_add_right hdesc.2.2.2 2
          · have hNf : isNorm x = false := Bool.eq_false_iff.mpr hN
            simp only [hNf, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
              Comp.emitN_val, Comp.emitN_cost]
            have hcr_x : cr x = x := hcr_f x hNf
            have hcm_le : cm x ≤ H.height x := by have h := hcm_le_h x hI; rw [hcr_x] at h; exact h
            have hbt := buildDoublingTable_spec (hcm_pos x hI) hcm_le
            set tbl := (buildDoublingTable (cm x) (H.height x)).val
            have hkmax_lt : tbl.length - 1 < tbl.length := by have := hbt.1; omega
            have hnu_eq : (if hk : tbl.length - 1 < tbl.length then tbl[tbl.length - 1]'hk else H.height x) =
                (2 : ℝ) ^ (tbl.length - 1) * cm x := by
              simp only [hkmax_lt, ↓reduceDIte]; exact hbt.2.1 (tbl.length - 1) hkmax_lt
            refine ⟨⟨?_, ?_, ?_⟩, fun r hr => Function.update_of_ne hr _ _,
              fun u hu => ⟨Function.update_of_ne hu _ _, Function.update_of_ne hu _ _⟩, ?_⟩
            · intro r hr hrI hrN
              by_cases hrx : r = x
              · subst hrx; simp only [Function.update_self]
                exact ⟨hbt.1, hbt.2.1, trivial⟩
              · have hr_old : r ∉ x :: rest := fun hm => by
                  rcases List.mem_cons.mp hm with rfl | hrr
                  · exact hrx rfl
                  · exact hr hrr
                simpa [Function.update_of_ne hrx] using hinv.1 r hr_old hrI hrN
            · intro u hu huI
              by_cases hux : u = x
              · subst hux; simp only [hcr_x, Function.update_self, hnu_eq]
                refine ⟨hkmax_lt, trivial, hbt.2.2.1, ?_⟩
                have hlen1 : tbl.length - 1 + 1 = tbl.length := by have := hbt.1; omega
                rw [hlen1]; exact hbt.2.2.2.1
              · have hu_old : u ∉ x :: rest := fun hm => by
                  rcases List.mem_cons.mp hm with rfl | hur
                  · exact hux rfl
                  · exact hu hur
                have hcru_ne : cr u ≠ x := fun heq => by
                  have hanc := hcr_anc u; rw [heq] at hanc
                  have hle := hdep_x x (List.mem_cons_self ..) u hu_old
                  have hdeq : H.depth x = H.depth u := le_antisymm hanc.1 hle
                  have hxu : x = u := by
                    have := hanc.2; change H.toForest.ancestorAt u (H.depth x) = x at this
                    rw [hdeq, H.toForest_ancestorAt_depth] at this; exact this.symm
                  exact hux hxu.symm
                simpa [Function.update_of_ne hux, Function.update_of_ne hcru_ne] using hinv.2.1 u hu_old huI
            · intro u q hu huN hq
              have hux : u ≠ x := fun h => by subst h; rw [hNf] at huN; exact Bool.noConfusion huN
              have hu_old : u ∉ x :: rest := fun hm => by
                rcases List.mem_cons.mp hm with rfl | hur
                · exact hux rfl
                · exact hu hur
              have hqx : q ≠ x := fun heq => by
                subst heq
                have hdu := H.depth_child u q hq
                have hle := hdep_x q (List.mem_cons_self ..) u hu_old; omega
              simpa [Function.update_of_ne hux, Function.update_of_ne hqx] using hinv.2.2 u q hu_old huN hq
            · simp only [Function.update_self]
              have h1 := hbt.1; have hc := hbt.2.2.2.2
              have hlen1 : tbl.length - 1 + 1 = tbl.length := by omega
              rw [hlen1]; omega
        · have hIf : H.isInternal x = false := Bool.eq_false_iff.mpr hI
          simp only [hIf, Bool.false_eq_true, ↓reduceIte, Comp.emit_val, Comp.emit_cost]
          refine ⟨⟨?_, ?_, ?_⟩, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩, le_refl 1⟩
          · intro r hr hrI hrN
            have hrx : r ≠ x := fun h => by subst h; rw [hIf] at hrI; exact Bool.noConfusion hrI
            exact hinv.1 r (fun hm => by
              rcases List.mem_cons.mp hm with rfl | hrr
              · exact hrx rfl
              · exact hr hrr) hrI hrN
          · intro u hu huI
            have hux : u ≠ x := fun h => by subst h; rw [hIf] at huI; exact Bool.noConfusion huI
            exact hinv.2.1 u (fun hm => by
              rcases List.mem_cons.mp hm with rfl | hur
              · exact hux rfl
              · exact hu hur) huI
          · intro u q hu huN hq
            have hux : u ≠ x := fun h => by subst h; have := (hisNorm_int u huN).1; rw [hIf] at this; exact Bool.noConfusion this
            exact hinv.2.2 u q (fun hm => by
              rcases List.mem_cons.mp hm with rfl | hur
              · exact hux rfl
              · exact hu hur) huN hq
      have hrec := ih (step st x).val hrest_nd hrest_sort hdep_rest hst'.1
      refine ⟨hrec.1, fun r hr => ?_, fun u hu => ?_, ?_⟩
      · have hrx : r ≠ x := fun h => hr (h ▸ List.mem_cons_self ..)
        have hrr : r ∉ rest := fun h => hr (List.mem_cons_of_mem _ h)
        rw [hrec.2.1 r hrr, hst'.2.1 r hrx]
      · have hux : u ≠ x := fun h => hu (h ▸ List.mem_cons_self ..)
        have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem _ h)
        rw [(hrec.2.2.1 u hur).1, (hrec.2.2.1 u hur).2, (hst'.2.2.1 u hux).1, (hst'.2.2.1 u hux).2]
        exact ⟨rfl, rfl⟩
      · have hx_out := (hrec.2.2.1 x hx_not).1
        have hhead : (step st x).cost ≤
            if H.isInternal x = true then
              if isNorm x = true then
                match H.parent x with
                | none => 1
                | some p => 2 * ((Comp.foldlM step (step st x).val rest).val.2.1 p -
                    (Comp.foldlM step (step st x).val rest).val.2.1 x) + 3
              else 3 * ((Comp.foldlM step (step st x).val rest).val.2.1 x + 1) + 4
            else 1 := by
          refine hst'.2.2.2.trans (le_of_eq ?_)
          split_ifs with hI hN
          · cases hp : H.parent x with
            | none => rfl
            | some p =>
              have hp_not : p ∉ rest := by
                intro hm; have := hx_le p hm; have := H.depth_child x p hp; omega
              dsimp only; rw [hx_out, (hrec.2.2.1 p hp_not).1]
          · rw [hx_out]
          · rfl
        have := hrec.2.2.2; omega
  -- Finish using `hgen`!
  have h := hgen sf.depthOrd (fun _ => [], fun _ => 0, fun _ => 0) hnd sf.depthOrd_sorted
    (fun _ _ w hw => absurd (sf.depthOrd_perm.mem_iff.mpr (List.mem_finRange w)) hw)
    ⟨fun r hr => absurd (sf.depthOrd_perm.mem_iff.mpr (List.mem_finRange r)) hr,
     fun u hu => absurd (sf.depthOrd_perm.mem_iff.mpr (List.mem_finRange u)) hu,
     fun u _ hu => absurd (sf.depthOrd_perm.mem_iff.mpr (List.mem_finRange u)) hu⟩
  set out := (assignUnits H isNorm cr cm sf.depthOrd).val
  have hout_eq : out = (Comp.foldlM step (fun _ => [], fun _ => 0, fun _ => 0) sf.depthOrd).val := rfl
  have h1 : ∀ u, H.isInternal u = true →
      out.2.2 u = (2 : ℝ) ^ (out.2.1 u) * cm (cr u) ∧
      (2 : ℝ) ^ (out.2.1 u) * cm (cr u) ≤ H.height u ∧
      H.height u < (2 : ℝ) ^ (out.2.1 u + 1) * cm (cr u) ∧
      H.height u / 2 < out.2.2 u ∧ out.2.2 u ≤ H.height u := by
    intro u huI
    have hi := h.1.2.1 u (by simp) huI
    rw [← hout_eq] at hi
    refine ⟨hi.2.1, hi.2.2.1, hi.2.2.2, ?_, ?_⟩
    · have h2eq : (2 : ℝ) ^ (out.2.1 u + 1) * cm (cr u) = 2 * out.2.2 u := by
        rw [hi.2.1, pow_succ]; ring
      linarith [hi.2.2.2]
    · rw [hi.2.1]; exact hi.2.2.1
  have h2 : ∀ u p, isNorm u = true → H.parent u = some p → out.2.1 u ≤ out.2.1 p :=
    fun u p huN hp => h.1.2.2 u p (by simp) huN hp
  -- Telescoping bound: for each component root `r`, `out.2.1 r ≤ ∑_{u in r's comp, isNorm u} (tblIdx p - tblIdx u)`
  have h3 : ∀ r, H.isInternal r = true → isNorm r = false →
      out.2.1 r ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => isNorm u = true ∧ cr u = r),
        match H.parent u with | none => 0 | some p => out.2.1 p - out.2.1 u := by
    intro r hrI hrN
    obtain ⟨m, hmI, hrm, hcrm, hhm⟩ := hcm_ex r hrI
    rw [hcr_f r hrN] at hcrm
    have hm_idx0 : out.2.1 m = 0 := by
      have hmb := (h1 m hmI).2.1
      rw [hcrm, hhm] at hmb
      have hpos := hcm_pos r hrI
      by_contra hne
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (out.2.1 m) := by
        have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (out.2.1 m) := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      nlinarith
    -- Walk up from m to r!
    have htele : ∀ (t : ℕ) (w : Fin H.K), H.toForest.IsAncestor r w → cr w = r →
        H.depth w - H.depth r = t →
        out.2.1 r - out.2.1 w ≤
          ∑ u ∈ Finset.univ.filter (fun u : Fin H.K =>
            isNorm u = true ∧ cr u = r ∧ H.toForest.IsAncestor u w),
            match H.parent u with | none => 0 | some p => out.2.1 p - out.2.1 u := by
      intro t
      induction t with
      | zero =>
        intro w hrw _ hdt
        have hdeq : H.depth r = H.depth w := by
          have h1 := hrw.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
        have heq : r = w := by
          have := hrw.2; change H.toForest.ancestorAt w (H.depth r) = r at this
          rw [hdeq, H.toForest_ancestorAt_depth] at this; exact this.symm
        subst heq; simp
      | succ t iht =>
        intro w hrw hcrw hdt
        have hwr : w ≠ r := fun heq => by subst heq; omega
        have hwn : isNorm w = true := by
          cases hn : isNorm w with
          | true => rfl
          | false => exfalso; exact hwr ((hcr_f w hn).symm.trans hcrw)
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hisNorm_int w hwn).2
        have hrp : H.toForest.IsAncestor r p := H.toForest.isAncestor_of_parent_ne hp hrw hwr.symm
        have hcrp : cr p = r := (hcr_t w p hwn hp).symm.trans hcrw
        have hdp : H.depth w = H.depth p + 1 := H.depth_child w p hp
        have hrec := iht p hrp hcrp (by omega)
        have hle_wp : out.2.1 w ≤ out.2.1 p := h2 w p hwn hp
        set Sw := Finset.univ.filter (fun u : Fin H.K => isNorm u = true ∧ cr u = r ∧ H.toForest.IsAncestor u w)
        set Sp := Finset.univ.filter (fun u : Fin H.K => isNorm u = true ∧ cr u = r ∧ H.toForest.IsAncestor u p)
        have hw_in : w ∈ Sw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwn, hcrw, H.toForest.isAncestor_refl w⟩
        have hw_not : w ∉ Sp := by
          simp only [Sp, Finset.mem_filter, not_and]; intro _ _ _ hwp
          have h1 := hwp.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
        have hsub : insert w Sp ⊆ Sw := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huSp
          · exact hw_in
          · obtain ⟨h1', h2', h3'⟩ := (Finset.mem_filter.mp huSp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2',
              H.toForest.isAncestor_trans h3' (H.toForest.isAncestor_parent hp)⟩
        have hsum_le : (out.2.1 p - out.2.1 w) + ∑ u ∈ Sp, (match H.parent u with | none => 0 | some q => out.2.1 q - out.2.1 u) ≤
            ∑ u ∈ Sw, (match H.parent u with | none => 0 | some q => out.2.1 q - out.2.1 u) := by
          have hins : (match H.parent w with | none => 0 | some q => out.2.1 q - out.2.1 w) +
              ∑ u ∈ Sp, (match H.parent u with | none => 0 | some q => out.2.1 q - out.2.1 u) =
              ∑ u ∈ insert w Sp, (match H.parent u with | none => 0 | some q => out.2.1 q - out.2.1 u) :=
            (Finset.sum_insert (f := fun u : Fin H.K =>
              match H.parent u with | none => 0 | some q => out.2.1 q - out.2.1 u) hw_not).symm
          rw [hp] at hins
          exact hins ▸ Finset.sum_le_sum_of_subset hsub
        omega
    have ht := htele (H.depth m - H.depth r) m hrm hcrm rfl
    rw [hm_idx0, Nat.sub_zero] at ht
    refine ht.trans (Finset.sum_le_sum_of_subset ?_)
    intro u hu; obtain ⟨h1', h2', _⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩
  -- Finally bound total cost using h.2.2.2 and h3!
  refine ⟨h1, h2, h3, ?_⟩
  have hcost := h.2.2.2
  rw [← hout_eq] at hcost
  have hsum_eq : (sf.depthOrd.map fun u =>
      if H.isInternal u = true then
        if isNorm u = true then match H.parent u with | none => 1 | some p => 2 * (out.2.1 p - out.2.1 u) + 3
        else 3 * (out.2.1 u + 1) + 4
      else 1).sum =
      ∑ u : Fin H.K,
        if H.isInternal u = true then
          if isNorm u = true then match H.parent u with | none => 1 | some p => 2 * (out.2.1 p - out.2.1 u) + 3
          else 3 * (out.2.1 u + 1) + 4
        else 1 := by
    rw [(sf.depthOrd_perm.map _).sum_eq, ← Fin.sum_univ_def]
  rw [hsum_eq] at hcost
  -- Split into ≤ 6*H.K + 2 * ∑_{norm} cross + 3 * ∑_{compRoot} tblIdx r ≤ 6*H.K + 5 * ∑_{norm} cross!
  have hterm_le : ∀ u : Fin H.K,
      (if H.isInternal u = true then
        if isNorm u = true then match H.parent u with | none => 1 | some p => 2 * (out.2.1 p - out.2.1 u) + 3
        else 3 * (out.2.1 u + 1) + 4
      else 1) ≤
      7 + (if isNorm u = true then 2 * (match H.parent u with | none => 0 | some p => out.2.1 p - out.2.1 u) else 0) +
          (if H.isInternal u = true ∧ isNorm u = false then 3 * out.2.1 u else 0) := by
    intro u
    by_cases hI : H.isInternal u = true
    · by_cases hN : isNorm u = true
      · simp only [hI, hN, ↓reduceIte, Bool.true_eq_false, and_false]
        cases H.parent u with
        | none => simp
        | some p => simp; omega
      · have hNf : isNorm u = false := Bool.eq_false_iff.mpr hN
        simp only [hI, hNf, Bool.false_eq_true, ↓reduceIte, and_self]; omega
    · have hIf : H.isInternal u = false := Bool.eq_false_iff.mpr hI
      simp only [hIf, Bool.false_eq_true, ↓reduceIte, false_and]; omega
  have hsum_cr : (∑ r ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true ∧ isNorm u = false), out.2.1 r) ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => isNorm u = true),
        match H.parent u with | none => 0 | some p => out.2.1 p - out.2.1 u := by
    set compRoots := Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true ∧ isNorm u = false)
    have hle1 : ∑ r ∈ compRoots, out.2.1 r ≤
        ∑ r ∈ compRoots, ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => isNorm u = true ∧ cr u = r),
          match H.parent u with | none => 0 | some p => out.2.1 p - out.2.1 u :=
      Finset.sum_le_sum fun r hr => h3 r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
    have hpair : Set.PairwiseDisjoint (compRoots : Set (Fin H.K))
        (fun r => Finset.univ.filter fun u : Fin H.K => isNorm u = true ∧ cr u = r) := by
      intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u h1' h2'
      exact hne ((Finset.mem_filter.mp h1').2.2.symm.trans (Finset.mem_filter.mp h2').2.2)
    have hbi_sub : compRoots.biUnion (fun r => Finset.univ.filter fun u : Fin H.K => isNorm u = true ∧ cr u = r) ⊆
        Finset.univ.filter (fun u : Fin H.K => isNorm u = true) := by
      intro u hu; obtain ⟨r, _, hur⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hur).2.1⟩
    rw [← Finset.sum_biUnion hpair] at hle1
    exact hle1.trans (Finset.sum_le_sum_of_subset hbi_sub)
  have htot := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hterm_le u
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.sum_filter, ← Finset.mul_sum] at htot
  have : (assignUnits H isNorm cr cm sf.depthOrd).cost =
      (Comp.foldlM step (fun _ => [], fun _ => 0, fun _ => 0) sf.depthOrd).cost := rfl
  have lengthEq : sf.depthOrd.length=H.K := by
    rw [sf.depthOrd_perm.length_eq,List.length_finRange]
  omega

/-! ## Section 4: Equal-Unit Contraction and `NormalizedHierarchy` (Lemma 4.3) -/

/-- Predecessor-count topological ranking for any finite acyclic relation `Rel`. -/
private noncomputable def evalDagRank {α : Type*} [Fintype α] (Rel : α → α → Prop) (v : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : α => Relation.TransGen Rel u v).card

private theorem evalDagRank_lt_of_rel {α : Type*} [Fintype α] {Rel : α → α → Prop}
    (hacyc : ∀ x : α, ¬ Relation.TransGen Rel x x) {u v : α} (h : Rel u v) :
    evalDagRank Rel u < evalDagRank Rel v := by
  classical
  unfold evalDagRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun w hw => ?_, fun heq => ?_⟩
  · have hwu := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.tail hwu h⟩
  · have hu_in : u ∈ Finset.univ.filter (fun w : α => Relation.TransGen Rel w v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single h⟩
    rw [← heq] at hu_in
    exact hacyc u (Finset.mem_filter.mp hu_in).2

/-- Lemma 4.3 (`lem:mass`) output: a normalized ordered hierarchy on state graph `D`. -/
structure NormalizedHierarchy {phys : Multigraph} (D : StateGraph phys) where
  K : ℕ
  K_le : K ≤ 2 * D.N
  forest : RootedForest K
  leaf : Fin D.N → Fin K
  leaf_inj : Function.Injective leaf
  leaf_is_leaf : ∀ x u, forest.parent u ≠ some (leaf x)
  isInternal : Fin K → Bool
  isInternal_iff : ∀ u, isInternal u = true ↔ u ∉ Set.range leaf
  internal_deg_ge_two : ∀ u, isInternal u = true →
    2 ≤ (Finset.univ.filter fun c : Fin K => forest.parent c = some u).card
  /-- Positive unit `nu(C)` on internal nodes (`0` on leaves). -/
  nu : Fin K → ℝ
  nu_pos : ∀ u, isInternal u = true → 0 < nu u
  /-- Physical diameter / certified mass bound `S(C)` (`0` on leaves). -/
  S : Fin K → ℝ
  S_nonneg : ∀ u, 0 ≤ S u
  S_leaf : ∀ x, S (leaf x) = 0
  S_ge_nu : ∀ u, isInternal u = true → nu u ≤ S u
  /-- Strict doubling of units from internal child to parent (`nu P ≥ 2 * nu C`). -/
  parent_nu_ge_two_mul : ∀ u p, isInternal u = true → forest.parent u = some p → 2 * nu u ≤ nu p
  /-- Dyadic alignment or small child mass (`(∃ j, nu P = 2^j * nu C) ∨ 2 * S C < nu P`). -/
  dyadic_or_small_mass : ∀ u p, isInternal u = true → forest.parent u = some p →
    (∃ j : ℕ, nu p = (2 : ℝ) ^ j * nu u) ∨ 2 * S u < nu p
  /-- Connection constant `c0 ≥ 1` inherited from the input hierarchy. -/
  c0 : ℝ
  c0_ge_one : 1 ≤ c0
  /-- Lemma 4.3 mass-to-unit sum bound: `∑_{C internal} S(C) / nu(C) ≤ 8 * c0 * N`. -/
  sum_S_div_nu_le :
    (∑ u ∈ Finset.univ.filter (fun u : Fin K => isInternal u = true), S u / nu u) ≤
      8 * c0 * (D.N : ℝ)
  /-- Certified physical spanning forest `F` on states `Fin D.N`. -/
  F : RootedForest D.N
  fWeight : Fin D.N → ℝ
  fWeight_nonneg : ∀ x, 0 ≤ fWeight x
  fWeight_root : ∀ x, F.parent x = none → fWeight x = 0
  fWeight_certified : ∀ x p, F.parent x = some p →
    phys.dist (D.proj x) (D.proj p) ≤ (fWeight x : WithTop ℝ)
  /-- Every surviving node `C` induces a connected subtree of `F` with root `r` and total edge weight `≤ S(C)`. -/
  fSubtree_spec : ∀ u : Fin K, ∃ r : Fin D.N,
    forest.IsAncestor u (leaf r) ∧
    (∀ x : Fin D.N, forest.IsAncestor u (leaf x) → F.IsAncestor r x) ∧
    (∀ x p : Fin D.N, forest.IsAncestor u (leaf x) → x ≠ r → F.parent x = some p →
      forest.IsAncestor u (leaf p)) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin D.N => forest.IsAncestor u (leaf x) ∧ x ≠ r),
      fWeight x) ≤ S u
  /-- Physical diameter bound (`∀ x y below C, phys.dist (D.proj x) (D.proj y) ≤ S C`). -/
  phys_diam_le : ∀ (u : Fin K) (x y : Fin D.N),
    forest.IsAncestor u (leaf x) → forest.IsAncestor u (leaf y) →
    phys.dist (D.proj x) (D.proj y) ≤ (S u : WithTop ℝ)
  /-- Topological order of surviving roots for all interroot arcs. -/
  rootOrder : List (Fin K)
  rootOrder_nodup : rootOrder.Nodup
  rootOrder_mem : ∀ u, u ∈ rootOrder ↔ forest.parent u = none
  rootOrder_topo : ∀ e : Fin D.M,
    let r1 := forest.rootOf (leaf (D.src e))
    let r2 := forest.rootOf (leaf (D.dst e))
    r1 ≠ r2 → rootOrder.idxOf r1 < rootOrder.idxOf r2
  /-- Light interchild acyclicity (`< nu C`). -/
  childRank : Fin K → Fin K → ℕ
  light_acyclic : ∀ (C c1 c2 : Fin K) (e : Fin D.M),
    isInternal C = true →
    forest.parent c1 = some C → forest.parent c2 = some C → c1 ≠ c2 →
    forest.IsAncestor c1 (leaf (D.src e)) →
    forest.IsAncestor c2 (leaf (D.dst e)) →
    D.len e < nu C →
    childRank C c1 < childRank C c2

namespace NormalizedHierarchy

abbrev parent {phys : Multigraph} {D : StateGraph phys} (NH : NormalizedHierarchy D) :
    Fin NH.K → Option (Fin NH.K) := NH.forest.parent

abbrev depth {phys : Multigraph} {D : StateGraph phys} (NH : NormalizedHierarchy D) :
    Fin NH.K → ℕ := NH.forest.depth

abbrev isAnc {phys : Multigraph} {D : StateGraph phys} (NH : NormalizedHierarchy D) :
    Fin NH.K → Fin NH.K → Prop := NH.forest.IsAncestor

theorem isInternal_of_parent {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) {c p : Fin NH.K} (hp : NH.forest.parent c = some p) :
    NH.isInternal p = true := by
  rw [NH.isInternal_iff]; rintro ⟨x, rfl⟩; exact NH.leaf_is_leaf x c hp

theorem leaf_not_internal {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (x : Fin D.N) :
    NH.isInternal (NH.leaf x) = false := by
  cases h : NH.isInternal (NH.leaf x) with
  | false => rfl
  | true => exfalso; exact (NH.isInternal_iff _).mp h ⟨x, rfl⟩

end NormalizedHierarchy

/-- Build directed root quotient graph from all interroot arcs of `D` in `O(M + K)` ops. -/
private def buildRootQuotDigraph {phys : Multigraph} (D : StateGraph phys)
    (numRoots : ℕ) (rootIdx : Fin D.N → ℕ) :
    Comp (Fin numRoots → List (Fin numRoots)) :=
  Comp.bind (Comp.emitN .arrayWrite numRoots (fun _ : Fin numRoots => ([] : List (Fin numRoots)))) fun adj0 =>
    Comp.foldlM (fun adj (e : Fin D.M) =>
      let i1 := rootIdx (D.src e)
      let i2 := rootIdx (D.dst e)
      if h1 : i1 < numRoots then
        if h2 : i2 < numRoots then
          if i1 ≠ i2 then
            Comp.emitN .arrayWrite 2 (Function.update adj ⟨i1, h1⟩ (⟨i2, h2⟩ :: adj ⟨i1, h1⟩))
          else Comp.emit .wordCmp adj
        else Comp.emit .branch adj
      else Comp.emit .branch adj) adj0 (List.finRange D.M)

private theorem buildRootQuotDigraph_spec {phys : Multigraph} (D : StateGraph phys)
    (numRoots : ℕ) (rootIdx : Fin D.N → ℕ) :
    let adj := (buildRootQuotDigraph D numRoots rootIdx).val
    (∑ u : Fin numRoots, (adj u).length) ≤ D.M ∧
    (∀ u v : Fin numRoots, v ∈ adj u ↔
      ∃ e : Fin D.M, rootIdx (D.src e) = u.val ∧ rootIdx (D.dst e) = v.val ∧ u ≠ v) ∧
    (buildRootQuotDigraph D numRoots rootIdx).cost ≤ numRoots + 7 * D.M + 1 := by
  let step : (Fin numRoots → List (Fin numRoots)) → Fin D.M →
      Comp (Fin numRoots → List (Fin numRoots)) := fun adj e =>
    let i1 := rootIdx (D.src e); let i2 := rootIdx (D.dst e)
    if h1 : i1 < numRoots then
      if h2 : i2 < numRoots then
        if i1 ≠ i2 then
          Comp.emitN .arrayWrite 2 (Function.update adj ⟨i1, h1⟩ (⟨i2, h2⟩ :: adj ⟨i1, h1⟩))
        else Comp.emit .wordCmp adj
      else Comp.emit .branch adj
    else Comp.emit .branch adj
  have hcost : (buildRootQuotDigraph D numRoots rootIdx).cost ≤ numRoots + 7 * D.M + 1 := by
    unfold buildRootQuotDigraph; simp only [Comp.bind_cost', Comp.emitN_cost, Comp.emitN_val]
    have h := Comp.foldlM_cost_le step 2 (fun adj e => by dsimp only [step]; split_ifs <;> simp)
      (fun _ => []) (List.finRange D.M)
    rw [List.length_finRange] at h
    change numRoots + (Comp.foldlM step (fun _ => []) (List.finRange D.M)).cost ≤ _; omega
  have hgen : ∀ (adj : Fin numRoots → List (Fin numRoots)) (es : List (Fin D.M)),
      let out := (Comp.foldlM step adj es).val
      (∑ u : Fin numRoots, (out u).length) ≤ (∑ u : Fin numRoots, (adj u).length) + es.length ∧
      (∀ u v : Fin numRoots, v ∈ out u ↔
        v ∈ adj u ∨ ∃ e ∈ es, rootIdx (D.src e) = u.val ∧ rootIdx (D.dst e) = v.val ∧ u ≠ v) := by
    intro adj es
    induction es generalizing adj with
    | nil => simp [Comp.foldlM]
    | cons e rest ih =>
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', List.length_cons]
      have hrec := ih (step adj e).val
      have hst : (∑ u : Fin numRoots, ((step adj e).val u).length) ≤
          (∑ u : Fin numRoots, (adj u).length) + 1 ∧
          (∀ u v : Fin numRoots, v ∈ (step adj e).val u ↔
            v ∈ adj u ∨ (rootIdx (D.src e) = u.val ∧ rootIdx (D.dst e) = v.val ∧ u ≠ v)) := by
        dsimp only [step]
        by_cases h1 : rootIdx (D.src e) < numRoots
        · by_cases h2 : rootIdx (D.dst e) < numRoots
          · by_cases hne : rootIdx (D.src e) ≠ rootIdx (D.dst e)
            · simp only [h1, h2, ↓reduceDIte]
              rw [if_pos hne]
              simp only [Comp.emitN_val]
              constructor
              · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨rootIdx (D.src e), h1⟩ : Fin numRoots)),
                    ← Finset.add_sum_erase _ (fun u => (adj u).length)
                      (Finset.mem_univ (⟨rootIdx (D.src e), h1⟩ : Fin numRoots))]
                simp only [Function.update_self, List.length_cons]
                have hc : ∑ u ∈ Finset.univ.erase ⟨rootIdx (D.src e), h1⟩,
                    (Function.update adj ⟨rootIdx (D.src e), h1⟩ (⟨rootIdx (D.dst e), h2⟩ :: adj ⟨rootIdx (D.src e), h1⟩) u).length =
                    ∑ u ∈ Finset.univ.erase ⟨rootIdx (D.src e), h1⟩, (adj u).length :=
                  Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
                rw [hc]; omega
              · intro u v
                by_cases hu : u = ⟨rootIdx (D.src e), h1⟩
                · subst hu; simp only [Function.update_self, List.mem_cons]
                  constructor
                  · rintro (rfl | hm)
                    · exact Or.inr ⟨trivial, rfl, fun heq => hne (congrArg Fin.val heq)⟩
                    · exact Or.inl hm
                  · rintro (hm | ⟨_, hv, _⟩)
                    · exact Or.inr hm
                    · left; ext; exact hv.symm
                · rw [Function.update_of_ne hu]
                  constructor
                  · exact Or.inl
                  · rintro (hm | ⟨hsrc, _, _⟩)
                    · exact hm
                    · exfalso; apply hu; ext; exact hsrc.symm
            · simp only [h1, h2, hne, ↓reduceDIte, ↓reduceIte, Comp.emit_val]
              refine ⟨by omega, fun u v => ?_⟩
              constructor
              · exact Or.inl
              · rintro (hm | ⟨h1', h2', huv⟩)
                · exact hm
                · exfalso; apply huv; ext; omega
          · simp only [h1, h2, ↓reduceDIte, Comp.emit_val]
            refine ⟨by omega, fun u v => ?_⟩
            constructor
            · exact Or.inl
            · rintro (hm | ⟨_, h2', _⟩)
              · exact hm
              · exfalso; exact h2 (h2' ▸ v.isLt)
        · simp only [h1, ↓reduceDIte, Comp.emit_val]
          refine ⟨by omega, fun u v => ?_⟩
          constructor
          · exact Or.inl
          · rintro (hm | ⟨h1', _, _⟩)
            · exact hm
            · exfalso; exact h1 (h1' ▸ u.isLt)
      refine ⟨by omega, fun u v => ?_⟩
      rw [hrec.2, hst.2]
      constructor
      · rintro ((hm | h1) | ⟨e', he', h2⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨e, List.mem_cons_self .., h1⟩
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h2⟩
      · rintro (hm | ⟨e', he', h2⟩)
        · exact Or.inl (Or.inl hm)
        · rcases List.mem_cons.mp he' with rfl | her
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨e', her, h2⟩
  have h := hgen (fun _ => []) (List.finRange D.M)
  have h0 : (∑ _u : Fin numRoots, ([] : List (Fin numRoots)).length) = 0 := by simp
  have hlen : (List.finRange D.M).length = D.M := List.length_finRange
  refine ⟨?_, ?_, hcost⟩
  · unfold buildRootQuotDigraph; simp only [Comp.bind_val', Comp.emitN_val]
    change (∑ u : Fin numRoots, ((Comp.foldlM step (fun _ => []) (List.finRange D.M)).val u).length) ≤ D.M
    have := h.1; omega
  · intro u v
    unfold buildRootQuotDigraph; simp only [Comp.bind_val', Comp.emitN_val]
    change v ∈ (Comp.foldlM step (fun _ => []) (List.finRange D.M)).val u ↔ _
    rw [h.2]; simp [List.mem_finRange]

/-- Compute surviving indicator and equal-unit topmost representative `eqTop` top-down along `depthOrd`
in `O(K)` ops. -/
private def computeEqTop {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (isNorm : Fin H.K → Bool) (tblIdx : Fin H.K → ℕ)
    (depthOrd : List (Fin H.K)) : Comp ((Fin H.K → Bool) × (Fin H.K → Fin H.K)) :=
  Comp.foldlM (fun st u =>
    if H.isInternal u then
      match H.parent u with
      | none => Comp.emitN .arrayWrite 2 (Function.update st.1 u true, Function.update st.2 u u)
      | some p =>
        if isNorm u && decide (tblIdx u = tblIdx p) then
          Comp.emitN .arrayWrite 2 (Function.update st.1 u false, Function.update st.2 u (st.2 p))
        else
          Comp.emitN .arrayWrite 2 (Function.update st.1 u true, Function.update st.2 u u)
    else
      Comp.emitN .arrayWrite 2 (Function.update st.1 u true, Function.update st.2 u u))
    (fun _ => true, fun u => u) depthOrd

private theorem dag_of_rank_lt (G : Digraph) (rank : Fin G.k → ℕ)
    (hstep : ∀ u v, v ∈ G.adj u → rank u < rank v) : G.IsDAG := by
  have hwalk : ∀ {a b : Fin G.k} (q : G.Walk a b), q.edges = 0 ∨ rank a < rank b := by
    intro a b q
    induction q with
    | nil _ => exact Or.inl rfl
    | @cons u v w he rest ih =>
      right
      have h1 := hstep u v he
      rcases ih with h0 | hlt
      · cases rest with
        | nil _ => exact h1
        | cons _ _ => simp [Digraph.Walk.edges] at h0
      · exact lt_trans h1 hlt
  intro v p
  rcases hwalk p with h0 | hlt
  · exact h0
  · exact absurd hlt (lt_irrefl _)

private theorem computeEqTop_spec {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (isNorm : Fin H.K → Bool) (cr : Fin H.K → Fin H.K)
    (hcr_t : ∀ u p, isNorm u = true → H.parent u = some p → cr u = cr p)
    (cm : Fin H.K → ℝ) (tblIdx : Fin H.K → ℕ) (nuOrig : Fin H.K → ℝ)
    (hnu_eq : ∀ u, H.isInternal u = true → nuOrig u = (2 : ℝ) ^ (tblIdx u) * cm (cr u))
    (depthOrd : List (Fin H.K))
    (hperm : depthOrd.Perm (List.finRange H.K))
    (hsort : depthOrd.Pairwise (fun a b => H.depth a ≤ H.depth b)) :
    let res := (computeEqTop H isNorm tblIdx depthOrd).val
    let isSurv := res.1
    let eqTop := res.2
    (∀ u : Fin H.K, isSurv u = true ↔
      H.isInternal u = false ∨ H.parent u = none ∨
      ∃ p, H.parent u = some p ∧ ¬ (isNorm u = true ∧ tblIdx u = tblIdx p)) ∧
    (∀ u, isSurv u = true → eqTop u = u) ∧
    (∀ u p, isSurv u = false → H.parent u = some p → eqTop u = eqTop p) ∧
    (∀ u, isSurv (eqTop u) = true) ∧
    (∀ u, H.toForest.IsAncestor (eqTop u) u) ∧
    (∀ u, H.isInternal u = true → H.isInternal (eqTop u) = true ∧ nuOrig (eqTop u) = nuOrig u) ∧
    (∀ u, H.isInternal u = false → eqTop u = u) ∧
    (∀ u p, isSurv u = false → H.parent u = some p →
      H.isInternal u = true ∧ isNorm u = true ∧ tblIdx u = tblIdx p ∧ nuOrig u = nuOrig p) := by
  let stepEq : ((Fin H.K → Bool) × (Fin H.K → Fin H.K)) → Fin H.K →
      Comp ((Fin H.K → Bool) × (Fin H.K → Fin H.K)) := fun st u =>
    if H.isInternal u then
      match H.parent u with
      | none => Comp.emitN .arrayWrite 2 (Function.update st.1 u true, Function.update st.2 u u)
      | some p =>
        if isNorm u && decide (tblIdx u = tblIdx p) then
          Comp.emitN .arrayWrite 2 (Function.update st.1 u false, Function.update st.2 u (st.2 p))
        else
          Comp.emitN .arrayWrite 2 (Function.update st.1 u true, Function.update st.2 u u)
    else Comp.emitN .arrayWrite 2 (Function.update st.1 u true, Function.update st.2 u u)
  have hnd_ord : depthOrd.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange H.K)
  have hgen1 : ∀ (ls : List (Fin H.K)) (st : (Fin H.K → Bool) × (Fin H.K → Fin H.K)),
      ls.Nodup →
      (∀ u ∈ ls, (Comp.foldlM stepEq st ls).val.1 u = true ↔
        H.isInternal u = false ∨ H.parent u = none ∨
        ∃ p, H.parent u = some p ∧ ¬ (isNorm u = true ∧ tblIdx u = tblIdx p)) ∧
      (∀ u, u ∉ ls → (Comp.foldlM stepEq st ls).val.1 u = st.1 u) := by
    intro ls
    induction ls with
    | nil => intro st _; simp [Comp.foldlM]
    | cons x rest ih =>
      intro st hnd
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      have hrec := ih (stepEq st x).val hrest_nd
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hur
        · rw [hrec.2 u hx_not]
          dsimp only [stepEq]
          by_cases hI : H.isInternal u = true
          · simp only [hI, ↓reduceIte]
            cases hp : H.parent u with
            | none => simp
            | some p =>
              by_cases hcond : isNorm u = true ∧ tblIdx u = tblIdx p
              · simp [hcond.1, hcond.2, hI]
              · have hb : (isNorm u && decide (tblIdx u = tblIdx p)) = false := by
                  cases hn : isNorm u <;> simp_all
                simp [hb, hI]
                intro h1 h2; exact hcond ⟨h1, h2⟩
          · have hF : H.isInternal u = false := Bool.eq_false_iff.mpr hI
            simp [hF]
        · exact hrec.1 u hur
      · have hux : u ≠ x := fun h => hu (h ▸ List.mem_cons_self ..)
        have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem _ h)
        rw [hrec.2 u hur]
        dsimp only [stepEq]
        by_cases hI : H.isInternal x = true
        · simp only [hI, ↓reduceIte]
          cases H.parent x with
          | none => simp [Function.update_of_ne hux]
          | some p =>
            by_cases hc : (isNorm x && decide (tblIdx x = tblIdx p)) = true <;>
              simp [hc, Function.update_of_ne hux]
        · have hF : H.isInternal x = false := Bool.eq_false_iff.mpr hI
          simp [hF, Function.update_of_ne hux]
  set isSurv := (computeEqTop H isNorm tblIdx depthOrd).val.1
  set eqTop := (computeEqTop H isNorm tblIdx depthOrd).val.2
  have hisSurv_spec : ∀ u : Fin H.K, isSurv u = true ↔
      H.isInternal u = false ∨ H.parent u = none ∨
      ∃ p, H.parent u = some p ∧ ¬ (isNorm u = true ∧ tblIdx u = tblIdx p) := by
    intro u
    exact (hgen1 depthOrd (fun _ => true, fun u => u) hnd_ord).1 u
      (hperm.mem_iff.mpr (List.mem_finRange u))
  have hns : ∀ u, isSurv u = false →
      H.isInternal u = true ∧ ∃ p, H.parent u = some p ∧ isNorm u = true ∧ tblIdx u = tblIdx p := by
    intro u hf
    have hnot : ¬ (isSurv u = true) := by simp [hf]
    rw [hisSurv_spec] at hnot; push Not at hnot
    obtain ⟨hI_ne, hp_ne, hp_all⟩ := hnot
    have hI : H.isInternal u = true := by cases h : H.isInternal u <;> simp_all
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp_ne
    have hcond : isNorm u = true ∧ tblIdx u = tblIdx p := hp_all p hp
    exact ⟨hI, p, hp, hcond.1, hcond.2⟩
  let etSpec : Fin H.K → Fin H.K := fun v =>
    WellFounded.fix (InvImage.wf H.depth wellFounded_lt)
      (fun u rec =>
        if isSurv u then u
        else match h : H.parent u with
          | none => u
          | some p => rec p (by change H.depth p < H.depth u; have := H.depth_child u p h; omega)) v
  have het_t : ∀ u, isSurv u = true → etSpec u = u := by
    intro u ht; dsimp only [etSpec]; rw [WellFounded.fix_eq]; simp [ht]
  have het_f : ∀ u p, isSurv u = false → H.parent u = some p → etSpec u = etSpec p := by
    intro u p hf hp; dsimp only [etSpec]; rw [WellFounded.fix_eq]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
    split <;> simp_all
    rename_i p' heq'; cases hp; rfl
  have hgen2 : ∀ (ls : List (Fin H.K)) (st : (Fin H.K → Bool) × (Fin H.K → Fin H.K)),
      ls.Nodup → ls.Pairwise (fun a b => H.depth a ≤ H.depth b) →
      (∀ u, u ∉ ls → st.2 u = etSpec u) →
      ∀ u, (Comp.foldlM stepEq st ls).val.2 u = etSpec u := by
    intro ls
    induction ls with
    | nil => intro st _ _ h u; simpa only [SSSP.Primitives.Fold.nil_val] using h u (by simp)
    | cons x rest ih =>
      intro st hnd hsort' hnot u
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hx_le, hrest_sort⟩ := List.pairwise_cons.mp hsort'
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      apply ih _ hrest_nd hrest_sort
      intro v hv
      by_cases hvx : v = x
      · subst hvx; dsimp only [stepEq]
        by_cases hI : H.isInternal v = true
        · simp only [hI, ↓reduceIte]
          cases hp : H.parent v with
          | none =>
            simp only [Comp.emitN_val, Function.update_self]
            exact (het_t v ((hisSurv_spec v).mpr (Or.inr (Or.inl hp)))).symm
          | some p =>
            by_cases hcond : isNorm v = true ∧ tblIdx v = tblIdx p
            · simp only [hcond.1, hcond.2, decide_true, Bool.and_self, ↓reduceIte,
                Comp.emitN_val, Function.update_self]
              have hp_not : p ∉ v :: rest := by
                intro hm; rcases List.mem_cons.mp hm with rfl | hpr
                · have := H.depth_child p p hp; omega
                · have := hx_le p hpr; have := H.depth_child v p hp; omega
              have hvf : isSurv v = false := by
                cases hs : isSurv v with
                | false => rfl
                | true =>
                  exfalso; rcases (hisSurv_spec v).mp hs with hF | hp0 | ⟨p', hp', hnc⟩
                  · rw [hI] at hF; exact Bool.noConfusion hF
                  · rw [hp] at hp0; cases hp0
                  · rw [hp] at hp'; cases Option.some.inj hp'; exact hnc hcond
              rw [hnot p hp_not, het_f v p hvf hp]
            · have hb : (isNorm v && decide (tblIdx v = tblIdx p)) = false := by
                cases hn : isNorm v <;> simp_all
              simp only [hb, Bool.false_eq_true, ↓reduceIte, Comp.emitN_val, Function.update_self]
              exact (het_t v ((hisSurv_spec v).mpr (Or.inr (Or.inr ⟨p, hp, hcond⟩)))).symm
        · have hF : H.isInternal v = false := Bool.eq_false_iff.mpr hI
          simp only [hF, Bool.false_eq_true, ↓reduceIte, Comp.emitN_val, Function.update_self]
          exact (het_t v ((hisSurv_spec v).mpr (Or.inl hF))).symm
      · have hvn : v ∉ x :: rest := fun hm => by
          rcases List.mem_cons.mp hm with rfl | hvr
          · exact hvx rfl
          · exact hv hvr
        dsimp only [stepEq]
        by_cases hI : H.isInternal x = true
        · simp only [hI, ↓reduceIte]
          cases H.parent x with
          | none => simp [Function.update_of_ne hvx, hnot v hvn]
          | some p =>
            by_cases hc : (isNorm x && decide (tblIdx x = tblIdx p)) = true <;>
              simp [hc, Function.update_of_ne hvx, hnot v hvn]
        · simp [hI, Function.update_of_ne hvx, hnot v hvn]
  have het_eq : eqTop = etSpec := funext (hgen2 depthOrd (fun _ => true, fun u => u)
    hnd_ord hsort (fun u hu => absurd (hperm.mem_iff.mpr (List.mem_finRange u)) hu))
  have hprops : ∀ (d : ℕ) (u : Fin H.K), H.depth u = d →
      isSurv (etSpec u) = true ∧ H.toForest.IsAncestor (etSpec u) u ∧
      (H.isInternal u = true → H.isInternal (etSpec u) = true ∧ nuOrig (etSpec u) = nuOrig u) := by
    intro d
    induction d with
    | zero =>
      intro u hd
      have hp : H.parent u = none := by
        cases h : H.parent u with
        | none => rfl
        | some p => have := H.depth_child u p h; omega
      have hs : isSurv u = true := (hisSurv_spec u).mpr (Or.inr (Or.inl hp))
      rw [het_t u hs]
      exact ⟨hs, H.toForest.isAncestor_refl u, fun hI => ⟨hI, rfl⟩⟩
    | succ d ih =>
      intro u hd
      by_cases hs : isSurv u = true
      · rw [het_t u hs]; exact ⟨hs, H.toForest.isAncestor_refl u, fun hI => ⟨hI, rfl⟩⟩
      · have hsf' : isSurv u = false := Bool.eq_false_iff.mpr hs
        obtain ⟨hI, p, hp, hN, hidx⟩ := hns u hsf'
        have hdp : H.depth p = d := by have := H.depth_child u p hp; omega
        rw [het_f u p hsf' hp]
        obtain ⟨h1, h2, h3⟩ := ih p hdp
        have hPI := H.isInternal_of_parent hp
        have hnu_up : nuOrig p = nuOrig u := by
          rw [hnu_eq p hPI, hnu_eq u hI, hidx, hcr_t u p hN hp]
        exact ⟨h1, H.toForest.isAncestor_trans h2 (H.toForest.isAncestor_parent hp),
          fun _ => ⟨(h3 hPI).1, (h3 hPI).2.trans hnu_up⟩⟩
  refine ⟨hisSurv_spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∀ u, isSurv u = true → eqTop u = u; rw [het_eq]; exact het_t
  · change ∀ u p, isSurv u = false → H.parent u = some p → eqTop u = eqTop p; rw [het_eq]; exact het_f
  · change ∀ u, isSurv (eqTop u) = true; intro u; rw [het_eq]; exact (hprops (H.depth u) u rfl).1
  · change ∀ u, H.toForest.IsAncestor (eqTop u) u; intro u; rw [het_eq]; exact (hprops (H.depth u) u rfl).2.1
  · change ∀ u, H.isInternal u = true → H.isInternal (eqTop u) = true ∧ nuOrig (eqTop u) = nuOrig u
    intro u; rw [het_eq]; exact (hprops (H.depth u) u rfl).2.2
  · change ∀ u, H.isInternal u = false → eqTop u = u
    intro u hF; rw [het_eq]; exact het_t u ((hisSurv_spec u).mpr (Or.inl hF))
  · intro u p hsf' hp
    obtain ⟨hI, p', hp', hN, hidx⟩ := hns u hsf'
    rw [hp] at hp'; cases Option.some.inj hp'
    have hPI := H.isInternal_of_parent hp
    exact ⟨hI, hN, hidx, by rw [hnu_eq u hI, hnu_eq p hPI, hidx, hcr_t u p hN hp]⟩

/-- The surviving nodes retain their original leaves, ancestry, roots, and
upper bounds on units. This certificate is erased from execution. -/
structure NormalizationEmbedding {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (NH : NormalizedHierarchy D) where
  oldNode : Fin NH.K → Fin H.K
  leaf_eq : ∀ x, oldNode (NH.leaf x) = H.leaf x
  ancestor_iff : ∀ a v, NH.forest.IsAncestor a v ↔
    H.toForest.IsAncestor (oldNode a) (oldNode v)
  internal_eq : ∀ v, NH.isInternal v = H.isInternal (oldNode v)
  nu_le_height : ∀ v, NH.isInternal v = true → NH.nu v ≤ H.height (oldNode v)
  root_survives : ∀ r, H.parent r = none →
    ∃ v, oldNode v = r ∧ NH.forest.parent v = none

set_option maxHeartbeats 800000 in
/-- Pure assembly of the normalized hierarchy from the traced sub-computations
(factored out of `normalizeHierarchy` so cost proofs unfold only the short `Comp` chain). -/
private structure NormalizationStages {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) where
  sf : SelectedForestData H
  hsf : sf=(selectSpanningForest H hex).val
  revDepthOrd : List (Fin H.K)
  hrev : revDepthOrd=(reverseComp sf.depthOrd).val
  wS : (Fin H.K→ℝ) × (Fin H.K→ℝ)
  hwS : wS=(computeMasses H sf.ch sf.treeLinks revDepthOrd).val
  isNorm : Fin H.K→Bool
  hisNorm : isNorm=(computeNormLinks H wS.2).val
  cr : Fin H.K→Fin H.K
  hcr : cr=(computeCompRoot H isNorm sf.depthOrd).val
  cm : Fin H.K→ℝ
  hcm : cm=(computeCompMinH H sf.ch isNorm revDepthOrd).val
  utn : (Fin H.K→List ℝ) × (Fin H.K→ℕ) × (Fin H.K→ℝ)
  hutn : utn=(assignUnits H isNorm cr cm sf.depthOrd).val
  eqData : (Fin H.K→Bool) × (Fin H.K→Fin H.K)
  heqData : eqData=(computeEqTop H isNorm utn.2.1 sf.depthOrd).val
  survList : List (Fin H.K)
  hsurvList : survList=(List.finRange H.K).filter (fun u=>eqData.1 u)
  survivingArray : Array (Fin H.K)
  hsurvivingArray : survivingArray=(copyWordListToArray survList #[]).val
  oldToNewNat : Fin H.K→ℕ
  hon : oldToNewNat=(buildLocalIdxGo (fun _ : Fin H.K=>0) 0 survList).val
  rootsOld : List (Fin H.K)
  hrootsOld : rootsOld=(List.finRange H.K).filter (fun u=>decide (H.parent u=none))
  rootsArray : Array (Fin H.K)
  hrootsArray : rootsArray=(copyWordListToArray rootsOld #[]).val
  rootToIdx : Fin H.K→ℕ
  hri : rootToIdx=(buildLocalIdxGo (fun _ : Fin H.K=>0) 0 rootsOld).val
  rqAdj : Fin rootsOld.length→List (Fin rootsOld.length)
  hrq : rqAdj=(buildRootQuotDigraph D rootsOld.length (fun x=>rootToIdx (sf.rootOfArr (H.leaf x)))).val
  rqBound : (∑x : Fin rootsOld.length,(rqAdj x).length)≤D.M
  topology : Option (List (Fin rootsOld.length))
  htopology : topology=(topoSort ⟨rootsOld.length,D.M,rqAdj,rqBound⟩).val

private noncomputable def assembleNormalizedHierarchyWithEmbeddingFromStages {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (_hK0 : H.K ≠ 0) (st : NormalizationStages H hex) : {NH : NormalizedHierarchy D // Nonempty (NormalizationEmbedding H NH)} :=
  let sf := st.sf
  have hsf : sf = (selectSpanningForest H hex).val := st.hsf
  let revDepthOrd := st.revDepthOrd
  have hrev : revDepthOrd = (reverseComp sf.depthOrd).val := st.hrev
  let wS := st.wS
  have hwS : wS = (computeMasses H sf.ch sf.treeLinks revDepthOrd).val := st.hwS
  let wLoc := wS.1; let Sorig := wS.2
  let isNorm := st.isNorm
  have hisNorm : isNorm = (computeNormLinks H Sorig).val := st.hisNorm
  let cr := st.cr
  have hcr : cr = (computeCompRoot H isNorm sf.depthOrd).val := st.hcr
  let cm := st.cm
  have hcm : cm = (computeCompMinH H sf.ch isNorm revDepthOrd).val := st.hcm
  let utn := st.utn
  have hutn : utn = (assignUnits H isNorm cr cm sf.depthOrd).val := st.hutn
  let tblIdx := utn.2.1; let nuOrig := utn.2.2
  let eqData := st.eqData
  have heqData : eqData = (computeEqTop H isNorm tblIdx sf.depthOrd).val := st.heqData
  let isSurv := eqData.1; let eqTop := eqData.2
  let survList : List (Fin H.K) := st.survList
  have hsurvList : survList=(List.finRange H.K).filter (fun u=>isSurv u) :=st.hsurvList
  let K' := survList.length
  let oldToNewNat := st.oldToNewNat
  have hon : oldToNewNat = (buildLocalIdxGo (fun _ : Fin H.K => 0) 0 survList).val := st.hon
  let rootsOld : List (Fin H.K) := st.rootsOld
  have hrootsOld : rootsOld=(List.finRange H.K).filter (fun u=>decide (H.parent u=none)) :=st.hrootsOld
  let numRoots := rootsOld.length
  let rootToIdx := st.rootToIdx
  have hri : rootToIdx = (buildLocalIdxGo (fun _ : Fin H.K => 0) 0 rootsOld).val := st.hri
  let rqAdj := st.rqAdj
  have hrq : rqAdj = (buildRootQuotDigraph D numRoots (fun x => rootToIdx (sf.rootOfArr (H.leaf x)))).val := st.hrq
  by
      -- Verify all invariants cleanly and run `topoSortDAG` on roots!
      have hrev_eq : revDepthOrd = sf.depthOrd.reverse := by rw [hrev]; rfl
      have hmass_s := computeMasses_spec H sf
      have hwLoc_eq : ∀ u, wLoc u = if H.isInternal u = true then
          H.height u + ((sf.treeLinks u).map (·.weight)).sum else 0 := by
        intro u; dsimp only [wLoc]; rw [hwS, hrev_eq]; exact hmass_s.1 u
      have hS_eq : ∀ u, Sorig u = ∑ v ∈ Finset.univ.filter (fun v : Fin H.K =>
          H.toForest.IsAncestor u v ∧ H.isInternal v = true), wLoc v := by
        intro u; dsimp only [Sorig, wLoc]; rw [hwS, hrev_eq]; exact hmass_s.2.1 u
      have hisNorm_iff : ∀ u, isNorm u = true ↔
          H.isInternal u = true ∧ ∃ p, H.parent u = some p ∧ H.height p ≤ 4 * Sorig u := by
        rw [hisNorm]; exact (computeNormLinks_spec H Sorig).1
      have hisNorm_int : ∀ u, isNorm u = true → H.isInternal u = true ∧ (H.parent u).isSome := by
        intro u hu; obtain ⟨hI, p, hp, _⟩ := (hisNorm_iff u).mp hu; exact ⟨hI, by simp [hp]⟩
      have hcr_s := computeCompRoot_spec H isNorm hisNorm_int sf.depthOrd sf.depthOrd_perm sf.depthOrd_sorted
      have hcr_f : ∀ u, isNorm u = false → cr u = u := by rw [hcr]; exact hcr_s.1
      have hcr_t : ∀ u p, isNorm u = true → H.parent u = some p → cr u = cr p := by rw [hcr]; exact hcr_s.2.1
      have hcr_false : ∀ u, isNorm (cr u) = false := by rw [hcr]; exact hcr_s.2.2.1
      have hcr_anc : ∀ u, H.toForest.IsAncestor (cr u) u := by rw [hcr]; exact hcr_s.2.2.2.1
      have hcr_int : ∀ u, H.isInternal u = true → H.isInternal (cr u) = true := by rw [hcr]; exact hcr_s.2.2.2.2.1
      have hcm_s := computeCompMinH_spec H sf isNorm hisNorm_int cr hcr_f hcr_t hcr_anc
      have hcm_ex : ∀ u, H.isInternal u = true →
          ∃ m : Fin H.K, H.isInternal m = true ∧ H.toForest.IsAncestor u m ∧ cr m = cr u ∧ H.height m = cm u := by
        intro u hu; rw [hcm, hrev_eq]; exact (hcm_s.1 u hu).1
      have hcm_min : ∀ u, H.isInternal u = true →
          ∀ v : Fin H.K, H.isInternal v = true → H.toForest.IsAncestor u v → cr v = cr u → cm u ≤ H.height v := by
        intro u hu; rw [hcm, hrev_eq]; exact (hcm_s.1 u hu).2
      have hutn_s := assignUnits_spec H sf isNorm hisNorm_int cr hcr_f hcr_t hcr_false hcr_anc hcr_int cm hcm_ex hcm_min
      have hnu_bounds : ∀ u, H.isInternal u = true →
          nuOrig u = (2 : ℝ) ^ (tblIdx u) * cm (cr u) ∧
          (2 : ℝ) ^ (tblIdx u) * cm (cr u) ≤ H.height u ∧
          H.height u < (2 : ℝ) ^ (tblIdx u + 1) * cm (cr u) ∧
          H.height u / 2 < nuOrig u ∧ nuOrig u ≤ H.height u := by
        intro u hu; dsimp only [nuOrig, tblIdx]; rw [hutn]; exact hutn_s.1 u hu
      have htbl_mono : ∀ u p, isNorm u = true → H.parent u = some p → tblIdx u ≤ tblIdx p := by
        intro u p hn hp; dsimp only [tblIdx]; rw [hutn]; exact hutn_s.2.1 u p hn hp
      -- Root quotient DAG proof
      have hrootsOld_nd : rootsOld.Nodup := by rw [hrootsOld];exact (List.nodup_finRange H.K).filter _
      have hri_s := buildLocalIdxGo_spec (fun _ : Fin H.K => 0) 0 rootsOld hrootsOld_nd
      have hrq_s := buildRootQuotDigraph_spec D numRoots (fun x => rootToIdx (sf.rootOfArr (H.leaf x)))
      let rootG : Digraph :=
        { k := numRoots
          l := D.M
          adj := rqAdj
          adj_sum_len := by rw [hrq]; exact hrq_s.1 }
      have hrootG_dag : rootG.IsDAG := by
        -- Every arc in rootG strictly increases `H.rootRank (rootsOld[u])`!
        have hstep_rank : ∀ u v : Fin numRoots, v ∈ rootG.adj u →
            H.rootRank (rootsOld[u.val]'u.isLt) < H.rootRank (rootsOld[v.val]'v.isLt) := by
          intro u v hv
          dsimp only [rootG] at hv; rw [hrq, hrq_s.2.1] at hv
          obtain ⟨e, he1, he2, huv⟩ := hv
          have hr1_eq : sf.rootOfArr (H.leaf (D.src e)) = H.rootOf (H.leaf (D.src e)) :=
            (sf.rootOfArr_eq _).trans (H.rootOf_eq_forest hex _).symm
          have hr2_eq : sf.rootOfArr (H.leaf (D.dst e)) = H.rootOf (H.leaf (D.dst e)) :=
            (sf.rootOfArr_eq _).trans (H.rootOf_eq_forest hex _).symm
          have hmem1 : H.rootOf (H.leaf (D.src e)) ∈ rootsOld := by
            simp [hrootsOld, List.mem_finRange, H.rootOf_isRoot]
          have hmem2 : H.rootOf (H.leaf (D.dst e)) ∈ rootsOld := by
            simp [hrootsOld, List.mem_finRange, H.rootOf_isRoot]
          obtain ⟨j1, hj1, hjeq1⟩ := List.mem_iff_getElem.mp hmem1
          obtain ⟨j2, hj2, hjeq2⟩ := List.mem_iff_getElem.mp hmem2
          have hidx1 : rootToIdx (H.rootOf (H.leaf (D.src e))) = j1 := by
            rw [← hjeq1, hri]; simpa using hri_s.1 j1 hj1
          have hidx2 : rootToIdx (H.rootOf (H.leaf (D.dst e))) = j2 := by
            rw [← hjeq2, hri]; simpa using hri_s.1 j2 hj2
          rw [hr1_eq, hidx1] at he1; rw [hr2_eq, hidx2] at he2
          have hru : rootsOld[u.val]'u.isLt = H.rootOf (H.leaf (D.src e)) := by
            rw [← hjeq1]; congr 1; omega
          have hrv : rootsOld[v.val]'v.isLt = H.rootOf (H.leaf (D.dst e)) := by
            rw [← hjeq2]; congr 1; omega
          rw [hru, hrv]
          apply H.root_acyclic e
          intro heq
          apply huv; ext
          have : j1 = j2 := by
            rw [← hidx1, ← hidx2, heq]
          omega
        exact dag_of_rank_lt rootG (fun a => H.rootRank (rootsOld[a.val]'a.isLt)) hstep_rank
      let rTopoIdx := st.topology.getD (List.finRange numRoots)
      have hrTopoIdx : rTopoIdx = (topoSortDAG rootG hrootG_dag).val := by
        change st.topology.getD _ = _
        rw [st.htopology]
        rfl
      -- Now assemble all properties of equal-unit contraction!
      exact (by
        have heq_all := computeEqTop_spec H isNorm cr hcr_t cm tblIdx nuOrig
          (fun u hI => (hnu_bounds u hI).1) sf.depthOrd sf.depthOrd_perm sf.depthOrd_sorted
        have hisSurv_spec : ∀ u : Fin H.K, isSurv u = true ↔
            H.isInternal u = false ∨ H.parent u = none ∨
            ∃ p, H.parent u = some p ∧ ¬ (isNorm u = true ∧ tblIdx u = tblIdx p) := by
          dsimp only [isSurv]; rw [heqData]; exact heq_all.1
        have heqTop_spec : (∀ u, isSurv u = true → eqTop u = u) ∧
            (∀ u p, isSurv u = false → H.parent u = some p → eqTop u = eqTop p) ∧
            (∀ u, isSurv (eqTop u) = true) ∧
            (∀ u, H.toForest.IsAncestor (eqTop u) u) ∧
            (∀ u, H.isInternal u = true → H.isInternal (eqTop u) = true ∧ nuOrig (eqTop u) = nuOrig u) ∧
            (∀ u, H.isInternal u = false → eqTop u = u) ∧
            (∀ u p, isSurv u = false → H.parent u = some p →
              H.isInternal u = true ∧ isNorm u = true ∧ tblIdx u = tblIdx p ∧ nuOrig u = nuOrig p) := by
          dsimp only [isSurv, eqTop]; rw [heqData]; exact heq_all.2
        -- Bijection between surviving old nodes (`isSurv u = true`) and `Fin K'`
        have hsurv_nd : survList.Nodup := by rw [hsurvList];exact (List.nodup_finRange H.K).filter _
        have hon_s := buildLocalIdxGo_spec (fun _ : Fin H.K => 0) 0 survList hsurv_nd
        have hK'_le : K' ≤ 2 * D.N := by
          calc K' = survList.length := rfl
            _ ≤ (List.finRange H.K).length := by rw [hsurvList];exact List.length_filter_le _ _
            _ = H.K := List.length_finRange
            _ ≤ 2 * D.N := H.K_le_two_mul_N
        have hsurvivingList : st.survivingArray.toList=survList := by
          rw [st.hsurvivingArray,copyWordListToArray_val];rfl
        have hsurvivingSize : st.survivingArray.size=survList.length := by
          simpa only [Array.length_toList] using congrArg List.length hsurvivingList
        let newToOld : Fin K' → Fin H.K := fun v =>
          st.survivingArray[v.val]'(by rw [hsurvivingSize];exact v.isLt)
        have hnewToOld_list (v : Fin K') : newToOld v=survList[v.val]'v.isLt := by
          have h := congrArg (fun l : List (Fin H.K)=>l[v.val]?) hsurvivingList
          simpa only [Array.getElem?_toList,Array.getElem?_eq_getElem (by rw [hsurvivingSize];exact v.isLt),
            List.getElem?_eq_getElem v.isLt,Option.some.injEq] using h
        have hnewToOld_surv : ∀ v : Fin K', isSurv (newToOld v) = true := fun v => by
          have hm : newToOld v ∈ survList := by rw [hnewToOld_list];exact List.getElem_mem v.isLt
          have hm := (congrArg (fun l => newToOld v ∈ l) hsurvList).mp hm
          exact (List.mem_filter.mp hm).2
        have hnewToOld_inj : Function.Injective newToOld := fun v1 v2 heq => by
          rw [hnewToOld_list,hnewToOld_list] at heq
          ext; exact (List.Nodup.getElem_inj_iff hsurv_nd).mp heq
        have hold_lt : ∀ u : Fin H.K, isSurv u = true → oldToNewNat u < K' := fun u hu => by
          have hm : u ∈ survList := by simp [hsurvList, List.mem_finRange, hu]
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
          have h1 : oldToNewNat u = j := by rw [← hjeq, hon]; simpa using hon_s.1 j hj
          rw [h1]; exact hj
        let oldToNew : (u : Fin H.K) → isSurv u = true → Fin K' := fun u hu =>
          ⟨oldToNewNat u, hold_lt u hu⟩
        have hnew_old : ∀ u (hu : isSurv u = true), newToOld (oldToNew u hu) = u := fun u hu => by
          have hm : u ∈ survList := by simp [hsurvList, List.mem_finRange, hu]
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
          have h1 : oldToNewNat u = j := by rw [← hjeq, hon]; simpa using hon_s.1 j hj
          rw [hnewToOld_list];dsimp only [oldToNew]; simp only [h1]; exact hjeq
        have hold_new : ∀ v : Fin K', oldToNew (newToOld v) (hnewToOld_surv v) = v := fun v =>
          hnewToOld_inj (hnew_old (newToOld v) (hnewToOld_surv v))
        -- Surviving parent function `par' : Fin K' → Option (Fin K')`
        let par' : Fin K' → Option (Fin K') := fun v =>
          match H.parent (newToOld v) with
          | none => none
          | some p => some (oldToNew (eqTop p) (heqTop_spec.2.2.1 p))
        have hpar'_acyc : ∃ wdep : Fin K' → ℕ, ∀ v p, par' v = some p → wdep p < wdep v := by
          refine ⟨fun v => H.depth (newToOld v), fun v p hp => ?_⟩
          dsimp only [par'] at hp
          cases hp0 : H.parent (newToOld v) with
          | none => rw [hp0] at hp; cases hp
          | some p0 =>
            rw [hp0] at hp; cases Option.some.inj hp
            change H.depth (newToOld (oldToNew (eqTop p0) (heqTop_spec.2.2.1 p0))) < H.depth (newToOld v)
            rw [hnew_old (eqTop p0) (heqTop_spec.2.2.1 p0)]
            have h1 := (heqTop_spec.2.2.2.1 p0).1
            have h2 := H.depth_child (newToOld v) p0 hp0
            simp only [OrderedHierarchy.toForest_depth] at h1; omega
        let forest' : RootedForest K' := rootedForestOfAcyclic par' hpar'_acyc
        have hforest'_par : forest'.parent = par' := rfl
        -- Crucial ancestor equivalence: `forest'.IsAncestor a v ↔ H.toForest.IsAncestor (newToOld a) (newToOld v)`!
        have hanc'_iff : ∀ a v : Fin K', forest'.IsAncestor a v ↔ H.toForest.IsAncestor (newToOld a) (newToOld v) := by
          -- Forward by induction on forest'.depth v - forest'.depth a
          have hfwd : ∀ (t : ℕ) (v : Fin K'), H.toForest.IsAncestor (newToOld (forest'.ancestorUp v t)) (newToOld v) := by
            intro t
            induction t with
            | zero => intro v; exact H.toForest.isAncestor_refl _
            | succ t iht =>
              intro v
              cases hp : forest'.parent v with
              | none => rw [forest'.ancestorUp_root hp]; exact H.toForest.isAncestor_refl _
              | some q =>
                rw [forest'.ancestorUp_parent hp]
                have h1 := iht q
                rw [hforest'_par] at hp; dsimp only [par'] at hp
                cases hp0 : H.parent (newToOld v) with
                | none => rw [hp0] at hp; cases hp
                | some p0 =>
                  rw [hp0] at hp; cases Option.some.inj hp
                  rw [hnew_old (eqTop p0) (heqTop_spec.2.2.1 p0)] at h1
                  exact H.toForest.isAncestor_trans h1
                    (H.toForest.isAncestor_trans (heqTop_spec.2.2.2.1 p0) (H.toForest.isAncestor_parent hp0))
          -- Backward by induction on H.depth (newToOld v) - H.depth (newToOld a)
          have hbwd : ∀ (t : ℕ) (a v : Fin K'), H.toForest.IsAncestor (newToOld a) (newToOld v) →
              H.depth (newToOld v) - H.depth (newToOld a) ≤ t → forest'.IsAncestor a v := by
            intro t
            induction t with
            | zero =>
              intro a v hav hdt
              have hdeq : H.depth (newToOld a) = H.depth (newToOld v) := by
                have h1 := hav.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
              have heq : newToOld a = newToOld v := by
                have := hav.2; change H.toForest.ancestorAt (newToOld v) (H.depth (newToOld a)) = newToOld a at this
                rw [hdeq, H.toForest_ancestorAt_depth] at this; exact this.symm
              rw [hnewToOld_inj heq]; exact forest'.isAncestor_refl v
            | succ t iht =>
              intro a v hav hdt
              by_cases heq : a = v
              · subst heq; exact forest'.isAncestor_refl a
              · have hne : newToOld a ≠ newToOld v := fun h => heq (hnewToOld_inj h)
                cases hp0 : H.parent (newToOld v) with
                | none =>
                  have hd0 : H.depth (newToOld v) = 0 := H.depth_root _ hp0
                  have hle := hav.1; simp only [OrderedHierarchy.toForest_depth] at hle
                  have hda0 : H.depth (newToOld a) = 0 := by omega
                  have ha := hav.2; simp only [OrderedHierarchy.toForest_depth] at ha
                  rw [hda0, ← hd0, H.toForest_ancestorAt_depth] at ha
                  exact absurd ha.symm hne
                | some p0 =>
                  have hap0 : H.toForest.IsAncestor (newToOld a) p0 :=
                    H.toForest.isAncestor_of_parent_ne hp0 hav hne
                  -- Claim: `newToOld a` is an ancestor of `eqTop p0`!
                  have ha_et : H.toForest.IsAncestor (newToOld a) (eqTop p0) := by
                    have hstop : ∀ (k : ℕ) (w : Fin H.K), H.toForest.IsAncestor (newToOld a) w →
                        H.depth w - H.depth (newToOld a) = k → H.toForest.IsAncestor (newToOld a) (eqTop w) := by
                      intro k
                      induction k with
                      | zero =>
                        intro w haw hdk
                        have hdeq : H.depth (newToOld a) = H.depth w := by
                          have h1 := haw.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
                        have heqw : newToOld a = w := by
                          have := haw.2; change H.toForest.ancestorAt w (H.depth (newToOld a)) = newToOld a at this
                          rw [hdeq, H.toForest_ancestorAt_depth] at this; exact this.symm
                        rw [← heqw, heqTop_spec.1 _ (hnewToOld_surv a)]; exact H.toForest.isAncestor_refl _
                      | succ k ihk =>
                        intro w haw hdk
                        by_cases hsw : isSurv w = true
                        · rw [heqTop_spec.1 w hsw]; exact haw
                        · have hswf : isSurv w = false := Bool.eq_false_iff.mpr hsw
                          have hne_w : newToOld a ≠ w := fun h => by subst h; omega
                          cases hpw : H.parent w with
                          | none => have := H.depth_root w hpw; omega
                          | some pw =>
                            rw [heqTop_spec.2.1 w pw hswf hpw]
                            exact ihk pw (H.toForest.isAncestor_of_parent_ne hpw haw hne_w)
                              (by have := H.depth_child w pw hpw; omega)
                    exact hstop (H.depth p0 - H.depth (newToOld a)) p0 hap0 rfl
                  set q : Fin K' := oldToNew (eqTop p0) (heqTop_spec.2.2.1 p0)
                  have hp_v : forest'.parent v = some q := by
                    rw [hforest'_par]; dsimp only [par']; rw [hp0]
                  have hq_anc : H.toForest.IsAncestor (newToOld a) (newToOld q) := by
                    dsimp only [q]; rw [hnew_old (eqTop p0) (heqTop_spec.2.2.1 p0)]; exact ha_et
                  have hd_drop : H.depth (newToOld q) < H.depth (newToOld v) := by
                    dsimp only [q]; rw [hnew_old (eqTop p0) (heqTop_spec.2.2.1 p0)]
                    have h1 := (heqTop_spec.2.2.2.1 p0).1
                    have h2 := H.depth_child (newToOld v) p0 hp0
                    simp only [OrderedHierarchy.toForest_depth] at h1; omega
                  exact forest'.isAncestor_trans (iht a q hq_anc (by omega)) (forest'.isAncestor_parent hp_v)
          intro a v
          constructor
          · intro h; obtain ⟨t, _, rfl⟩ := (forest'.isAncestor_iff_ancestorUp a v).mp h; exact hfwd t v
          · intro h; exact hbwd (H.depth (newToOld v) - H.depth (newToOld a)) a v h (le_refl _)
        -- Leaf embedding `leaf' : Fin D.N → Fin K'`
        have hleaf_surv : ∀ x : Fin D.N, isSurv (H.leaf x) = true := fun x =>
          (hisSurv_spec _).mpr (Or.inl (H.leaf_not_internal x))
        let leaf' : Fin D.N → Fin K' := fun x => oldToNew (H.leaf x) (hleaf_surv x)
        have hnew_leaf : ∀ x : Fin D.N, newToOld (leaf' x) = H.leaf x := fun x => hnew_old (H.leaf x) (hleaf_surv x)
        have hleaf'_inj : Function.Injective leaf' := fun x1 x2 heq =>
          H.leaf_inj (by rw [← hnew_leaf x1, ← hnew_leaf x2, heq])
        have hisInt'_iff : ∀ v : Fin K', H.isInternal (newToOld v) = true ↔ v ∉ Set.range leaf' := by
          intro v; rw [H.isInternal_iff]
          constructor
          · rintro h ⟨x, rfl⟩; exact h ⟨x, (hnew_leaf x).symm⟩
          · rintro h ⟨x, hx⟩; apply h; refine ⟨x, hnewToOld_inj ?_⟩; rw [hnew_leaf, hx]
        -- Surviving internal nodes have degree ≥ 2!
        have hdeg2' : ∀ v : Fin K', H.isInternal (newToOld v) = true →
            2 ≤ (Finset.univ.filter fun c : Fin K' => forest'.parent c = some v).card := by
          intro v hvI
          -- Every node w in the contracted component C_v = {w | eqTop w = newToOld v} is internal and has ≥ 2 children in H!
          -- Count edges leaving C_v: each non-top w ∈ C_v has its parent inside C_v, so #edges inside C_v = |C_v| - 1,
          -- while total H-children of nodes in C_v is ≥ 2 * |C_v|, leaving ≥ |C_v| + 1 ≥ 2 surviving children!
          set u0 := newToOld v
          set comp := Finset.univ.filter (fun w : Fin H.K => eqTop w = u0)
          have hu0_mem : u0 ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqTop_spec.1 u0 (hnewToOld_surv v)⟩
          have hcomp_int : ∀ w ∈ comp, H.isInternal w = true := by
            intro w hw; have hew := (Finset.mem_filter.mp hw).2
            cases hI : H.isInternal w with
            | true => rfl
            | false =>
              exfalso; have := heqTop_spec.2.2.2.2.2.1 w hI; rw [hew] at this
              rw [this, hI] at hvI; exact Bool.noConfusion hvI
          set allCh := comp.biUnion (fun w => Finset.univ.filter fun c : Fin H.K => H.parent c = some w)
          have hpair : Set.PairwiseDisjoint (comp : Set (Fin H.K))
              (fun w => Finset.univ.filter fun c : Fin H.K => H.parent c = some w) := by
            intro w1 _ w2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c h1 h2
            simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact hne (Option.some.inj h2.2)
          have hallCh_card : 2 * comp.card ≤ allCh.card := by
            rw [Finset.card_biUnion hpair]
            calc 2 * comp.card = ∑ _w ∈ comp, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ w ∈ comp, (Finset.univ.filter fun c : Fin H.K => H.parent c = some w).card :=
                Finset.sum_le_sum fun w hw => H.internal_deg_ge_two w (hcomp_int w hw)
          -- Split `allCh` into `allCh ∩ comp` (which is ⊆ comp.erase u0) and `allCh \ comp` (each is surviving with forest'.parent = some v!)
          have hin_sub : allCh ∩ comp ⊆ comp.erase u0 := by
            intro c hc
            obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
            obtain ⟨w, hw, hpc⟩ := Finset.mem_biUnion.mp hc1
            have hpw := (Finset.mem_filter.mp hpc).2
            refine Finset.mem_erase.mpr ⟨?_, hc2⟩
            intro hcu0; subst hcu0
            have hanc_w := heqTop_spec.2.2.2.1 w
            rw [(Finset.mem_filter.mp hw).2] at hanc_w
            have h1 := hanc_w.1; have h2 := H.depth_child u0 w hpw
            simp only [OrderedHierarchy.toForest_depth] at h1; omega
          have hin_card : (allCh ∩ comp).card ≤ comp.card - 1 := by
            calc (allCh ∩ comp).card ≤ (comp.erase u0).card := Finset.card_le_card hin_sub
              _ = comp.card - 1 := Finset.card_erase_of_mem hu0_mem
          have hout_card : comp.card + 1 ≤ (allCh \ comp).card := by
            have := Finset.card_sdiff_add_card_inter allCh comp
            have hpos : 1 ≤ comp.card := Finset.card_pos.mpr ⟨u0, hu0_mem⟩
            omega
          -- Every c ∈ allCh \ comp is surviving and maps injectively to a child of v in forest'!
          have hout_surv : ∀ c ∈ allCh \ comp, isSurv c = true ∧
              ∃ w, H.parent c = some w ∧ eqTop w = u0 := by
            intro c hc
            obtain ⟨hc1, hc2⟩ := Finset.mem_sdiff.mp hc
            obtain ⟨w, hw, hpc⟩ := Finset.mem_biUnion.mp hc1
            have hpw := (Finset.mem_filter.mp hpc).2
            have hew := (Finset.mem_filter.mp hw).2
            refine ⟨?_, w, hpw, hew⟩
            cases hs : isSurv c with
            | true => rfl
            | false =>
              exfalso; apply hc2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heqTop_spec.2.1 c w hs hpw).trans hew⟩
          have hcard_le : (allCh \ comp).card ≤
              (Finset.univ.filter fun c : Fin K' => forest'.parent c = some v).card := by
            refine Finset.card_le_card_of_injOn (fun c => if hs : isSurv c = true then oldToNew c hs else v) ?_ ?_
            · intro c hc
              obtain ⟨hs, w, hpw, hew⟩ := hout_surv c hc
              simp only [hs, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hforest'_par]; dsimp only [par']; rw [hnew_old c hs, hpw]; dsimp only
              congr 1; apply hnewToOld_inj; rw [hnew_old (eqTop w) (heqTop_spec.2.2.1 w), hew]
            · intro c1 hc1 c2 hc2 heq
              have hs1 := (hout_surv c1 hc1).1
              have hs2 := (hout_surv c2 hc2).1
              simp only [hs1, hs2, ↓reduceDIte] at heq
              have := congrArg newToOld heq
              rwa [hnew_old c1 hs1, hnew_old c2 hs2] at this
          have hpos : 1 ≤ comp.card := Finset.card_pos.mpr ⟨u0, hu0_mem⟩
          omega
        -- Mass sum bound `∑_{v internal} S'(v) / nu'(v) ≤ 8 * H.c0 * D.N`!
        let nu' : Fin K' → ℝ := fun v => if H.isInternal (newToOld v) then nuOrig (newToOld v) else 0
        let S' : Fin K' → ℝ := fun v => Sorig (newToOld v)
        have hnu'_pos : ∀ v : Fin K', H.isInternal (newToOld v) = true → 0 < nu' v := fun v hv => by
          dsimp only [nu']; simp only [hv, ↓reduceIte]
          have := (hnu_bounds (newToOld v) hv).2.2.2.1
          have := H.height_pos (newToOld v) hv; linarith
        have hparent_doub : ∀ v p : Fin K', H.isInternal (newToOld v) = true →
            forest'.parent v = some p →
            2 * nu' v ≤ nu' p ∧ ((∃ j : ℕ, nu' p = (2 : ℝ) ^ j * nu' v) ∨ 2 * S' v < nu' p) := by
          intro v p hv hp
          rw [hforest'_par] at hp; dsimp only [par'] at hp
          cases hp0 : H.parent (newToOld v) with
          | none => rw [hp0] at hp; cases hp
          | some p0 =>
            rw [hp0] at hp; cases Option.some.inj hp
            have hp0I : H.isInternal p0 = true := H.isInternal_of_parent hp0
            have hetI := (heqTop_spec.2.2.2.2.1 p0 hp0I).1
            have hnu_et := (heqTop_spec.2.2.2.2.1 p0 hp0I).2
            have hp_new : newToOld (oldToNew (eqTop p0) (heqTop_spec.2.2.1 p0)) = eqTop p0 :=
              hnew_old (eqTop p0) (heqTop_spec.2.2.1 p0)
            have hnu_p : nu' (oldToNew (eqTop p0) (heqTop_spec.2.2.1 p0)) = nuOrig p0 := by
              dsimp only [nu']; rw [hp_new]; simp only [hetI, ↓reduceIte]; exact hnu_et
            have hnu_v : nu' v = nuOrig (newToOld v) := by dsimp only [nu']; simp [hv]
            rw [hnu_p, hnu_v]
            by_cases hnv : isNorm (newToOld v) = true
            · -- Linked boundary: dyadic alignment AND strict doubling (since v survived, tblIdx v < tblIdx p0)!
              have hle : tblIdx (newToOld v) ≤ tblIdx p0 := htbl_mono (newToOld v) p0 hnv hp0
              have hne : tblIdx (newToOld v) ≠ tblIdx p0 := by
                intro heq
                rcases (hisSurv_spec (newToOld v)).mp (hnewToOld_surv v) with hF | hpnone | ⟨p', hp', hnc⟩
                · rw [hv] at hF; exact Bool.noConfusion hF
                · rw [hp0] at hpnone; cases hpnone
                · rw [hp0] at hp'; cases Option.some.inj hp'; exact hnc ⟨hnv, heq⟩
              have hlt : tblIdx (newToOld v) < tblIdx p0 := by omega
              have hcr_eq : cr (newToOld v) = cr p0 := hcr_t (newToOld v) p0 hnv hp0
              have hbv := (hnu_bounds (newToOld v) hv).1
              have hbp := (hnu_bounds p0 hp0I).1
              have hdyad : nuOrig p0 = (2 : ℝ) ^ (tblIdx p0 - tblIdx (newToOld v)) * nuOrig (newToOld v) := by
                rw [hbp, hbv, ← hcr_eq, ← mul_assoc, ← pow_add]
                congr 2; omega
              have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (tblIdx p0 - tblIdx (newToOld v)) := by
                have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (tblIdx p0 - tblIdx (newToOld v)) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                simpa using this
              have hnuv_pos : 0 < nuOrig (newToOld v) := by
                have := hnu'_pos v hv; rwa [hnu_v] at this
              refine ⟨by rw [hdyad]; nlinarith, Or.inl ⟨tblIdx p0 - tblIdx (newToOld v), hdyad⟩⟩
            · -- Unlinked boundary: `4 * Sorig (newToOld v) < H.height p0 < 2 * nuOrig p0`, so `2 * S' v < nuOrig p0`!
              have h4S : 4 * Sorig (newToOld v) < H.height p0 := by
                by_contra hge; push Not at hge
                exact hnv ((hisNorm_iff (newToOld v)).mpr ⟨hv, p0, hp0, hge⟩)
              have hbp := (hnu_bounds p0 hp0I).2.2.2.1
              have h2S : 2 * S' v < nuOrig p0 := by dsimp only [S']; linarith
              have hnu_le_S : nuOrig (newToOld v) ≤ Sorig (newToOld v) := by
                have h1 := (hnu_bounds (newToOld v) hv).2.2.2.2
                have h2 : H.height (newToOld v) ≤ Sorig (newToOld v) := by
                  rw [hS_eq]
                  have hmem : newToOld v ∈ Finset.univ.filter (fun w : Fin H.K =>
                      H.toForest.IsAncestor (newToOld v) w ∧ H.isInternal w = true) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.isAncestor_refl _, hv⟩
                  have hnn : ∀ w, 0 ≤ wLoc w := fun w => by
                    rw [hwLoc_eq]; split_ifs with hI
                    · exact add_nonneg (le_of_lt (H.height_pos w hI))
                        (List.sum_nonneg fun x hx => by obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hx; exact lk.weight_nonneg)
                    · exact le_refl 0
                  have hle1 := Finset.single_le_sum (fun w _ => hnn w) hmem
                  have hle2 : H.height (newToOld v) ≤ wLoc (newToOld v) := by
                    rw [hwLoc_eq]; simp only [hv, ↓reduceIte]
                    have : 0 ≤ ((sf.treeLinks (newToOld v)).map (·.weight)).sum :=
                      List.sum_nonneg fun x hx => by obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hx; exact lk.weight_nonneg
                    linarith
                  linarith
                linarith
              exact ⟨by dsimp only [S'] at h2S; linarith, Or.inr h2S⟩
        have hsum_mass : (∑ v ∈ Finset.univ.filter (fun v : Fin K' => H.isInternal (newToOld v) = true),
            S' v / nu' v) ≤ 8 * H.c0 * (D.N : ℝ) := by
          -- Swap sums: `∑_{v surv int} S'(v) / nu'(v) = ∑_{u orig int} wLoc u * (∑_{v surv int, anc v u} 1 / nu'(v))`!
          have hswap : (∑ v ∈ Finset.univ.filter (fun v : Fin K' => H.isInternal (newToOld v) = true),
              S' v / nu' v) =
              ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
                wLoc u *
                  ∑ v ∈ Finset.univ.filter (fun v : Fin K' =>
                    H.isInternal (newToOld v) = true ∧ H.toForest.IsAncestor (newToOld v) u),
                    1 / nu' v := by
            calc ∑ v ∈ Finset.univ.filter (fun v : Fin K' => H.isInternal (newToOld v) = true), S' v / nu' v
                = ∑ v ∈ Finset.univ.filter (fun v : Fin K' => H.isInternal (newToOld v) = true),
                    ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
                      if H.toForest.IsAncestor (newToOld v) u then wLoc u * (1 / nu' v) else 0 := by
                  apply Finset.sum_congr rfl; intro v _
                  dsimp only [S']; rw [hS_eq, div_eq_mul_one_div, Finset.sum_mul, ← Finset.sum_filter]
                  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
              _ = ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
                    ∑ v ∈ Finset.univ.filter (fun v : Fin K' => H.isInternal (newToOld v) = true),
                      if H.toForest.IsAncestor (newToOld v) u then wLoc u * (1 / nu' v) else 0 := Finset.sum_comm
              _ = _ := by
                  apply Finset.sum_congr rfl; intro u _
                  rw [← Finset.sum_filter, Finset.mul_sum]
                  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hswap]
          -- For each original internal node `u`, its surviving ancestors in `forest'` start at `v0 = oldToNew (eqTop u)`
          -- with `nu'(v0) = nuOrig u > H.height u / 2` and at least double at every step!
          have hper_u : ∀ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
              (∑ v ∈ Finset.univ.filter (fun v : Fin K' =>
                H.isInternal (newToOld v) = true ∧ H.toForest.IsAncestor (newToOld v) u), 1 / nu' v) ≤
              4 / H.height u := by
            intro u hu
            have huI : H.isInternal u = true := (Finset.mem_filter.mp hu).2
            set v0 : Fin K' := oldToNew (eqTop u) (heqTop_spec.2.2.1 u)
            have hv0_new : newToOld v0 = eqTop u := hnew_old (eqTop u) (heqTop_spec.2.2.1 u)
            have hv0_I : H.isInternal (newToOld v0) = true := by
              rw [hv0_new]; exact (heqTop_spec.2.2.2.2.1 u huI).1
            have hv0_nu : nu' v0 = nuOrig u := by
              dsimp only [nu']; rw [hv0_new]; simp only [(heqTop_spec.2.2.2.2.1 u huI).1, ↓reduceIte]
              exact (heqTop_spec.2.2.2.2.1 u huI).2
            -- Surviving ancestors of `u` are EXACTLY the `forest'`-ancestors of `v0`!
            have hset_eq : Finset.univ.filter (fun v : Fin K' =>
                H.isInternal (newToOld v) = true ∧ H.toForest.IsAncestor (newToOld v) u) =
                Finset.univ.filter (fun v : Fin K' => forest'.IsAncestor v v0) := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, hvu⟩
                rw [hanc'_iff, hv0_new]
                -- `newToOld v` is surviving and ancestor of `u` → must be ancestor of `eqTop u`!
                have hstop : ∀ (k : ℕ) (w : Fin H.K), H.toForest.IsAncestor (newToOld v) w →
                    H.depth w - H.depth (newToOld v) = k → H.toForest.IsAncestor (newToOld v) (eqTop w) := by
                  intro k
                  induction k with
                  | zero =>
                    intro w hvw hdk
                    have hdeq : H.depth (newToOld v) = H.depth w := by
                      have h1 := hvw.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
                    have heqw : newToOld v = w := by
                      have := hvw.2; change H.toForest.ancestorAt w (H.depth (newToOld v)) = newToOld v at this
                      rw [hdeq, H.toForest_ancestorAt_depth] at this; exact this.symm
                    rw [← heqw, heqTop_spec.1 _ (hnewToOld_surv v)]; exact H.toForest.isAncestor_refl _
                  | succ k ihk =>
                    intro w hvw hdk
                    by_cases hsw : isSurv w = true
                    · rw [heqTop_spec.1 w hsw]; exact hvw
                    · have hswf : isSurv w = false := Bool.eq_false_iff.mpr hsw
                      have hne_w : newToOld v ≠ w := fun h => by subst h; omega
                      cases hpw : H.parent w with
                      | none => have := H.depth_root w hpw; omega
                      | some pw =>
                        rw [heqTop_spec.2.1 w pw hswf hpw]
                        exact ihk pw (H.toForest.isAncestor_of_parent_ne hpw hvw hne_w)
                          (by have := H.depth_child w pw hpw; omega)
                exact hstop (H.depth u - H.depth (newToOld v)) u hvu rfl
              · intro hvv0
                have h1 : H.toForest.IsAncestor (newToOld v) (eqTop u) := by
                  have := (hanc'_iff v v0).mp hvv0; rwa [hv0_new] at this
                have hvu := H.toForest.isAncestor_trans h1 (heqTop_spec.2.2.2.1 u)
                refine ⟨?_, hvu⟩
                by_cases heq : v = v0
                · rw [heq]; exact hv0_I
                · have hlt : forest'.depth v < forest'.depth v0 := by
                    rcases lt_or_eq_of_le hvv0.1 with h | h
                    · exact h
                    · exfalso; apply heq; have := hvv0.2; rw [h, forest'.ancestorAt_depth] at this; exact this.symm
                  set c := forest'.ancestorAt v0 (forest'.depth v + 1)
                  have hdc : forest'.depth c = forest'.depth v + 1 := forest'.depth_ancestorAt (by omega)
                  cases hpc : forest'.parent c with
                  | none => have := forest'.depth_root c hpc; omega
                  | some q =>
                    have hdq : forest'.depth q = forest'.depth v := by have := forest'.depth_parent c q hpc; omega
                    have hqe : q = v := by
                      have h2 := forest'.ancestorAt_parent hpc (le_refl (forest'.depth q))
                      rw [forest'.ancestorAt_depth] at h2
                      rw [← h2, hdq, forest'.ancestorAt_ancestorAt (by omega) (by omega), hvv0.2]
                    rw [hqe] at hpc
                    rw [hforest'_par] at hpc; dsimp only [par'] at hpc
                    cases hp0 : H.parent (newToOld c) with
                    | none => rw [hp0] at hpc; cases hpc
                    | some p0 =>
                      rw [hp0] at hpc; have hveq := Option.some.inj hpc
                      rw [← hveq, hnew_old (eqTop p0) (heqTop_spec.2.2.1 p0)]
                      exact (heqTop_spec.2.2.2.2.1 p0 (H.isInternal_of_parent hp0)).1
            rw [hset_eq]
            -- List all ancestors of `v0` in `forest'` as `t = 0, 1, ..., forest'.depth v0`
            let ancList : List (Fin K') :=
              (List.range (forest'.depth v0 + 1)).map (fun t => forest'.ancestorUp v0 t)
            have hanc_nd : ancList.Nodup := by
              rw [List.nodup_map_iff_inj_on List.nodup_range]
              intro t1 ht1 t2 ht2 heq
              rw [List.mem_range] at ht1 ht2
              have hd := congrArg forest'.depth heq
              rw [forest'.depth_ancestorUp, forest'.depth_ancestorUp] at hd; omega
            have hanc_fin : ancList.toFinset = Finset.univ.filter (fun v : Fin K' => forest'.IsAncestor v v0) := by
              ext v
              simp only [ancList, List.mem_toFinset, List.mem_map, List.mem_range,
                Finset.mem_filter, Finset.mem_univ, true_and, forest'.isAncestor_iff_ancestorUp]
              constructor
              · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
              · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
            have hsum_list : (∑ v ∈ Finset.univ.filter (fun v : Fin K' => forest'.IsAncestor v v0), 1 / nu' v) =
                ((ancList.map nu').map fun x => 1 / x).sum := by
              rw [← hanc_fin, List.map_map]
              have h1 : ∀ (l : List (Fin K')) (f : Fin K' → ℝ), l.Nodup →
                  (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
                intro l f hnd
                induction l with
                | nil => simp
                | cons a tl iht =>
                  obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
                  rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                    Finset.sum_insert (List.mem_toFinset.not.mpr ha), iht htl]
              exact (h1 ancList (fun v => 1 / nu' v) hanc_nd).symm
            rw [hsum_list]
            have hanc_int : ∀ v ∈ ancList, H.isInternal (newToOld v) = true := by
              intro v hv
              have hv' : v ∈ Finset.univ.filter (fun v : Fin K' => forest'.IsAncestor v v0) := by
                rw [← hanc_fin]; exact List.mem_toFinset.mpr hv
              rw [← hset_eq] at hv'
              exact (Finset.mem_filter.mp hv').2.1
            have hge_v0 : ∀ t, t ≤ forest'.depth v0 → nu' v0 ≤ nu' (forest'.ancestorUp v0 t) := by
              intro t
              induction t with
              | zero => intro _; simp
              | succ t iht =>
                intro ht
                have hrec := iht (by omega)
                have hv_cur : forest'.ancestorUp v0 t ∈ ancList :=
                  List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩
                have hI_cur := hanc_int _ hv_cur
                cases hp : forest'.parent (forest'.ancestorUp v0 t) with
                | none =>
                  have hd := forest'.depth_root _ hp
                  rw [forest'.depth_ancestorUp] at hd; omega
                | some p =>
                  have hstep : forest'.ancestorUp v0 (t + 1) = p := by
                    rw [← forest'.ancestorUp_add v0 t 1]; simp [RootedForest.ancestorUp, hp]
                  rw [hstep]
                  have h2 := (hparent_doub _ p hI_cur hp).1
                  have hpos := hnu'_pos _ hI_cur
                  linarith
            have hbound_geom := sum_inv_le_two_div (by rw [hv0_nu]; linarith [(hnu_bounds u huI).2.2.2.1, H.height_pos u huI] : 0 < nu' v0)
              (ancList.map nu')
              (by
                intro x hx
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
                obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
                rw [List.mem_range] at ht
                exact hge_v0 t (by omega))
              (by
                intro i hi
                simp only [ancList, List.length_map, List.length_range] at hi
                simp only [ancList, List.getElem_map, List.getElem_range]
                have hI_i := hanc_int (forest'.ancestorUp v0 i)
                  (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
                cases hp : forest'.parent (forest'.ancestorUp v0 i) with
                | none =>
                  have hd := forest'.depth_root _ hp
                  rw [forest'.depth_ancestorUp] at hd; omega
                | some p =>
                  have hstep : forest'.ancestorUp v0 (i + 1) = p := by
                    rw [← forest'.ancestorUp_add v0 i 1]; simp [RootedForest.ancestorUp, hp]
                  rw [hstep]
                  exact (hparent_doub _ p hI_i hp).1)
            refine hbound_geom.trans ?_
            rw [hv0_nu]
            have hpos_h := H.height_pos u huI
            have hhalf := (hnu_bounds u huI).2.2.2.1
            have hpos_nu : 0 < nuOrig u := by linarith
            rw [div_le_div_iff₀ hpos_nu hpos_h]
            linarith
          have hw_bound : ∀ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
              wLoc u *
                (∑ v ∈ Finset.univ.filter (fun v : Fin K' =>
                  H.isInternal (newToOld v) = true ∧ H.toForest.IsAncestor (newToOld v) u), 1 / nu' v) ≤
              4 * H.c0 * ((sf.ch u).length : ℝ) := by
            intro u hu
            have huI : H.isInternal u = true := (Finset.mem_filter.mp hu).2
            have hpos := H.height_pos u huI
            have hw_nn : 0 ≤ wLoc u := by
              rw [hwLoc_eq]; simp only [huI, ↓reduceIte]
              exact add_nonneg (le_of_lt hpos)
                (List.sum_nonneg fun x hx => by obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hx; exact lk.weight_nonneg)
            have hw_le : wLoc u ≤ ((sf.ch u).length : ℝ) * H.c0 * H.height u := by
              rw [hwLoc_eq]; simp only [huI, ↓reduceIte]
              have hsum_lk : ((sf.treeLinks u).map (·.weight)).sum ≤
                  ((sf.treeLinks u).length : ℝ) * (H.c0 * H.height u) := by
                have hgen : ∀ (ls : List (PhysLink D)), (∀ lk ∈ ls, lk.weight ≤ H.c0 * H.height u) →
                    (ls.map (·.weight)).sum ≤ (ls.length : ℝ) * (H.c0 * H.height u) := by
                  intro ls
                  induction ls with
                  | nil => intro _; simp
                  | cons lk tl iht =>
                    intro hlk; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
                    have := hlk lk List.mem_cons_self
                    have := iht fun x hx => hlk x (List.mem_cons_of_mem _ hx); linarith
                exact hgen (sf.treeLinks u) (fun lk hlk => (sf.treeLinks_bound u huI lk hlk).1)
              have hlen := sf.treeLinks_len u huI
              have hdeg2 : 1 ≤ (sf.ch u).length := by
                have hc : (sf.ch u).length = (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card := by
                  rw [← List.toFinset_card_of_nodup (sf.ch_nd u)]; congr 1; ext c; simp [sf.ch_mem]
                have := H.internal_deg_ge_two u huI; omega
              have hcast : ((sf.treeLinks u).length : ℝ) = ((sf.ch u).length : ℝ) - 1 := by
                rw [hlen, Nat.cast_sub hdeg2, Nat.cast_one]
              have hc0 := H.c0_ge_one
              have hhc0 : H.height u ≤ H.c0 * H.height u := by nlinarith
              nlinarith
            calc wLoc u * _ ≤ wLoc u * (4 / H.height u) := mul_le_mul_of_nonneg_left (hper_u u hu) hw_nn
              _ = 4 * (wLoc u / H.height u) := by ring
              _ ≤ 4 * (((sf.ch u).length : ℝ) * H.c0) := by gcongr; rw [div_le_iff₀ hpos]; exact hw_le
              _ = 4 * H.c0 * ((sf.ch u).length : ℝ) := by ring
          have hsum_deg : (∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
              ((sf.ch u).length : ℝ)) ≤ 2 * (D.N : ℝ) := by
            have hnat : (∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true), (sf.ch u).length) ≤ 2 * D.N := by
              have hcard : ∀ u : Fin H.K, (sf.ch u).length =
                  (Finset.univ.filter fun c : Fin H.K => H.parent c = some u).card := fun u => by
                rw [← List.toFinset_card_of_nodup (sf.ch_nd u)]; congr 1; ext c; simp [sf.ch_mem]
              simp_rw [hcard]
              have hcc := H.card_counts.2.1; dsimp only at hcc
              have hK := H.K_le_two_mul_N; omega
            exact_mod_cast hnat
          calc _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
                  4 * H.c0 * ((sf.ch u).length : ℝ) := Finset.sum_le_sum hw_bound
            _ = 4 * H.c0 * ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => H.isInternal u = true),
                  ((sf.ch u).length : ℝ) := by rw [Finset.mul_sum]
            _ ≤ 4 * H.c0 * (2 * (D.N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsum_deg (by linarith [H.c0_ge_one])
            _ = 8 * H.c0 * (D.N : ℝ) := by ring
        -- Surviving root order mapped from `rTopoIdx`
        have hrootsList : st.rootsArray.toList=rootsOld := by
          rw [st.hrootsArray,copyWordListToArray_val];rfl
        have hrootsSize : st.rootsArray.size=rootsOld.length := by
          simpa only [Array.length_toList] using congrArg List.length hrootsList
        let rootAt : Fin numRoots→Fin H.K := fun i=>
          st.rootsArray[i.val]'(by rw [hrootsSize];exact i.isLt)
        have hrootAt_list (i : Fin numRoots) : rootAt i=rootsOld[i.val]'i.isLt := by
          have h := congrArg (fun l : List (Fin H.K)=>l[i.val]?) hrootsList
          simpa only [Array.getElem?_toList,Array.getElem?_eq_getElem (by rw [hrootsSize];exact i.isLt),
            List.getElem?_eq_getElem i.isLt,Option.some.injEq] using h
        let rootIdxToNew : Fin numRoots → Fin K' := fun i =>
          let r := rootAt i
          have hrp : H.parent r = none := by
            dsimp only [r];rw [hrootAt_list]
            have hm := List.getElem_mem i.isLt
            have hm := (congrArg (fun l => rootsOld[i.val]'i.isLt ∈ l) hrootsOld).mp hm
            exact of_decide_eq_true (List.mem_filter.mp hm).2
          oldToNew r ((hisSurv_spec r).mpr (Or.inr (Or.inl hrp)))
        have hrootIdxToNew_new : ∀ i : Fin numRoots, newToOld (rootIdxToNew i) = rootsOld[i.val]'i.isLt := fun i => by
          dsimp only [rootIdxToNew]
          simp only [hrootAt_list]
          exact hnew_old (rootsOld[i.val]'i.isLt) ((hisSurv_spec (rootsOld[i.val]'i.isLt)).mpr
            (Or.inr (Or.inl (by
              have hm := List.getElem_mem i.isLt
              have hm := (congrArg (fun l => rootsOld[i.val]'i.isLt ∈ l) hrootsOld).mp hm
              exact of_decide_eq_true (List.mem_filter.mp hm).2))))
        have hrootIdxToNew_inj : Function.Injective rootIdxToNew := fun i1 i2 heq => by
          have h := congrArg newToOld heq
          rw [hrootIdxToNew_new, hrootIdxToNew_new] at h
          ext; exact (List.Nodup.getElem_inj_iff hrootsOld_nd).mp h
        let rootOrder' : List (Fin K') := rTopoIdx.map rootIdxToNew
        have hrTopo_s := topoSortDAG_correct rootG hrootG_dag
        have hrootOrder'_nd : rootOrder'.Nodup := by
          dsimp only [rootOrder']
          rw [List.nodup_map_iff hrootIdxToNew_inj]
          rw [hrTopoIdx]; exact hrTopo_s.1.nodup_iff.mpr (List.nodup_finRange numRoots)
        have hrootOrder'_mem : ∀ v : Fin K', v ∈ rootOrder' ↔ forest'.parent v = none := by
          intro v; dsimp only [rootOrder']
          rw [List.mem_map]
          constructor
          · rintro ⟨i, _, rfl⟩
            rw [hforest'_par]; dsimp only [par']; rw [hrootIdxToNew_new]
            have hm := List.getElem_mem i.isLt
            have hm := (congrArg (fun l => rootsOld[i.val]'i.isLt ∈ l) hrootsOld).mp hm
            rw [of_decide_eq_true (List.mem_filter.mp hm).2]
          · intro hp
            rw [hforest'_par] at hp; dsimp only [par'] at hp
            cases hp0 : H.parent (newToOld v) with
            | some p0 => rw [hp0] at hp; cases hp
            | none =>
              have hm : newToOld v ∈ rootsOld := by simp [hrootsOld, List.mem_finRange, hp0]
              obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
              refine ⟨⟨j, hj⟩, ?_, ?_⟩
              · rw [hrTopoIdx]; exact hrTopo_s.1.mem_iff.mpr (List.mem_finRange _)
              · apply hnewToOld_inj; rw [hrootIdxToNew_new]; exact hjeq
        have hrootOrder'_topo : ∀ e : Fin D.M,
            let r1 := forest'.rootOf (leaf' (D.src e))
            let r2 := forest'.rootOf (leaf' (D.dst e))
            r1 ≠ r2 → rootOrder'.idxOf r1 < rootOrder'.idxOf r2 := by
          intro e r1 r2 hne
          have hro_eq : ∀ x : Fin D.N, newToOld (forest'.rootOf (leaf' x)) = H.toForest.rootOf (H.leaf x) := by
            intro x
            have hanc1 : H.toForest.IsAncestor (newToOld (forest'.rootOf (leaf' x))) (H.leaf x) := by
              rw [← hnew_leaf x, ← hanc'_iff]; exact forest'.isAncestor_rootOf _
            have hpar1 : H.parent (newToOld (forest'.rootOf (leaf' x))) = none := by
              have hp := forest'.parent_rootOf (leaf' x)
              rw [hforest'_par] at hp; dsimp only [par'] at hp
              cases hp0 : H.parent (newToOld (forest'.rootOf (leaf' x))) with
              | none => rfl
              | some _ => rw [hp0] at hp; cases hp
            have hd1 : H.depth (newToOld (forest'.rootOf (leaf' x))) = 0 := H.depth_root _ hpar1
            exact H.toForest.isAncestor_of_eq_depth hanc1 (H.toForest.isAncestor_rootOf _)
              (hd1.trans (H.toForest.depth_rootOf _).symm)
          have hm1 : H.toForest.rootOf (H.leaf (D.src e)) ∈ rootsOld := by
            have hp := H.toForest.parent_rootOf (H.leaf (D.src e))
            simp only [OrderedHierarchy.toForest_parent] at hp
            simp [hrootsOld, List.mem_finRange, hp]
          have hm2 : H.toForest.rootOf (H.leaf (D.dst e)) ∈ rootsOld := by
            have hp := H.toForest.parent_rootOf (H.leaf (D.dst e))
            simp only [OrderedHierarchy.toForest_parent] at hp
            simp [hrootsOld, List.mem_finRange, hp]
          obtain ⟨j1, hj1, hjeq1⟩ := List.mem_iff_getElem.mp hm1
          obtain ⟨j2, hj2, hjeq2⟩ := List.mem_iff_getElem.mp hm2
          have hr1_eq : r1 = rootIdxToNew ⟨j1, hj1⟩ := by
            apply hnewToOld_inj; rw [hrootIdxToNew_new, hro_eq, hjeq1]
          have hr2_eq : r2 = rootIdxToNew ⟨j2, hj2⟩ := by
            apply hnewToOld_inj; rw [hrootIdxToNew_new, hro_eq, hjeq2]
          have hj_ne : (⟨j1, hj1⟩ : Fin numRoots) ≠ ⟨j2, hj2⟩ := fun h => hne (by rw [hr1_eq, hr2_eq, h])
          have hadj : (⟨j2, hj2⟩ : Fin numRoots) ∈ rootG.adj ⟨j1, hj1⟩ := by
            dsimp only [rootG]; rw [hrq, hrq_s.2.1]
            refine ⟨e, ?_, ?_, hj_ne⟩
            · rw [sf.rootOfArr_eq, ← hjeq1, hri]; simpa using hri_s.1 j1 hj1
            · rw [sf.rootOfArr_eq, ← hjeq2, hri]; simpa using hri_s.1 j2 hj2
          have hlt_idx : rTopoIdx.idxOf ⟨j1, hj1⟩ < rTopoIdx.idxOf ⟨j2, hj2⟩ := by
            rw [hrTopoIdx]; exact hrTopo_s.2 ⟨j1, hj1⟩ ⟨j2, hj2⟩ hadj
          rw [hr1_eq, hr2_eq]
          dsimp only [rootOrder']
          have hidx_map : ∀ (l : List (Fin numRoots)) (a : Fin numRoots),
              (l.map rootIdxToNew).idxOf (rootIdxToNew a) = l.idxOf a := by
            intro l a
            induction l with
            | nil => simp
            | cons x tl iht =>
              simp only [List.map_cons, List.idxOf_cons]
              by_cases hxa : x = a
              · subst hxa; simp
              · have hne' : rootIdxToNew x ≠ rootIdxToNew a := fun h => hxa (hrootIdxToNew_inj h)
                simp [beq_false_of_ne hxa, beq_false_of_ne hne', iht]
          rw [hidx_map, hidx_map]; exact hlt_idx
        -- Light-arc acyclicity after equal-unit contraction!
        let lightRel (C : Fin K') (c1 c2 : Fin K') : Prop :=
          H.isInternal (newToOld C) = true ∧
          forest'.parent c1 = some C ∧ forest'.parent c2 = some C ∧ c1 ≠ c2 ∧
          ∃ e : Fin D.M, forest'.IsAncestor c1 (leaf' (D.src e)) ∧
            forest'.IsAncestor c2 (leaf' (D.dst e)) ∧ D.len e < nu' C
        have hlight_acyc : ∀ C : Fin K', ∀ c : Fin K', ¬ Relation.TransGen (lightRel C) c c := by
          intro C c hcyc
          -- Represent the nonempty cycle as a list of edges `(c_t, c_{t+1}, e_t)` with LCA `U_t` in `C`'s equal-unit component!
          have hstep_lca : ∀ a b : Fin K', lightRel C a b →
              ∃ e : Fin D.M, ∃ U : Fin H.K,
                eqTop U = newToOld C ∧ H.isInternal U = true ∧
                D.len e < H.height U ∧
                H.toForest.lca (H.leaf (D.src e)) (H.leaf (D.dst e)) = some U ∧
                H.toForest.IsAncestor (newToOld a) (H.leaf (D.src e)) ∧
                H.toForest.IsAncestor (newToOld b) (H.leaf (D.dst e)) := by
            rintro a b ⟨hCI, hpa, hpb, hab, e, hae, hbe, hlt⟩
            have hax : H.toForest.IsAncestor (newToOld a) (H.leaf (D.src e)) := by
              rw [← hnew_leaf]; exact (hanc'_iff a _).mp hae
            have hby : H.toForest.IsAncestor (newToOld b) (H.leaf (D.dst e)) := by
              rw [← hnew_leaf]; exact (hanc'_iff b _).mp hbe
            have hCx : H.toForest.IsAncestor (newToOld C) (H.leaf (D.src e)) :=
              (hanc'_iff C _).mp (forest'.isAncestor_trans (forest'.isAncestor_parent hpa) hae) |> (hnew_leaf _ ▸ ·)
            have hCy : H.toForest.IsAncestor (newToOld C) (H.leaf (D.dst e)) :=
              (hanc'_iff C _).mp (forest'.isAncestor_trans (forest'.isAncestor_parent hpb) hbe) |> (hnew_leaf _ ▸ ·)
            have hsame : H.toForest.sameComponent (H.leaf (D.src e)) (H.leaf (D.dst e)) :=
              (H.toForest.sameComponent_iff_exists_common _ _).mpr ⟨newToOld C, hCx, hCy⟩
            cases hlca : H.toForest.lca (H.leaf (D.src e)) (H.leaf (D.dst e)) with
            | none => exact absurd ((H.toForest.lca_eq_none_iff _ _).mp hlca) (not_not.mpr hsame)
            | some U =>
              have hCU : H.toForest.IsAncestor (newToOld C) U := H.toForest.lca_isAncestor_of_common hlca hCx hCy
              have hUx := (H.toForest.lca_is_common_ancestor hlca).1
              have hUy := (H.toForest.lca_is_common_ancestor hlca).2
              -- `U` is a strict ancestor of `newToOld a` (otherwise `newToOld a` would be ancestor of `newToOld b`, contradicting siblings!)
              have hU_lt_a : H.depth U < H.depth (newToOld a) := by
                by_contra hge; push Not at hge
                -- Both U and newToOld a are ancestors of leaf (D.src e) with depth (newToOld a) ≤ depth U,
                -- so newToOld a is ancestor of U, hence ancestor of leaf (D.dst e)!
                have haU : H.toForest.IsAncestor (newToOld a) U :=
                  ⟨by simp only [OrderedHierarchy.toForest_depth]; omega,
                   by rw [← hUx.2, H.toForest.ancestorAt_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega) hUx.1, hax.2]⟩
                have hay : H.toForest.IsAncestor (newToOld a) (H.leaf (D.dst e)) := H.toForest.isAncestor_trans haU hUy
                have ha_b : forest'.IsAncestor a (leaf' (D.dst e)) := (hanc'_iff a _).mpr (by rw [hnew_leaf]; exact hay)
                have hda : forest'.depth a = forest'.depth C + 1 := forest'.depth_parent a C hpa
                have hdb : forest'.depth b = forest'.depth C + 1 := forest'.depth_parent b C hpb
                exact hab (forest'.isAncestor_of_eq_depth ha_b hbe (hda.trans hdb.symm))
              -- Extract parent of `newToOld a`: `p_a` has `eqTop p_a = newToOld C` and `U` lies between `newToOld C` and `p_a`!
              rw [hforest'_par] at hpa; dsimp only [par'] at hpa
              cases hpa0 : H.parent (newToOld a) with
              | none => rw [hpa0] at hpa; cases hpa
              | some pa0 =>
                rw [hpa0] at hpa
                have hCeq : oldToNew (eqTop pa0) (heqTop_spec.2.2.1 pa0) = C := Option.some.inj hpa
                have hpa_eq : eqTop pa0 = newToOld C := by
                  have h := congrArg newToOld hCeq
                  rw [hnew_old (eqTop pa0) (heqTop_spec.2.2.1 pa0)] at h; exact h
                have hUpa : H.toForest.IsAncestor U pa0 := by
                  have hUa : H.toForest.IsAncestor U (newToOld a) :=
                    ⟨by simp only [OrderedHierarchy.toForest_depth]; omega,
                     by rw [← hax.2, H.toForest.ancestorAt_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega) hax.1, hUx.2]⟩
                  exact H.toForest.isAncestor_of_parent_ne hpa0 hUa (fun h => by subst h; omega)
                have hU_eqTop : eqTop U = newToOld C := by
                  have hwalk : ∀ (k : ℕ) (w : Fin H.K), H.toForest.IsAncestor (newToOld C) w →
                      eqTop w = newToOld C → H.depth w - H.depth U = k → H.toForest.IsAncestor U w →
                      eqTop U = newToOld C := by
                    intro k
                    induction k with
                    | zero =>
                      intro w _ hew hdk hUw
                      have hdeq : H.depth U = H.depth w := by
                        have h1 := hUw.1; simp only [OrderedHierarchy.toForest_depth] at h1; omega
                      have heq : U = w := by
                        have := hUw.2; change H.toForest.ancestorAt w (H.depth U) = U at this
                        rw [hdeq, H.toForest_ancestorAt_depth] at this; exact this.symm
                      rw [heq]; exact hew
                    | succ k ihk =>
                      intro w hCw hew hdk hUw
                      have hne : U ≠ w := fun h => by subst h; omega
                      have hwn : isSurv w = false := by
                        cases hs : isSurv w with
                        | false => rfl
                        | true =>
                          exfalso; have hwC : w = newToOld C := (heqTop_spec.1 w hs).symm.trans hew
                          have h1 := hUw.1; have h2 := hCU.1
                          rw [← hwC] at h2
                          have hdeq : H.depth U = H.depth w := le_antisymm h1 h2
                          have ha := hUw.2; simp only [OrderedHierarchy.toForest_depth] at ha
                          rw [hdeq, H.toForest_ancestorAt_depth] at ha; exact hne ha.symm
                      cases hpw : H.parent w with
                      | none => have := H.depth_root w hpw; omega
                      | some pw =>
                        have hepw : eqTop pw = newToOld C := (heqTop_spec.2.1 w pw hwn hpw).symm.trans hew
                        have hCpw : H.toForest.IsAncestor (newToOld C) pw := by
                          rw [← hepw]; exact heqTop_spec.2.2.2.1 pw
                        exact ihk pw hCpw hepw (by have := H.depth_child w pw hpw; omega)
                          (H.toForest.isAncestor_of_parent_ne hpw hUw hne)
                  exact hwalk (H.depth pa0 - H.depth U) pa0 (hpa_eq ▸ heqTop_spec.2.2.2.1 pa0) hpa_eq rfl hUpa
                have hUI : H.isInternal U = true := by
                  by_cases heq : U = newToOld C
                  · rw [heq]; exact hCI
                  · cases hI : H.isInternal U with
                    | true => rfl
                    | false =>
                      exfalso; have := heqTop_spec.2.2.2.2.2.1 U hI; rw [hU_eqTop] at this; exact heq this.symm
                have hnu_U : nuOrig U = nu' C := by
                  have h1 := (heqTop_spec.2.2.2.2.1 U hUI).2
                  rw [hU_eqTop] at h1
                  dsimp only [nu']; simp only [hCI, ↓reduceIte]; exact h1.symm
                have hlt_H : D.len e < H.height U := lt_of_lt_of_le (hnu_U ▸ hlt) (hnu_bounds U hUI).2.2.2.2
                exact ⟨e, U, hU_eqTop, hUI, hlt_H, hlca, hax, hby⟩
          -- Convert TransGen cycle into a nonempty list of triples `(a, b, U, e)` and pick minimum-depth `U*`!
          have hcyc_list : ∀ a b : Fin K', Relation.TransGen (lightRel C) a b →
              ∃ es : List (Fin K' × Fin K' × Fin H.K × Fin D.M),
                es ≠ [] ∧
                (∀ t ∈ es, lightRel C t.1 t.2.1 ∧ eqTop t.2.2.1 = newToOld C ∧
                  H.isInternal t.2.2.1 = true ∧ D.len t.2.2.2 < H.height t.2.2.1 ∧
                  H.toForest.lca (H.leaf (D.src t.2.2.2)) (H.leaf (D.dst t.2.2.2)) = some t.2.2.1 ∧
                  H.toForest.IsAncestor (newToOld t.1) (H.leaf (D.src t.2.2.2)) ∧
                  H.toForest.IsAncestor (newToOld t.2.1) (H.leaf (D.dst t.2.2.2))) ∧
                (∀ (h : es ≠ []), (es.head h).1 = a ∧ (es.getLast h).2.1 = b) ∧
                (∀ (i : ℕ) (hi : i + 1 < es.length), es[i].2.1 = es[i + 1].1) := by
            intro a b hr
            induction hr with
            | @single b' hab =>
              obtain ⟨e, U, hUeq, hUI, hlt, hlca, hax, hby⟩ := hstep_lca a b' hab
              refine ⟨[(a, b', U, e)], by simp, ?_, by simp, fun i hi => by simp at hi⟩
              intro t ht; simp at ht; subst ht; exact ⟨hab, hUeq, hUI, hlt, hlca, hax, hby⟩
            | @tail mid b' _ hbc ih =>
              obtain ⟨es, hne, hall, hends, hchain⟩ := ih
              obtain ⟨e, U, hUeq, hUI, hlt, hlca, hax, hby⟩ := hstep_lca mid b' hbc
              refine ⟨es ++ [(mid, b', U, e)], by simp, ?_, ?_, ?_⟩
              · intro t ht
                rcases List.mem_append.mp ht with h1 | h2
                · exact hall t h1
                · simp at h2; subst h2; exact ⟨hbc, hUeq, hUI, hlt, hlca, hax, hby⟩
              · intro _
                constructor
                · rw [List.head_append_of_ne_nil hne]; exact (hends hne).1
                · simp
              · intro i hi
                simp only [List.length_append, List.length_singleton] at hi
                by_cases hlt_i : i + 1 < es.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt_i]
                  exact hchain i hlt_i
                · have h1 : (es ++ [(mid, b', U, e)])[i] = es.getLast hne := by
                    rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
                  have h2 : (es ++ [(mid, b', U, e)])[i + 1] = (mid, b', U, e) := by
                    rw [List.getElem_append_right (by omega)]
                    have : i + 1 - es.length = 0 := by omega
                    simp [this]
                  rw [h1, h2]; exact (hends hne).2
          obtain ⟨es, hne, hall, hends, hchain⟩ := hcyc_list c c hcyc
          have hfin_ne : (es.map fun t => t.2.2.1).toFinset.Nonempty := by
            cases es with
            | nil => exact absurd rfl hne
            | cons t _ => exact ⟨t.2.2.1, by simp⟩
          obtain ⟨Ustar, hUstar_m, hUstar_min⟩ :=
            (es.map fun t => t.2.2.1).toFinset.exists_min_image H.depth hfin_ne
          rw [List.mem_toFinset, List.mem_map] at hUstar_m
          obtain ⟨tstar, htstar_m, htstar_eq⟩ := hUstar_m
          obtain ⟨istar, histar, histar_eq⟩ := List.mem_iff_getElem.mp htstar_m
          have hUstar_I : H.isInternal Ustar = true := htstar_eq ▸ (hall tstar htstar_m).2.2.1
          have hUstar_eqTop : eqTop Ustar = newToOld C := htstar_eq ▸ (hall tstar htstar_m).2.1
          have hUstar_nu : nuOrig Ustar = nu' C := by
            have hCI := (hall tstar htstar_m).1.1
            have h1 := (heqTop_spec.2.2.2.2.1 Ustar hUstar_I).2
            rw [hUstar_eqTop] at h1
            dsimp only [nu']; simp only [hCI, ↓reduceIte]; exact h1.symm
          have hUstar_lt_child : ∀ t ∈ es, H.depth t.2.2.1 < H.depth (newToOld t.1) ∧
              H.depth t.2.2.1 < H.depth (newToOld t.2.1) := by
            intro t ht
            have hts := hall t ht
            have hUx := (H.toForest.lca_is_common_ancestor hts.2.2.2.2.1).1
            have hUy := (H.toForest.lca_is_common_ancestor hts.2.2.2.2.1).2
            have h1 : H.depth t.2.2.1 < H.depth (newToOld t.1) := by
              by_contra hge; push Not at hge
              have haU : H.toForest.IsAncestor (newToOld t.1) t.2.2.1 :=
                ⟨by simp only [OrderedHierarchy.toForest_depth]; omega,
                 by rw [← hUx.2, H.toForest.ancestorAt_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega) hUx.1, hts.2.2.2.2.2.1.2]⟩
              have hay := H.toForest.isAncestor_trans haU hUy
              have ha_b : forest'.IsAncestor t.1 (leaf' (D.dst t.2.2.2)) :=
                (hanc'_iff t.1 _).mpr (by rw [hnew_leaf]; exact hay)
              have hda := forest'.depth_parent t.1 C hts.1.2.1
              have hdb := forest'.depth_parent t.2.1 C hts.1.2.2.1
              have hbe : forest'.IsAncestor t.2.1 (leaf' (D.dst t.2.2.2)) :=
                (hanc'_iff t.2.1 _).mpr (by rw [hnew_leaf]; exact hts.2.2.2.2.2.2)
              exact hts.1.2.2.2.1 (forest'.isAncestor_of_eq_depth ha_b hbe (hda.trans hdb.symm))
            have h2 : H.depth t.2.2.1 < H.depth (newToOld t.2.1) := by
              by_contra hge; push Not at hge
              have hbU : H.toForest.IsAncestor (newToOld t.2.1) t.2.2.1 :=
                ⟨by simp only [OrderedHierarchy.toForest_depth]; omega,
                 by rw [← hUy.2, H.toForest.ancestorAt_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega) hUy.1, hts.2.2.2.2.2.2.2]⟩
              have hbx := H.toForest.isAncestor_trans hbU hUx
              have hb_a : forest'.IsAncestor t.2.1 (leaf' (D.src t.2.2.2)) :=
                (hanc'_iff t.2.1 _).mpr (by rw [hnew_leaf]; exact hbx)
              have hda := forest'.depth_parent t.1 C hts.1.2.1
              have hdb := forest'.depth_parent t.2.1 C hts.1.2.2.1
              have hae : forest'.IsAncestor t.1 (leaf' (D.src t.2.2.2)) :=
                (hanc'_iff t.1 _).mpr (by rw [hnew_leaf]; exact hts.2.2.2.2.2.1)
              exact hts.1.2.2.2.1 (forest'.isAncestor_of_eq_depth hae hb_a (hda.trans hdb.symm))
            exact ⟨h1, h2⟩
          -- For every `t ∈ es`, if `Ustar` is ancestor of `newToOld t.1` then `Ustar` is strict ancestor of `newToOld t.2.1`
          have hstep_below : ∀ t ∈ es,
              H.toForest.IsAncestor Ustar (newToOld t.1) →
              H.toForest.IsAncestor Ustar (newToOld t.2.1) := by
            intro t ht h1
            have hts := hall t ht
            have hUx := (H.toForest.lca_is_common_ancestor hts.2.2.2.2.1).1
            have hUy := (H.toForest.lca_is_common_ancestor hts.2.2.2.2.1).2
            have hmin : H.depth Ustar ≤ H.depth t.2.2.1 :=
              hUstar_min t.2.2.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))
            have hUstar_x := H.toForest.isAncestor_trans h1 hts.2.2.2.2.2.1
            have hUstar_Ut : H.toForest.IsAncestor Ustar t.2.2.1 :=
              ⟨hmin, by
                have h1 := hUx.2; simp only [OrderedHierarchy.toForest_depth] at h1 ⊢
                have h2 := hUstar_x.2; simp only [OrderedHierarchy.toForest_depth] at h2
                rw [← h1, H.toForest.ancestorAt_ancestorAt hmin hUx.1, h2]⟩
            have hUstar_y := H.toForest.isAncestor_trans hUstar_Ut hUy
            have hlt_y := (hUstar_lt_child t ht).2
            exact ⟨by simp only [OrderedHierarchy.toForest_depth]; omega,
              by
                rw [← hts.2.2.2.2.2.2.2,
                  H.toForest.ancestorAt_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega) hts.2.2.2.2.2.2.1,
                  hUstar_y.2]⟩
          -- Start at `istar`: `Ustar = es[istar].2.2.1` is ancestor of `newToOld es[istar].1` AND `newToOld es[istar].2.1`!
          have hcyc_next : ∀ (i : ℕ) (hi : i < es.length),
              es[i].2.1 = (es[(i + 1) % es.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).1 := by
            intro i hi
            by_cases hlast : i + 1 < es.length
            · have hget : es[(i + 1) % es.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) = es[i + 1]'hlast := by
                congr 1; exact Nat.mod_eq_of_lt hlast
              rw [hget]; exact hchain i hlast
            · have heq : i + 1 = es.length := by omega
              have hget : es[(i + 1) % es.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) =
                  es[0]'(List.length_pos_of_ne_nil hne) := by
                congr 1; rw [heq, Nat.mod_self]
              have h1 : es[i] = es.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
              have h2 : es[0]'(List.length_pos_of_ne_nil hne) = es.head hne := (List.head_eq_getElem hne).symm
              rw [hget, h1, h2, (hends hne).2, (hends hne).1]
          have hstar_anc : H.toForest.IsAncestor Ustar (newToOld (es[istar]'histar).1) := by
            have hts := hall tstar htstar_m
            have hUx := (H.toForest.lca_is_common_ancestor hts.2.2.2.2.1).1
            have hlt1 := (hUstar_lt_child tstar htstar_m).1
            rw [histar_eq, ← htstar_eq]
            exact ⟨by simp only [OrderedHierarchy.toForest_depth]; omega,
              by
                rw [← hts.2.2.2.2.2.1.2,
                  H.toForest.ancestorAt_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega) hts.2.2.2.2.2.1.1,
                  hUx.2]⟩
          -- By induction on `k`, `Ustar` is ancestor of `newToOld es[(istar + k) % es.length].1` AND
          -- `childRank Ustar` is monotone along the cycle and strictly increases at `k = 0`!
          let projU : Fin K' → Fin H.K := fun v => H.toForest.ancestorAt (newToOld v) (H.depth Ustar + 1)
          have hstep_rank : ∀ (i : ℕ) (hi : i < es.length),
              H.toForest.IsAncestor Ustar (newToOld es[i].1) →
              H.toForest.IsAncestor Ustar (newToOld es[i].2.1) ∧
              H.childRank Ustar (projU es[i].1) ≤ H.childRank Ustar (projU es[i].2.1) ∧
              (i = istar → H.childRank Ustar (projU es[i].1) < H.childRank Ustar (projU es[i].2.1)) := by
            intro i hi hanc1
            set t := es[i]'hi
            have ht_m : t ∈ es := List.getElem_mem hi
            have hts := hall t ht_m
            have hanc2 : H.toForest.IsAncestor Ustar (newToOld t.2.1) := hstep_below t ht_m hanc1
            have hmin : H.depth Ustar ≤ H.depth t.2.2.1 :=
              hUstar_min t.2.2.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht_m, rfl⟩))
            have hlt1 := (hUstar_lt_child t ht_m).1
            have hlt2 := (hUstar_lt_child t ht_m).2
            have hd1 : H.depth Ustar + 1 ≤ H.depth (newToOld t.1) := by omega
            have hd2 : H.depth Ustar + 1 ≤ H.depth (newToOld t.2.1) := by omega
            have hpar_of : ∀ (v : Fin K'), H.toForest.IsAncestor Ustar (newToOld v) →
                H.depth Ustar + 1 ≤ H.depth (newToOld v) →
                H.parent (projU v) = some Ustar ∧ H.toForest.IsAncestor (projU v) (newToOld v) := by
              intro v hUv hdv
              have hd_p : H.depth (projU v) = H.depth Ustar + 1 := H.toForest.depth_ancestorAt hdv
              refine ⟨?_, H.toForest.isAncestor_ancestorAt hdv⟩
              cases hp : H.parent (projU v) with
              | none => have := H.depth_root _ hp; omega
              | some p =>
                have hdp : H.depth p = H.depth Ustar := by have := H.depth_child _ p hp; omega
                have hpeq : p = Ustar := by
                  have h1 := H.toForest.ancestorAt_parent hp (le_refl (H.depth p))
                  rw [H.toForest_ancestorAt_depth] at h1
                  have h2 := hUv.2; simp only [OrderedHierarchy.toForest_depth] at h2
                  rw [← h1, hdp, H.toForest.ancestorAt_ancestorAt (by omega) (by simp only [OrderedHierarchy.toForest_depth]; omega), h2]
                rw [hpeq]
            obtain ⟨hp1, hpa1⟩ := hpar_of t.1 hanc1 hd1
            obtain ⟨hp2, hpa2⟩ := hpar_of t.2.1 hanc2 hd2
            have hlt_e : D.len t.2.2.2 < H.height Ustar := by
              have hUx := (H.toForest.lca_is_common_ancestor hts.2.2.2.2.1).1
              have hUstar_x := H.toForest.isAncestor_trans hanc1 hts.2.2.2.2.2.1
              have hUstar_Ut : H.toForest.IsAncestor Ustar t.2.2.1 :=
                ⟨hmin, by
                  have h1 := hUx.2; simp only [OrderedHierarchy.toForest_depth] at h1 ⊢
                  have h2 := hUstar_x.2; simp only [OrderedHierarchy.toForest_depth] at h2
                  rw [← h1, H.toForest.ancestorAt_ancestorAt hmin hUx.1, h2]⟩
              have hHle : H.height t.2.2.1 ≤ H.height Ustar := H.height_le_of_isAnc hts.2.2.1 hUstar_Ut
              linarith [hts.2.2.2.1]
            refine ⟨hanc2, ?_, ?_⟩
            · by_cases hpeq : projU t.1 = projU t.2.1
              · rw [hpeq]
              · exact le_of_lt (H.light_acyclic Ustar (projU t.1) (projU t.2.1) t.2.2.2 hUstar_I hp1 hp2 hpeq
                  (H.isAnc_of_forest (H.toForest.isAncestor_trans hpa1 hts.2.2.2.2.2.1))
                  (H.isAnc_of_forest (H.toForest.isAncestor_trans hpa2 hts.2.2.2.2.2.2)) hlt_e)
            · intro hist
              have hpeq_ne : projU t.1 ≠ projU t.2.1 := by
                intro hpeq
                have hpx := H.toForest.isAncestor_trans hpa1 hts.2.2.2.2.2.1
                have hpy := H.toForest.isAncestor_trans (hpeq ▸ hpa2) hts.2.2.2.2.2.2
                have hle_d := H.toForest.lca_greatest_depth hts.2.2.2.2.1 (projU t.1) hpx hpy
                have hUt_eq : t.2.2.1 = Ustar := by
                  have ht_eq : t = es[istar]'histar := by dsimp only [t]; congr 1
                  rw [ht_eq, histar_eq]; exact htstar_eq
                have hd_p : H.depth (projU t.1) = H.depth Ustar + 1 := H.toForest.depth_ancestorAt hd1
                rw [hUt_eq] at hle_d; simp only [OrderedHierarchy.toForest_depth] at hle_d; omega
              exact H.light_acyclic Ustar (projU t.1) (projU t.2.1) t.2.2.2 hUstar_I hp1 hp2 hpeq_ne
                (H.isAnc_of_forest (H.toForest.isAncestor_trans hpa1 hts.2.2.2.2.2.1))
                (H.isAnc_of_forest (H.toForest.isAncestor_trans hpa2 hts.2.2.2.2.2.2)) hlt_e
          -- Walk around the cycle for `k = 1, ..., es.length` starting at `istar`!
          have hpos_len : 0 < es.length := List.length_pos_of_ne_nil hne
          have hwalk_rank : ∀ k : ℕ, 1 ≤ k →
              let j := (istar + k) % es.length
              H.toForest.IsAncestor Ustar (newToOld (es[j]'(Nat.mod_lt _ hpos_len)).1) ∧
              H.childRank Ustar (projU (es[istar]'histar).1) <
                H.childRank Ustar (projU (es[j]'(Nat.mod_lt _ hpos_len)).1) := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base =>
              have h0 := hstep_rank istar histar hstar_anc
              have hnxt := hcyc_next istar histar
              rw [hnxt] at h0
              exact ⟨h0.1, h0.2.2 rfl⟩
            | succ k hk ih =>
              set j := (istar + k) % es.length
              have hj : j < es.length := Nat.mod_lt _ hpos_len
              have hs := hstep_rank j hj ih.1
              have hnxt := hcyc_next j hj
              have hmod : (j + 1) % es.length = (istar + (k + 1)) % es.length := by
                dsimp only [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
              rw [hnxt] at hs
              have hrew : es[(j + 1) % es.length]'(Nat.mod_lt _ hpos_len) =
                  es[(istar + (k + 1)) % es.length]'(Nat.mod_lt _ hpos_len) := by congr 1
              rw [hrew] at hs
              exact ⟨hs.1, lt_of_lt_of_le ih.2 hs.2.1⟩
          have hfinal := hwalk_rank es.length (by omega)
          dsimp only at hfinal
          have hmod_end : (istar + es.length) % es.length = istar := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt histar]
          have hrew : es[(istar + es.length) % es.length]'(Nat.mod_lt _ hpos_len) = es[istar]'histar := by
            congr 1
          rw [hrew] at hfinal
          exact lt_irrefl _ hfinal.2
        -- Assemble `NormalizedHierarchy D`!
        refine ⟨({
          K := K'
          K_le := hK'_le
          forest := forest'
          leaf := leaf'
          leaf_inj := hleaf'_inj
          leaf_is_leaf := fun x u hp => by
            rw [hforest'_par] at hp; dsimp only [par'] at hp
            cases hp0 : H.parent (newToOld u) with
            | none => rw [hp0] at hp; cases hp
            | some p0 =>
              rw [hp0] at hp
              have h1 := congrArg newToOld (Option.some.inj hp)
              rw [hnew_old (eqTop p0) (heqTop_spec.2.2.1 p0), hnew_leaf] at h1
              have hI := (heqTop_spec.2.2.2.2.1 p0 (H.isInternal_of_parent hp0)).1
              rw [h1, H.leaf_not_internal x] at hI; exact Bool.noConfusion hI
          isInternal := fun v => H.isInternal (newToOld v)
          isInternal_iff := hisInt'_iff
          internal_deg_ge_two := hdeg2'
          nu := nu'
          nu_pos := hnu'_pos
          S := S'
          S_nonneg := fun v => by
            dsimp only [S']; rw [hS_eq]
            exact Finset.sum_nonneg fun w _ => by
              rw [hwLoc_eq]; split_ifs with hI
              · exact add_nonneg (le_of_lt (H.height_pos w hI))
                  (List.sum_nonneg fun x hx => by obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hx; exact lk.weight_nonneg)
              · exact le_refl 0
          S_leaf := fun x => by
            dsimp only [S']; rw [hnew_leaf, hS_eq]
            apply Finset.sum_eq_zero; intro w hw
            obtain ⟨hanc, hwI⟩ := (Finset.mem_filter.mp hw).2
            exfalso
            by_cases heq : w = H.leaf x
            · rw [heq, H.leaf_not_internal] at hwI; exact Bool.noConfusion hwI
            · have hlt : H.depth (H.leaf x) < H.depth w := by
                have hle := hanc.1; simp only [OrderedHierarchy.toForest_depth] at hle
                rcases lt_or_eq_of_le hle with h | h
                · exact h
                · exfalso; apply heq
                  have ha := hanc.2; simp only [OrderedHierarchy.toForest_depth] at ha
                  rw [h, H.toForest_ancestorAt_depth] at ha; exact ha
              set c := H.toForest.ancestorAt w (H.depth (H.leaf x) + 1)
              have hdc : H.depth c = H.depth (H.leaf x) + 1 := H.toForest.depth_ancestorAt (by simp only [OrderedHierarchy.toForest_depth]; omega)
              cases hpc : H.parent c with
              | none => have := H.depth_root c hpc; omega
              | some p' =>
                have hdp' : H.depth p' = H.depth (H.leaf x) := by have := H.depth_child c p' hpc; omega
                have hp'eq : p' = H.leaf x := by
                  have h2 := H.toForest.ancestorAt_parent hpc (le_refl (H.depth p'))
                  rw [H.toForest_ancestorAt_depth] at h2
                  have ha := hanc.2; simp only [OrderedHierarchy.toForest_depth] at ha
                  rw [← h2, hdp', H.toForest.ancestorAt_ancestorAt (by omega) (by simp only [OrderedHierarchy.toForest_depth]; omega), ha]
                rw [hp'eq] at hpc; exact H.leaf_is_leaf x c hpc
          S_ge_nu := fun v hv => by
            dsimp only [S', nu']; simp only [hv, ↓reduceIte]
            have h1 := (hnu_bounds (newToOld v) hv).2.2.2.2
            rw [hS_eq]
            have hmem : newToOld v ∈ Finset.univ.filter (fun w : Fin H.K =>
                H.toForest.IsAncestor (newToOld v) w ∧ H.isInternal w = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.toForest.isAncestor_refl _, hv⟩
            have hnn : ∀ w, 0 ≤ wLoc w := fun w => by
              rw [hwLoc_eq]; split_ifs with hI
              · exact add_nonneg (le_of_lt (H.height_pos w hI))
                  (List.sum_nonneg fun x hx => by obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hx; exact lk.weight_nonneg)
              · exact le_refl 0
            have hle1 := Finset.single_le_sum (fun w _ => hnn w) hmem
            have hle2 : H.height (newToOld v) ≤ wLoc (newToOld v) := by
              rw [hwLoc_eq]; simp only [hv, ↓reduceIte]
              have : 0 ≤ ((sf.treeLinks (newToOld v)).map (·.weight)).sum :=
                List.sum_nonneg fun x hx => by obtain ⟨lk, _, rfl⟩ := List.mem_map.mp hx; exact lk.weight_nonneg
              linarith
            linarith
          parent_nu_ge_two_mul := fun v p hv hp => (hparent_doub v p hv hp).1
          dyadic_or_small_mass := fun v p hv hp => (hparent_doub v p hv hp).2
          c0 := H.c0
          c0_ge_one := H.c0_ge_one
          sum_S_div_nu_le := hsum_mass
          F := sf.F
          fWeight := sf.fWeight
          fWeight_nonneg := sf.fWeight_nonneg
          fWeight_root := sf.fWeight_root
          fWeight_certified := sf.fWeight_certified
          fSubtree_spec := by
            intro v
            obtain ⟨r, hr1, hr2, hr3, hr4⟩ := sf.fSubtree_spec (newToOld v)
            refine ⟨r, (hanc'_iff v (leaf' r)).mpr (by rw [hnew_leaf]; exact hr1),
              fun x hx => hr2 x (by have := (hanc'_iff v (leaf' x)).mp hx; rwa [hnew_leaf] at this),
              fun x p hx hne hp => (hanc'_iff v (leaf' p)).mpr (by
                rw [hnew_leaf]; exact hr3 x p (by have := (hanc'_iff v (leaf' x)).mp hx; rwa [hnew_leaf] at this) hne hp),
              ?_⟩
            have hfilt_eq : Finset.univ.filter (fun x : Fin D.N => forest'.IsAncestor v (leaf' x) ∧ x ≠ r) =
                Finset.univ.filter (fun x : Fin D.N => H.toForest.IsAncestor (newToOld v) (H.leaf x) ∧ x ≠ r) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hanc'_iff, hnew_leaf]
            rw [hfilt_eq]
            refine hr4.trans ?_
            dsimp only [S']; rw [hS_eq]
            apply Finset.sum_le_sum; intro w hw
            have hwI := (Finset.mem_filter.mp hw).2.2
            rw [hwLoc_eq]; simp only [hwI, ↓reduceIte]
            linarith [H.height_pos w hwI]
          phys_diam_le := by
            intro v x y hx hy
            obtain ⟨r, hr1, hr2, hr3, hr4⟩ := sf.fSubtree_spec (newToOld v)
            set Sv := Finset.univ.filter (fun z : Fin D.N => H.toForest.IsAncestor (newToOld v) (H.leaf z))
            have hxS : x ∈ Sv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (hanc'_iff v (leaf' x)).mp hx; rwa [hnew_leaf] at this⟩
            have hyS : y ∈ Sv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (hanc'_iff v (leaf' y)).mp hy; rwa [hnew_leaf] at this⟩
            have hdist := phys_dist_le_subtree_weight sf.F sf.fWeight sf.fWeight_nonneg sf.fWeight_certified
              Sv r (fun z hz => hr2 z (Finset.mem_filter.mp hz).2)
              (fun z hz hne p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr3 z p (Finset.mem_filter.mp hz).2 hne hp⟩)
              hxS hyS
            refine hdist.trans (WithTop.coe_le_coe.mpr ?_)
            have herase : Sv.erase r =
                Finset.univ.filter (fun z : Fin D.N => H.toForest.IsAncestor (newToOld v) (H.leaf z) ∧ z ≠ r) := by
              ext z; simp only [Sv, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            rw [herase]
            refine hr4.trans ?_
            dsimp only [S']; rw [hS_eq]
            apply Finset.sum_le_sum; intro w hw
            have hwI := (Finset.mem_filter.mp hw).2.2
            rw [hwLoc_eq]; simp only [hwI, ↓reduceIte]
            linarith [H.height_pos w hwI]
          rootOrder := rootOrder'
          rootOrder_nodup := hrootOrder'_nd
          rootOrder_mem := hrootOrder'_mem
          rootOrder_topo := hrootOrder'_topo
          childRank := fun C => evalDagRank (lightRel C)
          light_acyclic := fun C c1 c2 e hCI hp1 hp2 hne ha1 ha2 hlt =>
            evalDagRank_lt_of_rel (hlight_acyc C) ⟨hCI, hp1, hp2, hne, e, ha1, ha2, hlt⟩ } : NormalizedHierarchy D), ?_⟩
        refine ⟨{ oldNode := newToOld
                  leaf_eq := hnew_leaf
                  ancestor_iff := hanc'_iff
                  internal_eq := fun _ => rfl
                  nu_le_height := ?_
                  root_survives := ?_ }⟩
        · intro v hv
          change nu' v ≤ H.height (newToOld v)
          dsimp only [nu']
          change H.isInternal (newToOld v) = true at hv
          simp only [hv, ↓reduceIte]
          exact (hnu_bounds (newToOld v) hv).2.2.2.2
        · intro r hr
          have hs : isSurv r = true := (hisSurv_spec r).mpr (Or.inr (Or.inl hr))
          refine ⟨oldToNew r hs, hnew_old r hs, ?_⟩
          change par' (oldToNew r hs) = none
          dsimp only [par']
          rw [hnew_old r hs,hr])

/-- Mathematical reference using the same stages at their canonical values. -/
private noncomputable def referenceNormalizationStages {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) : NormalizationStages H hex :=by
  let sf:=(selectSpanningForest H hex).val
  let revDepthOrd:=(reverseComp sf.depthOrd).val
  let wS:=(computeMasses H sf.ch sf.treeLinks revDepthOrd).val
  let isNorm:=(computeNormLinks H wS.2).val
  let cr:=(computeCompRoot H isNorm sf.depthOrd).val
  let cm:=(computeCompMinH H sf.ch isNorm revDepthOrd).val
  let utn:=(assignUnits H isNorm cr cm sf.depthOrd).val
  let eqData:=(computeEqTop H isNorm utn.2.1 sf.depthOrd).val
  let survList:=(List.finRange H.K).filter (fun u=>eqData.1 u)
  let oldToNewNat:=(buildLocalIdxGo (fun _ : Fin H.K=>0) 0 survList).val
  let rootsOld:=(List.finRange H.K).filter (fun u=>decide (H.parent u=none))
  let rootToIdx:=(buildLocalIdxGo (fun _ : Fin H.K=>0) 0 rootsOld).val
  let rqAdj:=(buildRootQuotDigraph D rootsOld.length (fun x=>rootToIdx (sf.rootOfArr (H.leaf x)))).val
  have rqBound : (∑x : Fin rootsOld.length,(rqAdj x).length)≤D.M :=
    (buildRootQuotDigraph_spec D rootsOld.length (fun x=>rootToIdx (sf.rootOfArr (H.leaf x)))).1
  exact {
    sf:=sf
    hsf:=rfl
    revDepthOrd:=revDepthOrd
    hrev:=rfl
    wS:=wS
    hwS:=rfl
    isNorm:=isNorm
    hisNorm:=rfl
    cr:=cr
    hcr:=rfl
    cm:=cm
    hcm:=rfl
    utn:=utn
    hutn:=rfl
    eqData:=eqData
    heqData:=rfl
    survList:=survList
    hsurvList:=rfl
    survivingArray:=(copyWordListToArray survList #[]).val
    hsurvivingArray:=rfl
    oldToNewNat:=oldToNewNat
    hon:=rfl
    rootsOld:=rootsOld
    hrootsOld:=rfl
    rootsArray:=(copyWordListToArray rootsOld #[]).val
    hrootsArray:=rfl
    rootToIdx:=rootToIdx
    hri:=rfl
    rqAdj:=rqAdj
    hrq:=rfl
    rqBound:=rqBound
    topology:=(topoSort ⟨rootsOld.length,D.M,rqAdj,rqBound⟩).val
    htopology:=rfl
  }

private noncomputable def assembleNormalizedHierarchyWithEmbedding {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (hK0 : H.K≠0) :
    {NH : NormalizedHierarchy D // Nonempty (NormalizationEmbedding H NH)} :=
  assembleNormalizedHierarchyWithEmbeddingFromStages H hex hK0 (referenceNormalizationStages H hex)

private noncomputable def assembleNormalizedHierarchy {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (hK0 : H.K ≠ 0) : NormalizedHierarchy D :=
  (assembleNormalizedHierarchyWithEmbedding H hex hK0).val

/-- **Lemma 4.3 (`lem:mass`)**: Normalize an `OrderedHierarchy D` (with exact root ancestor
condition `hex : H.IsExactAnc`) into a `NormalizedHierarchy D` in `O(c0 * N + M + links.length)` ops. -/
noncomputable def normalizeHierarchy {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) : Comp (NormalizedHierarchy D) :=
  if hK0 : H.K = 0 then
    have hN0 : D.N = 0 := by
      by_contra hne
      have hpos : 0 < D.N := Nat.pos_of_ne_zero hne
      have := (H.leaf ⟨0, hpos⟩).isLt; omega
    Comp.pure
      { K := 0
        K_le := Nat.zero_le _
        forest := ⟨fun u => Fin.elim0 (hK0 ▸ u), fun u => Fin.elim0 (hK0 ▸ u),
          fun u => Fin.elim0 (hK0 ▸ u), fun u => Fin.elim0 (hK0 ▸ u)⟩
        leaf := fun x => Fin.elim0 (hN0 ▸ x)
        leaf_inj := fun x => Fin.elim0 (hN0 ▸ x)
        leaf_is_leaf := fun x => Fin.elim0 (hN0 ▸ x)
        isInternal := fun u => Fin.elim0 (hK0 ▸ u)
        isInternal_iff := fun u => Fin.elim0 (hK0 ▸ u)
        internal_deg_ge_two := fun u => Fin.elim0 (hK0 ▸ u)
        nu := fun u => Fin.elim0 (hK0 ▸ u)
        nu_pos := fun u => Fin.elim0 (hK0 ▸ u)
        S := fun u => Fin.elim0 (hK0 ▸ u)
        S_nonneg := fun u => Fin.elim0 (hK0 ▸ u)
        S_leaf := fun x => Fin.elim0 (hN0 ▸ x)
        S_ge_nu := fun u => Fin.elim0 (hK0 ▸ u)
        parent_nu_ge_two_mul := fun u => Fin.elim0 (hK0 ▸ u)
        dyadic_or_small_mass := fun u => Fin.elim0 (hK0 ▸ u)
        c0 := H.c0
        c0_ge_one := H.c0_ge_one
        sum_S_div_nu_le := by
          rw [Finset.sum_eq_zero (fun u _ => Fin.elim0 u)]
          have := H.c0_ge_one; positivity
        F := ⟨fun x => Fin.elim0 (hN0 ▸ x), fun x => Fin.elim0 (hN0 ▸ x),
          fun x => Fin.elim0 (hN0 ▸ x), fun x => Fin.elim0 (hN0 ▸ x)⟩
        fWeight := fun x => Fin.elim0 (hN0 ▸ x)
        fWeight_nonneg := fun x => Fin.elim0 (hN0 ▸ x)
        fWeight_root := fun x => Fin.elim0 (hN0 ▸ x)
        fWeight_certified := fun x => Fin.elim0 (hN0 ▸ x)
        fSubtree_spec := fun u => Fin.elim0 (hK0 ▸ u)
        phys_diam_le := fun u => Fin.elim0 (hK0 ▸ u)
        rootOrder := []
        rootOrder_nodup := List.nodup_nil
        rootOrder_mem := fun u => Fin.elim0 (hK0 ▸ u)
        rootOrder_topo := fun e => Fin.elim0 (hN0 ▸ D.src e)
        childRank := fun u => Fin.elim0 (hK0 ▸ u)
        light_acyclic := fun C => Fin.elim0 (hK0 ▸ C) }
  else
    compBindWith (selectSpanningForest H hex) fun sf hsf =>
    compBindWith (reverseComp sf.depthOrd) fun revDepthOrd hrev =>
    compBindWith (computeMasses H sf.ch sf.treeLinks revDepthOrd) fun wS hwS =>
    compBindWith (computeNormLinks H wS.2) fun isNorm hisNorm =>
    compBindWith (computeCompRoot H isNorm sf.depthOrd) fun cr hcr =>
    compBindWith (computeCompMinH H sf.ch isNorm revDepthOrd) fun cm hcm =>
    compBindWith (assignUnits H isNorm cr cm sf.depthOrd) fun utn hutn =>
    compBindWith (computeEqTop H isNorm utn.2.1 sf.depthOrd) fun eqData heqData =>
    compBindWith (Comp.emitN .arrayRead H.K ((List.finRange H.K).filter (fun u=>eqData.1 u))) fun survList hsurvList =>
    compBindWith (copyWordListToArray survList #[]) fun survivingArray hsurvivingArray =>
    compBindWith (buildLocalIdxGo (fun _ : Fin H.K=>0) 0 survList) fun oldToNewNat hon =>
    compBindWith (Comp.emitN .arrayRead H.K ((List.finRange H.K).filter (fun u=>decide (H.parent u=none)))) fun rootsOld hrootsOld =>
    compBindWith (copyWordListToArray rootsOld #[]) fun rootsArray hrootsArray =>
    compBindWith (buildLocalIdxGo (fun _ : Fin H.K=>0) 0 rootsOld) fun rootToIdx hri =>
    compBindWith (buildRootQuotDigraph D rootsOld.length (fun x=>rootToIdx (sf.rootOfArr (H.leaf x)))) fun rqAdj hrq =>
    have rqBound : (∑x : Fin rootsOld.length,(rqAdj x).length)≤D.M :=by
      rw [hrq]
      exact (buildRootQuotDigraph_spec D rootsOld.length (fun x=>rootToIdx (sf.rootOfArr (H.leaf x)))).1
    compBindWith (topoSort ⟨rootsOld.length,D.M,rqAdj,rqBound⟩) fun topology htopology =>
    let stages : NormalizationStages H hex := {
      sf:=sf,hsf:=hsf,revDepthOrd:=revDepthOrd,hrev:=hrev,wS:=wS,hwS:=hwS,
      isNorm:=isNorm,hisNorm:=hisNorm,cr:=cr,hcr:=hcr,cm:=cm,hcm:=hcm,utn:=utn,hutn:=hutn,
      eqData:=eqData,heqData:=heqData,survList:=survList,hsurvList:=hsurvList,
      survivingArray:=survivingArray,hsurvivingArray:=hsurvivingArray,
      oldToNewNat:=oldToNewNat,hon:=hon,rootsOld:=rootsOld,hrootsOld:=hrootsOld,
      rootsArray:=rootsArray,hrootsArray:=hrootsArray,
      rootToIdx:=rootToIdx,hri:=hri,rqAdj:=rqAdj,hrq:=hrq,rqBound:=rqBound,
      topology:=topology,htopology:=htopology }
    Comp.emitN .arrayWrite (2*H.K) (assembleNormalizedHierarchyWithEmbeddingFromStages H hex hK0 stages).val


/-- Normalization preserves the original hierarchy through contraction. -/
theorem normalizeHierarchy_embedding {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) (hK : H.K ≠ 0) :
    Nonempty (NormalizationEmbedding H (normalizeHierarchy H hex).val) := by
  unfold normalizeHierarchy
  rw [dif_neg hK]
  dsimp only [compBindWith, Comp.emitN]
  exact (assembleNormalizedHierarchyWithEmbedding H hex hK).property

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.3 (`lem:mass`) Cost Bound**: `normalizeHierarchy H hex` runs in
`O(c0 * N + M + links.length)` primitive operations. -/
theorem normalizeHierarchy_cost_le_sharp {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) :
    ((normalizeHierarchy H hex).cost : ℝ) ≤
      3900 * (treeQueryOverhead : ℝ) * (H.c0 * (D.N : ℝ) + (D.M : ℝ) + (H.links.length : ℝ)) := by
  by_cases hK0 : H.K = 0
  · simp only [normalizeHierarchy, hK0, ↓reduceDIte, Comp.pure_cost, Nat.cast_zero]
    have := H.c0_ge_one; positivity
  · have hK1 : 1 ≤ H.K := Nat.pos_of_ne_zero hK0
    have hK2N : H.K ≤ 2 * D.N := H.K_le_two_mul_N
    have hNscale : D.N ≤ treeQueryOverhead * D.N := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right D.N treeQueryOverhead_pos
    unfold normalizeHierarchy
    simp only [hK0, ↓reduceDIte, Comp.bind_cost', compBindWith_cost, Comp.emitN_cost,copyWordListToArray_cost]
    set sf := (selectSpanningForest H hex).val
    set revDepthOrd := (reverseComp sf.depthOrd).val
    set wS := (computeMasses H sf.ch sf.treeLinks revDepthOrd).val
    set isNorm := (computeNormLinks H wS.2).val
    set cr := (computeCompRoot H isNorm sf.depthOrd).val
    set cm := (computeCompMinH H sf.ch isNorm revDepthOrd).val
    set utn := (assignUnits H isNorm cr cm sf.depthOrd).val
    set eqData := (computeEqTop H isNorm utn.2.1 sf.depthOrd).val
    set survList := (List.finRange H.K).filter fun u => eqData.1 u
    set rootsOld := (List.finRange H.K).filter fun u => decide (H.parent u = none)
    set rootToIdx := (buildLocalIdxGo (fun _ : Fin H.K => 0) 0 rootsOld).val
    set rqAdj := (buildRootQuotDigraph D rootsOld.length (fun x => rootToIdx (sf.rootOfArr (H.leaf x)))).val
    have hrev_eq : revDepthOrd = sf.depthOrd.reverse := rfl
    have c1 : (selectSpanningForest H hex).cost ≤ 3600 * treeQueryOverhead * D.N + 100 * treeQueryOverhead * H.links.length :=
      selectSpanningForest_cost_le H hex hK1
    have c2 : (reverseComp sf.depthOrd).cost = H.K := by
      simp [reverseComp, sf.depthOrd_perm.length_eq]
    have c3 : (computeMasses H sf.ch sf.treeLinks revDepthOrd).cost ≤ 11 * H.K + D.N + 1 := by
      rw [hrev_eq]; exact (computeMasses_spec H sf).2.2
    have c4 : (computeNormLinks H wS.2).cost ≤ 9 * H.K + 1 := (computeNormLinks_spec H wS.2).2
    have hisNorm_iff : ∀ u, isNorm u = true ↔
        H.isInternal u = true ∧ ∃ p, H.parent u = some p ∧ H.height p ≤ 4 * wS.2 u :=
      (computeNormLinks_spec H wS.2).1
    have hisNorm_int : ∀ u, isNorm u = true → H.isInternal u = true ∧ (H.parent u).isSome := by
      intro u hu; obtain ⟨hI, p, hp, _⟩ := (hisNorm_iff u).mp hu; exact ⟨hI, by simp [hp]⟩
    have hcr_s := computeCompRoot_spec H isNorm hisNorm_int sf.depthOrd sf.depthOrd_perm sf.depthOrd_sorted
    have c5 : (computeCompRoot H isNorm sf.depthOrd).cost ≤ 7 * H.K + 1 := hcr_s.2.2.2.2.2.2
    have hcm_s := computeCompMinH_spec H sf isNorm hisNorm_int cr hcr_s.1 hcr_s.2.1 hcr_s.2.2.2.1
    have c6 : (computeCompMinH H sf.ch isNorm revDepthOrd).cost ≤ 15 * H.K + 1 := by
      rw [hrev_eq]; exact hcm_s.2
    have hutn_s := assignUnits_spec H sf isNorm hisNorm_int cr hcr_s.1 hcr_s.2.1 hcr_s.2.2.1
      hcr_s.2.2.2.1 hcr_s.2.2.2.2.1 cm (fun u hu => by dsimp only [cm]; rw [hrev_eq]; exact (hcm_s.1 u hu).1)
      (fun u hu => by dsimp only [cm]; rw [hrev_eq]; exact (hcm_s.1 u hu).2)
    have c7 : (assignUnits H isNorm cr cm sf.depthOrd).cost ≤
        12 * H.K + 1 + 5 * ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => isNorm u = true),
          match H.parent u with | none => 0 | some p => utn.2.1 p - utn.2.1 u := hutn_s.2.2.2
    have hcross_R : ((∑ u ∈ Finset.univ.filter (fun u : Fin H.K => isNorm u = true),
        match H.parent u with | none => 0 | some p => utn.2.1 p - utn.2.1 u : ℕ) : ℝ) ≤
        16 * H.c0 * (D.N : ℝ) := by
      have hcm_pos : ∀ r, H.isInternal r = true → isNorm r = false → 0 < cm r := fun r hr _ => by
        obtain ⟨m, hmI, _, _, hhm⟩ := (hcm_s.1 r hr).1
        dsimp only [cm]; rw [hrev_eq, ← hhm]; exact H.height_pos m hmI
      exact total_crossings_le H sf wS.1 wS.2
        (by dsimp only [wS]; rw [hrev_eq]; exact (computeMasses_spec H sf).1)
        (by dsimp only [wS]; rw [hrev_eq]; exact (computeMasses_spec H sf).2.1)
        isNorm hisNorm_iff cr hcr_s.1 hcr_s.2.1 hcr_s.2.2.2.1 hcr_s.2.2.2.2.2.1
        cm hcm_pos utn.2.1 (fun u hu => ⟨(hutn_s.1 u hu).2.1, (hutn_s.1 u hu).2.2.1⟩)
    have c8 : (computeEqTop H isNorm utn.2.1 sf.depthOrd).cost ≤ 7 * H.K + 1 := by
      have h := Comp.foldlM_cost_le (fun (st : (Fin H.K → Bool) × (Fin H.K → Fin H.K)) u =>
        if H.isInternal u then
          match H.parent u with
          | none => Comp.emitN .arrayWrite 2 (Function.update st.1 u true, Function.update st.2 u u)
          | some p =>
            if isNorm u && decide (utn.2.1 u = utn.2.1 p) then
              Comp.emitN .arrayWrite 2 (Function.update st.1 u false, Function.update st.2 u (st.2 p))
            else
              Comp.emitN .arrayWrite 2 (Function.update st.1 u true, Function.update st.2 u u)
        else Comp.emitN .arrayWrite 2 (Function.update st.1 u true, Function.update st.2 u u))
        2 (fun st u => by
          by_cases hI : H.isInternal u = true
          · simp only [hI, ↓reduceIte]
            cases H.parent u with
            | none => simp
            | some p =>
              by_cases hc : (isNorm u && decide (utn.2.1 u = utn.2.1 p)) = true <;> simp [hc]
          · simp [hI])
        (fun _ => true, fun u => u) sf.depthOrd
      rw [sf.depthOrd_perm.length_eq, List.length_finRange] at h; exact h
    have c9 : (buildLocalIdxGo (fun _ : Fin H.K => 0) 0 survList).cost ≤ H.K := by
      rw [(buildLocalIdxGo_spec _ _ _ ((List.nodup_finRange H.K).filter _)).2.2]
      calc survList.length ≤ (List.finRange H.K).length := List.length_filter_le _ _
        _ = H.K := List.length_finRange
    have hsurv_le : survList.length ≤ H.K := by
      calc survList.length ≤ (List.finRange H.K).length := List.length_filter_le _ _
        _ = H.K := List.length_finRange
    have hroots_le : rootsOld.length ≤ H.K := by
      calc rootsOld.length ≤ (List.finRange H.K).length := List.length_filter_le _ _
        _ = H.K := List.length_finRange
    have c10 : (buildLocalIdxGo (fun _ : Fin H.K => 0) 0 rootsOld).cost ≤ H.K := by
      rw [(buildLocalIdxGo_spec _ _ _ ((List.nodup_finRange H.K).filter _)).2.2]; exact hroots_le
    have c11 : (buildRootQuotDigraph D rootsOld.length (fun x => rootToIdx (sf.rootOfArr (H.leaf x)))).cost ≤
        rootsOld.length + 7 * D.M + 1 := (buildRootQuotDigraph_spec D _ _).2.2
    have htopo : (topoSort ⟨rootsOld.length, D.M, rqAdj,
        (buildRootQuotDigraph_spec D rootsOld.length (fun x => rootToIdx (sf.rootOfArr (H.leaf x)))).1⟩).cost ≤
        6 * rootsOld.length + 8 * D.M + 1 := topoSort_cost_le _
    set crossSum := ∑ u ∈ Finset.univ.filter (fun u : Fin H.K => isNorm u = true),
      match H.parent u with | none => 0 | some p => utn.2.1 p - utn.2.1 u
    have htotal_nat :
        2*survList.length+2*rootsOld.length+((selectSpanningForest H hex).cost +
          ((reverseComp sf.depthOrd).cost +
            ((computeMasses H sf.ch sf.treeLinks revDepthOrd).cost +
              ((computeNormLinks H wS.2).cost +
                ((computeCompRoot H isNorm sf.depthOrd).cost +
                  ((computeCompMinH H sf.ch isNorm revDepthOrd).cost +
                    ((assignUnits H isNorm cr cm sf.depthOrd).cost +
                      ((computeEqTop H isNorm utn.2.1 sf.depthOrd).cost +
                        (H.K + ((buildLocalIdxGo (fun _ : Fin H.K => 0) 0 survList).cost +
                          (H.K + ((buildLocalIdxGo (fun _ : Fin H.K => 0) 0 rootsOld).cost +
                            ((buildRootQuotDigraph D rootsOld.length (fun x => rootToIdx (sf.rootOfArr (H.leaf x)))).cost +
                              ((topoSort ⟨rootsOld.length, D.M, rqAdj,
                                (buildRootQuotDigraph_spec D rootsOld.length
                                  (fun x => rootToIdx (sf.rootOfArr (H.leaf x)))).1⟩).cost + 2 * H.K)))))))))))))) ≤
        3800 * treeQueryOverhead * D.N + 5 * crossSum + 20 * D.M + 100 * treeQueryOverhead * H.links.length := by
      clear * - c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 htopo hK2N hNscale hK1 hroots_le hsurv_le
      simp only [Nat.mul_assoc] at c1 ⊢
      omega
    have hcast :
        ((2*survList.length+2*rootsOld.length+((selectSpanningForest H hex).cost +
          ((reverseComp sf.depthOrd).cost +
            ((computeMasses H sf.ch sf.treeLinks revDepthOrd).cost +
              ((computeNormLinks H wS.2).cost +
                ((computeCompRoot H isNorm sf.depthOrd).cost +
                  ((computeCompMinH H sf.ch isNorm revDepthOrd).cost +
                    ((assignUnits H isNorm cr cm sf.depthOrd).cost +
                      ((computeEqTop H isNorm utn.2.1 sf.depthOrd).cost +
                        (H.K + ((buildLocalIdxGo (fun _ : Fin H.K => 0) 0 survList).cost +
                          (H.K + ((buildLocalIdxGo (fun _ : Fin H.K => 0) 0 rootsOld).cost +
                            ((buildRootQuotDigraph D rootsOld.length (fun x => rootToIdx (sf.rootOfArr (H.leaf x)))).cost +
                              ((topoSort ⟨rootsOld.length, D.M, rqAdj,
                                (buildRootQuotDigraph_spec D rootsOld.length
                                  (fun x => rootToIdx (sf.rootOfArr (H.leaf x)))).1⟩).cost + 2 * H.K)))))))))))))) : ℕ) : ℝ) ≤
        3800 * (treeQueryOverhead : ℝ) * (D.N : ℝ) + 5 * (crossSum : ℝ) + 20 * (D.M : ℝ) + 100 * (treeQueryOverhead : ℝ) * (H.links.length : ℝ) := by
      exact_mod_cast htotal_nat
    have hc0 := H.c0_ge_one
    have hN_nn : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg _
    have hM_nn : (0 : ℝ) ≤ (D.M : ℝ) := Nat.cast_nonneg _
    have hL_nn : (0 : ℝ) ≤ (H.links.length : ℝ) := Nat.cast_nonneg _
    have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
    have hκM := mul_le_mul_of_nonneg_right hκ hM_nn
    have hc0N_nn : 0 ≤ H.c0 * (D.N : ℝ) := mul_nonneg (by linarith) hN_nn
    have hκc0N := mul_le_mul_of_nonneg_right hκ hc0N_nn
    have hκN := mul_le_mul_of_nonneg_right hc0 (mul_nonneg (by linarith : (0 : ℝ) ≤ (treeQueryOverhead : ℝ)) hN_nn)
    have hκL := mul_nonneg (by linarith : (0 : ℝ) ≤ (treeQueryOverhead : ℝ)) hL_nn
    have hκNnn := mul_nonneg (by linarith : (0 : ℝ) ≤ (treeQueryOverhead : ℝ)) hN_nn
    have hupper :
        3800 * (treeQueryOverhead : ℝ) * (D.N : ℝ) + 5 * (crossSum : ℝ) +
          20 * (D.M : ℝ) + 100 * (treeQueryOverhead : ℝ) * (H.links.length : ℝ) ≤
        3900 * (treeQueryOverhead : ℝ) *
          (H.c0 * (D.N : ℝ) + (D.M : ℝ) + (H.links.length : ℝ)) := by
      nlinarith only [hκM,hκc0N,hκN,hκL,hκNnn,hcross_R]
    convert hcast.trans hupper using 1 <;> simp only [Comp.emitN_val] <;> push_cast <;> ring

/-- The executed counting-sort pass alone pays twelve operations per hierarchy node. -/
theorem normalizeHierarchy_cost_ge (phys : Multigraph) (D : StateGraph phys)
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) :
    12 * H.K ≤ (normalizeHierarchy H hex).cost := by
  by_cases hK : H.K=0
  · simp only [hK, Nat.mul_zero, Nat.zero_le]
  · have hsort : (sortByDepth H.toForest).cost=12*H.K := by
      unfold sortByDepth
      rw [countingSort_cost_eq, List.length_finRange]
      omega
    have hselect : 12*H.K≤(selectSpanningForest H hex).cost := by
      unfold selectSpanningForest
      simp only [compBindWith_cost]
      omega
    unfold normalizeHierarchy
    simp only [hK, ↓reduceDIte, compBindWith_cost, Comp.emitN_cost]
    omega

/-- The public normalization bound leaves room for retained input caches. -/
theorem normalizeHierarchy_cost_le {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hex : H.IsExactAnc) :
    ((normalizeHierarchy H hex).cost : ℝ) ≤
      4000 * (treeQueryOverhead : ℝ) * (H.c0 * (D.N : ℝ) + (D.M : ℝ) + (H.links.length : ℝ)) := by
  have h := normalizeHierarchy_cost_le_sharp H hex
  have hn : (0:ℝ)≤((normalizeHierarchy H hex).cost:ℝ) := Nat.cast_nonneg _
  nlinarith only [h,hn]

end SSSP.Evaluation
