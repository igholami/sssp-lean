import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Primitives.SearchSelect
import SSSP.Primitives.UnionFind
import SSSP.Evaluation.Hierarchy
import SSSP.Local.OwnerConstruction
import SSSP.Local.StateGraph
import SSSP.Local.ThresholdConstruction
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Assembling the Local Hierarchy (Section 5.4: Algorithm 3 and Lemma 5.10)

Formalizes:
1. Generic `buildLaminarHierarchy`: constructs an `OrderedHierarchy D` from any laminar family
   of state clusters satisfying exact `< h(C)`-SCC children, `≤ c0 * h(C)`-SCC connectivity,
   and exact global-SCC roots, using predecessor-count DAG ranking for both `light_acyclic`
   and `root_acyclic`.
2. **Small / bounded-size branch (`N ≤ 2 * (L N)^4`)**: single-copy bidirected state graph
   and exact MST merge hierarchy (`c0 = 2`) in `O(m + N)` deterministic ops (via `bounded_L4_le`).
3. **General branch (`N > 2 * (L N)^4`)**:
   - Block scale `s_U` for nonsingleton positive blocks (`s_U ≤ r_z < K^2 * s_U`, every intrastate
     edge `≤ 3 * h * K^2 * s_U`), alignment cutoff `c = 10` (`s_U ≥ σ_U / N^10`):
     - Unaligned blocks have total MST length `< σ_U / 2` and constant `θ`.
     - Aligned blocks satisfy `s_U ≤ θ(z_U) ≤ N^8 * σ_U` and all block edges `< N^16 * σ_U`.
   - Merged global doubling grids and separate local doubling grids, with `O(log log (N + 4))`
     binary search classification.
   - Subthreshold tiny components `Y` (intrastate edges `< t_U ∈ [s_U / 2, s_U]`): common owner,
     common radius `r_Y ≥ s_U`, contained in one component of `T - A`, cardinality `< b`,
     exact Kruskal merge tree in `O(N * log(b + 2))` aggregate ops.
   - Assembly of the ordered hierarchy (`c0 = 2`) via `UnionFind` (Lemma 3.6) and Lemma 5.9
     (`threshold_join_lt_iff_scc`, `threshold_join_le_iff_scc`).
4. **Algorithm 3 (`constructLocal`) and Lemma 5.10 (`lem:base`)**: `LocalHierarchyResult G`,
   exact geodesic realization from `nativeEntry`, size bounds `D.N ≤ 4 * G.n` and
   `D.M ≤ 8 * G.m + 2 * G.n`, and deterministic cost bound
   `O(m + N * (1 + log₂ log₂ (N + 4)))`.
-/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams

/-! ## Section 1: Generic State-Graph Reachability, DAG Ranking, and Laminar Hierarchy Builder -/

section LaminarHierarchy

/-- Predicate that every arc of a `StateGraph.Walk` satisfies `P`. -/
def StateWalkAllArcs {phys : Multigraph} {D : StateGraph phys} (P : Fin D.M → Prop) :
    ∀ {x y : Fin D.N}, D.Walk x y → Prop
  | _, _, .nil _ => True
  | _, _, .cons e _ _ rest => P e ∧ StateWalkAllArcs P rest

theorem stateWalkAllArcs_append {phys : Multigraph} {D : StateGraph phys} {P : Fin D.M → Prop}
    {x y z : Fin D.N} (p : D.Walk x y) (q : D.Walk y z) :
    StateWalkAllArcs P (p.append q) ↔ StateWalkAllArcs P p ∧ StateWalkAllArcs P q := by
  induction p with
  | nil _ => simp [StateGraph.Walk.append, StateWalkAllArcs]
  | cons _ _ _ rest ih =>
    simp [StateGraph.Walk.append, StateWalkAllArcs, ih, and_assoc]

theorem stateWalkAllArcs_mono {phys : Multigraph} {D : StateGraph phys} {P Q : Fin D.M → Prop}
    (hPQ : ∀ e, P e → Q e) {x y : Fin D.N} {p : D.Walk x y} (hp : StateWalkAllArcs P p) :
    StateWalkAllArcs Q p := by
  induction p with
  | nil _ => trivial
  | cons e _ _ rest ih => exact ⟨hPQ e hp.1, ih hp.2⟩

/-- Directed reachability in `D` using only arcs satisfying `P`. -/
def StateDirReach {phys : Multigraph} (D : StateGraph phys) (P : Fin D.M → Prop)
    (x y : Fin D.N) : Prop :=
  ∃ q : D.Walk x y, StateWalkAllArcs P q

/-- Directed strong connectivity in `D` using only arcs satisfying `P`. -/
def StateDirSCC {phys : Multigraph} (D : StateGraph phys) (P : Fin D.M → Prop)
    (x y : Fin D.N) : Prop :=
  StateDirReach D P x y ∧ StateDirReach D P y x

theorem stateDirReach_refl {phys : Multigraph} (D : StateGraph phys) (P : Fin D.M → Prop)
    (x : Fin D.N) : StateDirReach D P x x := ⟨.nil x, trivial⟩

theorem stateDirReach_trans {phys : Multigraph} {D : StateGraph phys} {P : Fin D.M → Prop}
    {x y z : Fin D.N} (h1 : StateDirReach D P x y) (h2 : StateDirReach D P y z) :
    StateDirReach D P x z := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, (stateWalkAllArcs_append p q).mpr ⟨hp, hq⟩⟩

theorem stateDirReach_mono {phys : Multigraph} {D : StateGraph phys} {P Q : Fin D.M → Prop}
    (hPQ : ∀ e, P e → Q e) {x y : Fin D.N} (h : StateDirReach D P x y) :
    StateDirReach D Q x y := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, stateWalkAllArcs_mono hPQ hp⟩

theorem stateDirSCC_refl {phys : Multigraph} (D : StateGraph phys) (P : Fin D.M → Prop)
    (x : Fin D.N) : StateDirSCC D P x x :=
  ⟨stateDirReach_refl D P x, stateDirReach_refl D P x⟩

theorem stateDirSCC_symm {phys : Multigraph} {D : StateGraph phys} {P : Fin D.M → Prop}
    {x y : Fin D.N} (h : StateDirSCC D P x y) : StateDirSCC D P y x :=
  ⟨h.2, h.1⟩

theorem stateDirSCC_trans {phys : Multigraph} {D : StateGraph phys} {P : Fin D.M → Prop}
    {x y z : Fin D.N} (h1 : StateDirSCC D P x y) (h2 : StateDirSCC D P y z) :
    StateDirSCC D P x z :=
  ⟨stateDirReach_trans h1.1 h2.1, stateDirReach_trans h2.2 h1.2⟩

theorem stateDirSCC_mono {phys : Multigraph} {D : StateGraph phys} {P Q : Fin D.M → Prop}
    (hPQ : ∀ e, P e → Q e) {x y : Fin D.N} (h : StateDirSCC D P x y) :
    StateDirSCC D Q x y :=
  ⟨stateDirReach_mono hPQ h.1, stateDirReach_mono hPQ h.2⟩

/-- Predecessor-count topological ranking for any finite acyclic relation `Rel`. -/
noncomputable def dagRank {α : Type*} [Fintype α] (Rel : α → α → Prop) (v : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : α => Relation.TransGen Rel u v).card

theorem dagRank_lt_of_rel {α : Type*} [Fintype α] {Rel : α → α → Prop}
    (hacyc : ∀ x : α, ¬ Relation.TransGen Rel x x) {a b : α} (hab : Rel a b) :
    dagRank Rel a < dagRank Rel b := by
  classical
  unfold dagRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact Relation.TransGen.tail hu hab
  · intro heq
    have ha_b : a ∈ Finset.univ.filter fun u : α => Relation.TransGen Rel u b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, Relation.TransGen.single hab⟩
    rw [← heq] at ha_b
    exact hacyc a (Finset.mem_filter.mp ha_b).2

/-- Every state arc of `D` yields a certified `PhysLink D`. -/
def allArcLinks {phys : Multigraph} (D : StateGraph phys) : List (PhysLink D) :=
  (List.finRange D.M).map fun e =>
    { x := D.src e
      y := D.dst e
      weight := D.len e
      weight_nonneg := D.len_nonneg e
      certified := D.arc_feasible e }

theorem mem_allArcLinks {phys : Multigraph} (D : StateGraph phys) (e : Fin D.M) :
    ({ x := D.src e, y := D.dst e, weight := D.len e,
       weight_nonneg := D.len_nonneg e, certified := D.arc_feasible e } : PhysLink D) ∈
      allArcLinks D := by
  unfold allArcLinks
  exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩

/-- Specification of a laminar family of state clusters on `D` that induces an `OrderedHierarchy D`. -/
structure LaminarSpec {phys : Multigraph} (D : StateGraph phys) (c0 : ℝ) where
  c0_ge_one : 1 ≤ c0
  clusters : Finset (Finset (Fin D.N))
  nonempty_mem : ∀ C ∈ clusters, C.Nonempty
  singleton_mem : ∀ x : Fin D.N, ({x} : Finset (Fin D.N)) ∈ clusters
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A
  height : Finset (Fin D.N) → ℝ
  height_pos : ∀ C ∈ clusters, 2 ≤ C.card → 0 < height C
  height_mono : ∀ A ∈ clusters, ∀ B ∈ clusters, 2 ≤ A.card → A ⊂ B → height A ≤ height B
  subclusters_lt_scc : ∀ C ∈ clusters, 2 ≤ C.card →
    ∀ x ∈ C, ∀ y ∈ C,
      (∃ M ∈ clusters, M ⊂ C ∧ x ∈ M ∧ y ∈ M) ↔
        StateDirSCC D (fun e => D.len e < height C) x y
  cluster_conn_scc : ∀ C ∈ clusters, 2 ≤ C.card →
    ∃ P : Fin D.M → Prop,
      (∀ e, P e → D.len e ≤ c0 * height C) ∧
      (∀ x ∈ C, ∀ y : Fin D.N, y ∈ C ↔ StateDirSCC D P x y)
  roots_global_scc : ∀ x y : Fin D.N,
    (∃ R ∈ clusters, x ∈ R ∧ y ∈ R) ↔ StateDirSCC D (fun _ => True) x y

/-- Construct a full `OrderedHierarchy D` from any `LaminarSpec D c0`, also proving `isAnc_root`. -/
noncomputable def buildLaminarHierarchyWithRoot {phys : Multigraph} {D : StateGraph phys} {c0 : ℝ}
    (L : LaminarSpec D c0) :
    { H : OrderedHierarchy D // H.c0 = c0 ∧ ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r } := by
  classical
  let K : ℕ := L.clusters.card
  let eqv : { C : Finset (Fin D.N) // C ∈ L.clusters } ≃ Fin K := Fintype.equivFinOfCardEq (by simp [K])
  let cl : Fin K → Finset (Fin D.N) := fun u => (eqv.symm u).1
  have cl_mem : ∀ u : Fin K, cl u ∈ L.clusters := fun u => (eqv.symm u).2
  have cl_inj : Function.Injective cl := fun u v huv => eqv.symm.injective (Subtype.ext huv)
  let supers : Fin K → Finset (Fin K) := fun u => Finset.univ.filter fun b => cl u ⊂ cl b
  have supers_total : ∀ u a b : Fin K, a ∈ supers u → b ∈ supers u → cl a ⊆ cl b ∨ cl b ⊆ cl a := by
    intro u a b ha hb
    have hua : cl u ⊂ cl a := (Finset.mem_filter.mp ha).2
    have hub : cl u ⊂ cl b := (Finset.mem_filter.mp hb).2
    obtain ⟨x, hx⟩ := L.nonempty_mem (cl u) (cl_mem u)
    rcases L.laminar (cl a) (cl_mem a) (cl b) (cl_mem b) with hdisj | hsub | hsub
    · exfalso; exact Finset.disjoint_left.mp hdisj (hua.1 hx) (hub.1 hx)
    · exact Or.inl hsub
    · exact Or.inr hsub
  let parentFn : Fin K → Option (Fin K) := fun u =>
    if h : (supers u).Nonempty then
      some ((supers u).exists_min_image (fun b => (cl b).card) h).choose
    else none
  have parent_some_iff : ∀ u p : Fin K,
      parentFn u = some p ↔ cl u ⊂ cl p ∧ ∀ b : Fin K, cl u ⊂ cl b → cl p ⊆ cl b := by
    intro u p
    constructor
    · intro hp
      dsimp only [parentFn] at hp
      split_ifs at hp with hne
      · have hpeq : p = ((supers u).exists_min_image (fun b => (cl b).card) hne).choose :=
          (Option.some.inj hp).symm
        subst hpeq
        have hspec := ((supers u).exists_min_image (fun b => (cl b).card) hne).choose_spec
        have hup : cl u ⊂ cl _ := (Finset.mem_filter.mp hspec.1).2
        refine ⟨hup, fun b hub => ?_⟩
        have hb_mem : b ∈ supers u := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hub⟩
        have hcard := hspec.2 b hb_mem
        rcases supers_total u _ b hspec.1 hb_mem with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 hcard).symm.subset
    · rintro ⟨hup, hmin⟩
      have hne : (supers u).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hup⟩⟩
      dsimp only [parentFn]
      rw [dif_pos hne]
      congr 1
      have hspec := ((supers u).exists_min_image (fun b => (cl b).card) hne).choose_spec
      set q := ((supers u).exists_min_image (fun b => (cl b).card) hne).choose
      have huq : cl u ⊂ cl q := (Finset.mem_filter.mp hspec.1).2
      have hpq : cl p ⊆ cl q := hmin q huq
      have hcard : (cl q).card ≤ (cl p).card :=
        hspec.2 p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hup⟩)
      exact cl_inj (Finset.eq_of_subset_of_card_le hpq hcard).symm
  have parent_none_iff : ∀ u : Fin K, parentFn u = none ↔ ∀ b : Fin K, ¬ (cl u ⊂ cl b) := by
    intro u
    dsimp only [parentFn]
    split_ifs with hne
    · simp only [reduceCtorEq, false_iff, not_forall, not_not]
      obtain ⟨b, hb⟩ := hne
      exact ⟨b, (Finset.mem_filter.mp hb).2⟩
    · simp only [true_iff]
      intro b hb
      exact hne ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let depthFn : Fin K → ℕ := fun u => (supers u).card
  have hdepth_root : ∀ u, parentFn u = none → depthFn u = 0 := by
    intro u hu
    rw [parent_none_iff] at hu
    dsimp only [depthFn, supers]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _; exact hu b
  have hdepth_child : ∀ u p, parentFn u = some p → depthFn u = depthFn p + 1 := by
    intro u p hp
    obtain ⟨hup, hmin⟩ := (parent_some_iff u p).mp hp
    have heq : supers u = insert p (supers p) := by
      ext b
      simp only [supers, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hub
        have hpb := hmin b hub
        by_cases hbp : b = p
        · exact Or.inl hbp
        · right
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hpb, fun he => hbp (cl_inj he.symm)⟩
      · rintro (rfl | hpb)
        · exact hup
        · exact lt_trans hup hpb
    have hp_not : p ∉ supers p := by simp [supers]
    dsimp only [depthFn]
    rw [heq, Finset.card_insert_of_notMem hp_not]
  let leafFn : Fin D.N → Fin K := fun x => eqv ⟨{x}, L.singleton_mem x⟩
  have cl_leaf : ∀ x : Fin D.N, cl (leafFn x) = {x} := fun x => by
    dsimp only [cl, leafFn]; rw [Equiv.symm_apply_apply]
  have hleaf_inj : Function.Injective leafFn := fun x y hxy => by
    have h := congrArg cl hxy
    rw [cl_leaf, cl_leaf] at h
    exact Finset.singleton_injective h
  have hleaf_is_leaf : ∀ x u, parentFn u ≠ some (leafFn x) := by
    intro x u hp
    obtain ⟨hup, _⟩ := (parent_some_iff u (leafFn x)).mp hp
    rw [cl_leaf] at hup
    have hcard : (cl u).card < ({x} : Finset (Fin D.N)).card := Finset.card_lt_card hup
    rw [Finset.card_singleton] at hcard
    have hpos : 0 < (cl u).card := Finset.card_pos.mpr (L.nonempty_mem (cl u) (cl_mem u))
    omega
  let isIntFn : Fin K → Bool := fun u => decide (2 ≤ (cl u).card)
  have hisInt_iff : ∀ u, isIntFn u = true ↔ u ∉ Set.range leafFn := by
    intro u
    simp only [isIntFn, decide_eq_true_eq, Set.mem_range, not_exists]
    constructor
    · intro h2 x hxu
      have h := congrArg cl hxu; rw [cl_leaf] at h; rw [← h] at h2; simp at h2
    · intro hnot
      have hpos : 1 ≤ (cl u).card := Finset.card_pos.mpr (L.nonempty_mem (cl u) (cl_mem u))
      by_contra hlt
      have h1 : (cl u).card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      exact hnot x (cl_inj (by rw [cl_leaf, hx]))
  let isAncFn : Fin K → Fin K → Prop := fun a u => cl u ⊆ cl a
  have hisAnc_refl : ∀ u, isAncFn u u := fun _ => Finset.Subset.refl _
  have hisAnc_parent : ∀ u p, parentFn u = some p → ∀ a, isAncFn a u ↔ a = u ∨ isAncFn a p := by
    intro u p hp a
    obtain ⟨hup, hmin⟩ := (parent_some_iff u p).mp hp
    dsimp only [isAncFn]
    constructor
    · intro hua
      by_cases hau : a = u
      · exact Or.inl hau
      · right
        exact hmin a (Finset.ssubset_iff_subset_ne.mpr ⟨hua, fun he => hau (cl_inj he.symm)⟩)
    · rintro (rfl | hpa)
      · exact Finset.Subset.refl _
      · exact Finset.Subset.trans hup.1 hpa
  have exists_child_of_ssubset : ∀ u C : Fin K, cl u ⊂ cl C →
      ∃ c : Fin K, parentFn c = some C ∧ cl u ⊆ cl c := by
    intro u C huC
    have hgen : ∀ d (a : Fin K), cl a ⊂ cl C → depthFn a - depthFn C = d →
        ∃ c : Fin K, parentFn c = some C ∧ cl a ⊆ cl c := by
      intro d
      induction d with
      | zero =>
        intro a haC hd0
        cases hp : parentFn a with
        | none => exact absurd haC ((parent_none_iff a).mp hp C)
        | some p =>
          have hdp := hdepth_child a p hp
          obtain ⟨hap, hmin⟩ := (parent_some_iff a p).mp hp
          have hpC : cl p ⊆ cl C := hmin C haC
          have hsub_sup : supers C ⊆ supers p := by
            intro b hb
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
              Finset.ssubset_of_subset_of_ssubset hpC (Finset.mem_filter.mp hb).2⟩
          have hdC_le : depthFn C ≤ depthFn p := Finset.card_le_card hsub_sup
          omega
      | succ d ih =>
        intro a haC hd
        cases hp : parentFn a with
        | none => exact absurd haC ((parent_none_iff a).mp hp C)
        | some p =>
          by_cases hpC_eq : p = C
          · subst hpC_eq; exact ⟨a, hp, Finset.Subset.refl _⟩
          · obtain ⟨hap, hmin⟩ := (parent_some_iff a p).mp hp
            have hpC : cl p ⊂ cl C :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hmin C haC, fun he => hpC_eq (cl_inj he)⟩
            have hdp := hdepth_child a p hp
            have hsub_sup : supers C ⊆ supers p := by
              intro b hb
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, lt_trans hpC (Finset.mem_filter.mp hb).2⟩
            have hdC_le : depthFn C ≤ depthFn p := Finset.card_le_card hsub_sup
            obtain ⟨c, hcC, hpc⟩ := ih p hpC (by omega)
            exact ⟨c, hcC, Finset.Subset.trans hap.1 hpc⟩
    exact hgen _ u huC rfl
  have children_disjoint : ∀ C c1 c2 : Fin K,
      parentFn c1 = some C → parentFn c2 = some C → c1 ≠ c2 → Disjoint (cl c1) (cl c2) := by
    intro C c1 c2 h1 h2 hne
    obtain ⟨hc1C, hmin1⟩ := (parent_some_iff c1 C).mp h1
    obtain ⟨hc2C, hmin2⟩ := (parent_some_iff c2 C).mp h2
    rcases L.laminar (cl c1) (cl_mem c1) (cl c2) (cl_mem c2) with hdisj | hsub | hsub
    · exact hdisj
    · exfalso
      have hss : cl c1 ⊂ cl c2 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hne (cl_inj he)⟩
      have hCc2 := hmin1 c2 hss
      exact (Finset.ssubset_iff_subset_ne.mp hc2C).2 (Finset.Subset.antisymm hc2C.1 hCc2)
    · exfalso
      have hss : cl c2 ⊂ cl c1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hne (cl_inj he.symm)⟩
      have hCc1 := hmin2 c1 hss
      exact (Finset.ssubset_iff_subset_ne.mp hc1C).2 (Finset.Subset.antisymm hc1C.1 hCc1)
  have hdeg2 : ∀ u, isIntFn u = true →
      2 ≤ (Finset.univ.filter fun c : Fin K => parentFn c = some u).card := by
    intro u hu
    have h2 : 2 ≤ (cl u).card := by simpa [isIntFn] using hu
    obtain ⟨x, hx, _, _, _⟩ := Finset.one_lt_card.mp (by omega : 1 < (cl u).card)
    have hx_ss : cl (leafFn x) ⊂ cl u := by
      rw [cl_leaf]
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx,
        fun he => by rw [← he] at h2; simp at h2⟩
    obtain ⟨c1, hc1u, _⟩ := exists_child_of_ssubset (leafFn x) u hx_ss
    have hc1_ss : cl c1 ⊂ cl u := ((parent_some_iff c1 u).mp hc1u).1
    obtain ⟨z, hzu, hzc1⟩ := Finset.exists_of_ssubset hc1_ss
    have hz_ss : cl (leafFn z) ⊂ cl u := by
      rw [cl_leaf]
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hzu,
        fun he => by rw [← he] at h2; simp at h2⟩
    obtain ⟨c2, hc2u, hzc2⟩ := exists_child_of_ssubset (leafFn z) u hz_ss
    have hne : c1 ≠ c2 := fun he => by
      subst he; rw [cl_leaf] at hzc2; exact hzc1 (Finset.singleton_subset_iff.mp hzc2)
    have hsub : ({c1, c2} : Finset (Fin K)) ⊆ Finset.univ.filter fun c : Fin K => parentFn c = some u := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [hc1u, hc2u]
    calc 2 = ({c1, c2} : Finset (Fin K)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  let allSupers : Fin K → Finset (Fin K) := fun u => Finset.univ.filter fun b => cl u ⊆ cl b
  have allSupers_ne : ∀ u, (allSupers u).Nonempty := fun u =>
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.Subset.refl _⟩⟩
  let rootFn : Fin K → Fin K := fun u =>
    ((allSupers u).exists_max_image (fun b => (cl b).card) (allSupers_ne u)).choose
  have hroot_anc : ∀ u, isAncFn (rootFn u) u := fun u =>
    (Finset.mem_filter.mp ((allSupers u).exists_max_image (fun b => (cl b).card) (allSupers_ne u)).choose_spec.1).2
  have hroot_isRoot : ∀ u, parentFn (rootFn u) = none := by
    intro u
    rw [parent_none_iff]
    intro b hb
    have hspec := ((allSupers u).exists_max_image (fun b => (cl b).card) (allSupers_ne u)).choose_spec
    have hub : b ∈ allSupers u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, Finset.Subset.trans (hroot_anc u) hb.1⟩
    have hle : (cl b).card ≤ (cl (rootFn u)).card := hspec.2 b hub
    have hlt : (cl (rootFn u)).card < (cl b).card := Finset.card_lt_card hb
    omega
  have roots_disjoint : ∀ r1 r2 : Fin K,
      parentFn r1 = none → parentFn r2 = none → r1 ≠ r2 → Disjoint (cl r1) (cl r2) := by
    intro r1 r2 h1 h2 hne
    rcases L.laminar (cl r1) (cl_mem r1) (cl r2) (cl_mem r2) with hdisj | hsub | hsub
    · exact hdisj
    · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hne (cl_inj he)⟩)
        ((parent_none_iff r1).mp h1 r2)
    · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hne (cl_inj he.symm)⟩)
        ((parent_none_iff r2).mp h2 r1)
  let rootRel : Fin K → Fin K → Prop := fun r1 r2 =>
    parentFn r1 = none ∧ parentFn r2 = none ∧ r1 ≠ r2 ∧
    ∃ e : Fin D.M, D.src e ∈ cl r1 ∧ D.dst e ∈ cl r2
  have hrootRel_reach : ∀ r1 r2 : Fin K, Relation.TransGen rootRel r1 r2 →
      ∃ x ∈ cl r1, ∃ y ∈ cl r2, StateDirReach D (fun _ => True) x y := by
    intro r1 r2 h
    induction h with
    | single hr =>
      obtain ⟨_, _, _, e, hx, hy⟩ := hr
      exact ⟨D.src e, hx, D.dst e, hy, ⟨.cons e rfl rfl (.nil _), trivial, trivial⟩⟩
    | @tail b c _ hbc ih =>
      obtain ⟨x, hx, y, hy, hxy⟩ := ih
      obtain ⟨_, _, _, e, hsrc, hdst⟩ := hbc
      have hy_src : StateDirSCC D (fun _ => True) y (D.src e) :=
        (L.roots_global_scc y (D.src e)).mp ⟨cl b, cl_mem b, hy, hsrc⟩
      exact ⟨x, hx, D.dst e, hdst,
        stateDirReach_trans (stateDirReach_trans hxy hy_src.1)
          ⟨.cons e rfl rfl (.nil _), trivial, trivial⟩⟩
  have hrootRel_acyc : ∀ r : Fin K, ¬ Relation.TransGen rootRel r r := by
    intro r hr
    cases hr with
    | single h1 => exact h1.2.2.1 rfl
    | tail hrb hbr =>
      rename_i b
      obtain ⟨x, hx, y, hy, hxy⟩ := hrootRel_reach r b hrb
      obtain ⟨hb_root, hr_root, hbr_ne, e, hsrc, hdst⟩ := hbr
      have h1 := ((L.roots_global_scc y (D.src e)).mp ⟨cl b, cl_mem b, hy, hsrc⟩).1
      have h2 : StateDirReach D (fun _ => True) (D.src e) (D.dst e) :=
        ⟨.cons e rfl rfl (.nil _), trivial, trivial⟩
      have h3 := ((L.roots_global_scc (D.dst e) x).mp ⟨cl r, cl_mem r, hdst, hx⟩).1
      have hscc : StateDirSCC D (fun _ => True) x y :=
        ⟨hxy, stateDirReach_trans h1 (stateDirReach_trans h2 h3)⟩
      obtain ⟨R, hRmem, hxR, hyR⟩ := (L.roots_global_scc x y).mpr hscc
      let uR : Fin K := eqv ⟨R, hRmem⟩
      have huR_cl : cl uR = R := by dsimp only [cl, uR]; rw [Equiv.symm_apply_apply]
      have hRr : R ⊆ cl r := by
        rcases L.laminar R hRmem (cl r) (cl_mem r) with hd | hsub | hsub
        · exact absurd hxR (Finset.disjoint_right.mp hd hx)
        · exact hsub
        · by_cases heq : R = cl r
          · exact heq.subset
          · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => heq h.symm⟩)
              (fun h => (parent_none_iff r).mp hr_root uR (by rwa [huR_cl]))
      have hRb : R ⊆ cl b := by
        rcases L.laminar R hRmem (cl b) (cl_mem b) with hd | hsub | hsub
        · exact absurd hyR (Finset.disjoint_right.mp hd hy)
        · exact hsub
        · by_cases heq : R = cl b
          · exact heq.subset
          · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => heq h.symm⟩)
              (fun h => (parent_none_iff b).mp hb_root uR (by rwa [huR_cl]))
      exact Finset.disjoint_left.mp (roots_disjoint b r hb_root hr_root hbr_ne) (hRb hxR) (hRr hxR)
  let childRel : Fin K → Fin K → Fin K → Prop := fun C c1 c2 =>
    isIntFn C = true ∧ parentFn c1 = some C ∧ parentFn c2 = some C ∧ c1 ≠ c2 ∧
    ∃ e : Fin D.M, D.len e < L.height (cl C) ∧ D.src e ∈ cl c1 ∧ D.dst e ∈ cl c2
  have hchildRel_reach : ∀ C c1 c2 : Fin K, Relation.TransGen (childRel C) c1 c2 →
      ∃ x ∈ cl c1, ∃ y ∈ cl c2, StateDirReach D (fun e => D.len e < L.height (cl C)) x y := by
    intro C c1 c2 h
    induction h with
    | single hc =>
      obtain ⟨_, _, _, _, e, hlt, hx, hy⟩ := hc
      exact ⟨D.src e, hx, D.dst e, hy, ⟨.cons e rfl rfl (.nil _), hlt, trivial⟩⟩
    | @tail b c _ hbc ih =>
      obtain ⟨x, hx, y, hy, hxy⟩ := ih
      obtain ⟨hInt, hpb, _, _, e, hlt, hsrc, hdst⟩ := hbc
      have h2C : 2 ≤ (cl C).card := by simpa [isIntFn] using hInt
      have hbC : cl b ⊂ cl C := ((parent_some_iff b C).mp hpb).1
      have hy_src : StateDirSCC D (fun e => D.len e < L.height (cl C)) y (D.src e) :=
        (L.subclusters_lt_scc (cl C) (cl_mem C) h2C y (hbC.1 hy) (D.src e) (hbC.1 hsrc)).mp
          ⟨cl b, cl_mem b, hbC, hy, hsrc⟩
      exact ⟨x, hx, D.dst e, hdst,
        stateDirReach_trans (stateDirReach_trans hxy hy_src.1)
          ⟨.cons e rfl rfl (.nil _), hlt, trivial⟩⟩
  have hchildRel_acyc : ∀ C c : Fin K, ¬ Relation.TransGen (childRel C) c c := by
    intro C c hc
    cases hc with
    | single h1 => exact h1.2.2.2.1 rfl
    | tail hcb hbc =>
      rename_i b
      obtain ⟨x, hx, y, hy, hxy⟩ := hchildRel_reach C c b hcb
      obtain ⟨hInt, hpb, hpc, hbc_ne, e, hlt, hsrc, hdst⟩ := hbc
      have h2C : 2 ≤ (cl C).card := by simpa [isIntFn] using hInt
      have hbC : cl b ⊂ cl C := ((parent_some_iff b C).mp hpb).1
      have hcC : cl c ⊂ cl C := ((parent_some_iff c C).mp hpc).1
      have h1 := ((L.subclusters_lt_scc (cl C) (cl_mem C) h2C y (hbC.1 hy) (D.src e) (hbC.1 hsrc)).mp
        ⟨cl b, cl_mem b, hbC, hy, hsrc⟩).1
      have h2 : StateDirReach D (fun e => D.len e < L.height (cl C)) (D.src e) (D.dst e) :=
        ⟨.cons e rfl rfl (.nil _), hlt, trivial⟩
      have h3 := ((L.subclusters_lt_scc (cl C) (cl_mem C) h2C (D.dst e) (hcC.1 hdst) x (hcC.1 hx)).mp
        ⟨cl c, cl_mem c, hcC, hdst, hx⟩).1
      have hscc : StateDirSCC D (fun e => D.len e < L.height (cl C)) x y :=
        ⟨hxy, stateDirReach_trans h1 (stateDirReach_trans h2 h3)⟩
      obtain ⟨M, hMmem, hMC, hxM, hyM⟩ :=
        (L.subclusters_lt_scc (cl C) (cl_mem C) h2C x (hcC.1 hx) y (hbC.1 hy)).mpr hscc
      let uM : Fin K := eqv ⟨M, hMmem⟩
      have huM_cl : cl uM = M := by dsimp only [cl, uM]; rw [Equiv.symm_apply_apply]
      obtain ⟨d, hdC, hMd⟩ := exists_child_of_ssubset uM C (huM_cl.symm ▸ hMC)
      rw [huM_cl] at hMd
      have hdc : d = c := by
        by_contra hne
        exact Finset.disjoint_left.mp (children_disjoint C d c hdC hpc hne) (hMd hxM) hx
      have hdb : d = b := by
        by_contra hne
        exact Finset.disjoint_left.mp (children_disjoint C d b hdC hpb hne) (hMd hyM) hy
      exact hbc_ne (hdb.symm.trans hdc)
  refine ⟨
    { K := K
      parent := parentFn
      depth := depthFn
      depth_root := hdepth_root
      depth_child := hdepth_child
      leaf := leafFn
      leaf_inj := hleaf_inj
      leaf_is_leaf := hleaf_is_leaf
      isInternal := isIntFn
      isInternal_iff := hisInt_iff
      internal_deg_ge_two := hdeg2
      height := fun u => L.height (cl u)
      height_pos := fun u hu => L.height_pos (cl u) (cl_mem u) (by simpa [isIntFn] using hu)
      height_mono := fun u p hu hp =>
        L.height_mono (cl u) (cl_mem u) (cl p) (cl_mem p) (by simpa [isIntFn] using hu)
          ((parent_some_iff u p).mp hp).1
      c0 := c0
      c0_ge_one := L.c0_ge_one
      links := allArcLinks D
      rootRank := dagRank rootRel
      childRank := fun C => dagRank (childRel C)
      isAnc := isAncFn
      isAnc_refl := hisAnc_refl
      isAnc_parent := hisAnc_parent
      rootOf := rootFn
      rootOf_isRoot := hroot_isRoot
      rootOf_anc := hroot_anc
      root_acyclic := fun e hne => by
        apply dagRank_lt_of_rel hrootRel_acyc
        refine ⟨hroot_isRoot _, hroot_isRoot _, hne, e, ?_, ?_⟩
        · have := hroot_anc (leafFn (D.src e)); dsimp only [isAncFn] at this; rw [cl_leaf] at this
          exact Finset.singleton_subset_iff.mp this
        · have := hroot_anc (leafFn (D.dst e)); dsimp only [isAncFn] at this; rw [cl_leaf] at this
          exact Finset.singleton_subset_iff.mp this
      light_acyclic := fun C c1 c2 e hInt hp1 hp2 hne ha1 ha2 hlt => by
        apply dagRank_lt_of_rel (hchildRel_acyc C)
        refine ⟨hInt, hp1, hp2, hne, e, hlt, ?_, ?_⟩
        · dsimp only [isAncFn] at ha1; rw [cl_leaf] at ha1; exact Finset.singleton_subset_iff.mp ha1
        · dsimp only [isAncFn] at ha2; rw [cl_leaf] at ha2; exact Finset.singleton_subset_iff.mp ha2
      children_connected := fun C hInt c1 c2 hp1 hp2 => by
        have h2C : 2 ≤ (cl C).card := by simpa [isIntFn] using hInt
        obtain ⟨P, hPle, hPscc⟩ := L.cluster_conn_scc (cl C) (cl_mem C) h2C
        obtain ⟨x, hx⟩ := L.nonempty_mem (cl c1) (cl_mem c1)
        obtain ⟨y, hy⟩ := L.nonempty_mem (cl c2) (cl_mem c2)
        have hc1C : cl c1 ⊂ cl C := ((parent_some_iff c1 C).mp hp1).1
        have hc2C : cl c2 ⊂ cl C := ((parent_some_iff c2 C).mp hp2).1
        obtain ⟨⟨w, hw⟩, hret⟩ := (hPscc x (hc1C.1 hx) y).mp (hc2C.1 hy)
        have hwalk_conn : ∀ {a b : Fin D.N} (q : D.Walk a b),
            StateWalkAllArcs P q → StateDirReach D P b x →
            ∀ (ca cb : Fin K), parentFn ca = some C → parentFn cb = some C →
              a ∈ cl ca → b ∈ cl cb →
              Relation.ReflTransGen
                (fun u v : Fin K =>
                  parentFn u = some C ∧ parentFn v = some C ∧
                  ∃ lk ∈ allArcLinks D, lk.weight ≤ c0 * L.height (cl C) ∧
                    ((isAncFn u (leafFn lk.x) ∧ isAncFn v (leafFn lk.y)) ∨
                     (isAncFn v (leafFn lk.x) ∧ isAncFn u (leafFn lk.y))))
                ca cb := by
          intro a b q
          induction q with
          | nil a =>
            intro _ _ ca cb hpa hpb ha hb
            have heq : ca = cb := by
              by_contra hne
              exact Finset.disjoint_left.mp (children_disjoint C ca cb hpa hpb hne) ha hb
            subst heq; exact Relation.ReflTransGen.refl
          | cons e hsrc hdst rest ih =>
            rename_i a₀ b₀ c₀
            intro ⟨hPe, hrest⟩ hbx ca cb hpa hpb ha0 hcb
            have ha0C : a₀ ∈ cl C := (((parent_some_iff ca C).mp hpa).1).1 ha0
            have hxa0 : StateDirSCC D P x a₀ := (hPscc x (hc1C.1 hx) a₀).mp ha0C
            have hxb0 : StateDirSCC D P x b₀ :=
              ⟨stateDirReach_trans hxa0.1 ⟨.cons e hsrc hdst (.nil b₀), hPe, trivial⟩,
               stateDirReach_trans ⟨rest, hrest⟩ hbx⟩
            have hb0C : b₀ ∈ cl C := (hPscc x (hc1C.1 hx) b₀).mpr hxb0
            have hb0_ss : cl (leafFn b₀) ⊂ cl C := by
              rw [cl_leaf]
              exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hb0C,
                fun he => by rw [← he] at h2C; simp at h2C⟩
            obtain ⟨cm, hpm, hbm⟩ := exists_child_of_ssubset (leafFn b₀) C hb0_ss
            rw [cl_leaf] at hbm
            have hb0m : b₀ ∈ cl cm := Finset.singleton_subset_iff.mp hbm
            have htail := ih hrest hbx cm cb hpm hpb hb0m hcb
            refine Relation.ReflTransGen.head ?_ htail
            refine ⟨hpa, hpm,
              { x := D.src e, y := D.dst e, weight := D.len e,
                weight_nonneg := D.len_nonneg e, certified := D.arc_feasible e },
              mem_allArcLinks D e, hPle e hPe, Or.inl ⟨?_, ?_⟩⟩
            · dsimp only [isAncFn]; rw [cl_leaf, hsrc]; exact Finset.singleton_subset_iff.mpr ha0
            · dsimp only [isAncFn]; rw [cl_leaf, hdst]; exact Finset.singleton_subset_iff.mpr hb0m
        exact hwalk_conn w hw hret c1 c2 hp1 hp2 hx hy },
    rfl, fun r a hr har => by
      dsimp only [isAncFn] at har
      by_contra hne
      have hss : cl r ⊂ cl a := Finset.ssubset_iff_subset_ne.mpr ⟨har, fun he => hne (cl_inj he.symm)⟩
      exact (parent_none_iff r).mp hr a hss⟩

/-- Construct an `OrderedHierarchy D` from any `LaminarSpec D c0`. -/
noncomputable def buildLaminarHierarchy {phys : Multigraph} {D : StateGraph phys} {c0 : ℝ}
    (L : LaminarSpec D c0) : OrderedHierarchy D :=
  (buildLaminarHierarchyWithRoot L).val

end LaminarHierarchy

/-! ## Section 2: `LocalHierarchyResult` Bundle and Small-Branch Construction (`N ≤ 2 * (L N)^4`) -/

/-- Monadic bind preserving the equality `a = c.val` in the continuation. -/
def _root_.SSSP.Model.Comp.bindWith {α β : Type} (c : Comp α) (f : (a : α) → a = c.val → Comp β) : Comp β :=
  let next := f c.val rfl
  ⟨next.val, c.trace ++ next.trace⟩

@[simp] theorem _root_.SSSP.Model.Comp.bindWith_val {α β : Type} (c : Comp α) (f : (a : α) → a = c.val → Comp β) :
    (c.bindWith f).val = (f c.val rfl).val := rfl

@[simp] theorem _root_.SSSP.Model.Comp.bindWith_cost {α β : Type} (c : Comp α) (f : (a : α) → a = c.val → Comp β) :
    (c.bindWith f).cost = c.cost + (f c.val rfl).cost := List.length_append

/-- Output of Algorithm 3 (`constructLocal`, Lemma 5.10 `lem:base`) for a positive connected
multigraph `G`. -/
structure LocalHierarchyResult (G : PosGraph) where
  D : StateGraph G.toMultigraph
  N_le : D.N ≤ 4 * G.n
  copies_per_vertex_le : ∀ v : Fin G.n, (Finset.univ.filter fun x : Fin D.N => D.proj x = v).card ≤ 4
  M_le : D.M ≤ 8 * G.m + 2 * G.n
  H : OrderedHierarchy D
  c0_eq : H.c0 = 2
  isAnc_root : ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r
  nativeEntry : Fin G.n → Fin D.N
  nativeEntry_proj : ∀ v : Fin G.n, D.proj (nativeEntry v) = v
  geodesic_realized : ∀ (s t : Fin G.n) (p : G.toMultigraph.Walk s t),
    (∀ q : G.toMultigraph.Walk s t, p.len ≤ q.len) →
    ∃ x : Fin D.N, D.proj x = t ∧ ∃ q : D.Walk (nativeEntry s) x, q.len = p.len

section SmallBranch

variable (G : PosGraph)

/-- Single-copy bidirected state graph of `G` (`N = G.n`, `M = 2 * G.m`, `proj = id`). -/
def singleCopyStateGraph : StateGraph G.toMultigraph where
  N := G.n
  M := 2 * G.m
  src := fun i => if h : i.val < G.m then G.u ⟨i.val, h⟩ else G.v ⟨i.val - G.m, by omega⟩
  dst := fun i => if h : i.val < G.m then G.v ⟨i.val, h⟩ else G.u ⟨i.val - G.m, by omega⟩
  len := fun i => if h : i.val < G.m then G.w ⟨i.val, h⟩ else G.w ⟨i.val - G.m, by omega⟩
  len_nonneg := fun i => by split_ifs <;> exact G.w_nonneg _
  proj := id
  arc_feasible := fun i => by
    dsimp only [id]
    split_ifs with h
    · have := G.toMultigraph.dist_le_walk (.cons ⟨i.val, h⟩ (Or.inl ⟨rfl, rfl⟩) (.nil _))
      simpa [Multigraph.Walk.len] using this
    · have := G.toMultigraph.dist_le_walk (.cons ⟨i.val - G.m, by omega⟩ (Or.inr ⟨rfl, rfl⟩) (.nil _))
      simpa [Multigraph.Walk.len] using this
  outAdj := fun x =>
    (List.finRange (2 * G.m)).filter fun i =>
      decide ((if h : i.val < G.m then G.u ⟨i.val, h⟩ else G.v ⟨i.val - G.m, by omega⟩) = x)
  outAdj_mem := fun _ _ => by simp
  outAdj_nodup := fun _ => (List.nodup_finRange _).filter _
  outAdj_sum_len := by
    classical
    let sfn : Fin (2 * G.m) → Fin G.n := fun i =>
      if h : i.val < G.m then G.u ⟨i.val, h⟩ else G.v ⟨i.val - G.m, by omega⟩
    have hcount : ∀ x : Fin G.n,
        ((List.finRange (2 * G.m)).filter fun i => decide (sfn i = x)).length =
        ∑ i : Fin (2 * G.m), if sfn i = x then 1 else 0 := by
      intro x
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      rw [show ((List.finRange _).filter _).toFinset =
        Finset.univ.filter (fun i : Fin (2 * G.m) => sfn i = x) by ext i; simp]
      rw [Finset.card_filter]
    change ∑ x : Fin G.n, ((List.finRange (2 * G.m)).filter fun i => decide (sfn i = x)).length = 2 * G.m
    simp_rw [hcount]; rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]

/-- Lift any physical walk in `G` to a walk of equal length in `singleCopyStateGraph G`. -/
noncomputable def liftWalkToSingleCopy : ∀ {s t : Fin G.n} (p : G.toMultigraph.Walk s t),
    { q : (singleCopyStateGraph G).Walk s t //
      q.len = p.len ∧ ∀ (leW : ℝ → Prop), (∀ e ∈ p.edgeList, leW (G.w e)) →
        StateWalkAllArcs (fun i => leW ((singleCopyStateGraph G).len i)) q }
  | _, _, .nil s => ⟨@StateGraph.Walk.nil _ (singleCopyStateGraph G) s, rfl, fun _ _ => trivial⟩
  | x, _, @Multigraph.Walk.cons _ _ y _ e hstep rest => by
    classical
    obtain ⟨q, hqlen, hqall⟩ := liftWalkToSingleCopy rest
    by_cases hdir : G.u e = x ∧ G.v e = y
    · let idx : Fin (singleCopyStateGraph G).M := ⟨e.val, by change e.val < 2 * G.m; omega⟩
      have hsrc : (singleCopyStateGraph G).src idx = x := by
        simp [singleCopyStateGraph, idx, e.isLt, hdir.1]
      have hdst : (singleCopyStateGraph G).dst idx = y := by
        simp [singleCopyStateGraph, idx, e.isLt, hdir.2]
      have hlen : (singleCopyStateGraph G).len idx = G.w e := by
        simp [singleCopyStateGraph, idx, e.isLt]
      exact ⟨StateGraph.Walk.cons idx hsrc hdst q,
        by simp [StateGraph.Walk.len, Multigraph.Walk.len, hlen, hqlen],
        fun leW hall =>
          ⟨by dsimp only; rw [hlen]; exact hall e List.mem_cons_self,
           hqall leW fun f hf => hall f (List.mem_cons_of_mem _ hf)⟩⟩
    · have hrev : G.u e = y ∧ G.v e = x := hstep.resolve_left hdir
      let idx : Fin (singleCopyStateGraph G).M := ⟨e.val + G.m, by change e.val + G.m < 2 * G.m; omega⟩
      have hnot : ¬ (e.val + G.m < G.m) := by omega
      have hsrc : (singleCopyStateGraph G).src idx = x := by
        simp [singleCopyStateGraph, idx, hnot, hrev.2]
      have hdst : (singleCopyStateGraph G).dst idx = y := by
        simp [singleCopyStateGraph, idx, hnot, hrev.1]
      have hlen : (singleCopyStateGraph G).len idx = G.w e := by
        simp [singleCopyStateGraph, idx, hnot]
      exact ⟨StateGraph.Walk.cons idx hsrc hdst q,
        by simp [StateGraph.Walk.len, Multigraph.Walk.len, hlen, hqlen],
        fun leW hall =>
          ⟨by dsimp only; rw [hlen]; exact hall e List.mem_cons_self,
           hqall leW fun f hf => hall f (List.mem_cons_of_mem _ hf)⟩⟩

/-- Project a walk in `singleCopyStateGraph G` back to a physical walk in `G`. -/
def projectSingleCopyWalk : ∀ {s t : Fin G.n} (q : (singleCopyStateGraph G).Walk s t),
    { p : G.toMultigraph.Walk s t //
      ∀ (leW : ℝ → Prop), StateWalkAllArcs (fun i => leW ((singleCopyStateGraph G).len i)) q →
        ∀ e ∈ p.edgeList, leW (G.w e) }
  | _, _, .nil s => ⟨Multigraph.Walk.nil s, fun _ _ _ he => absurd he List.not_mem_nil⟩
  | x, _, .cons idx hsrc hdst rest =>
    let ⟨p, hpall⟩ := projectSingleCopyWalk rest
    if h : idx.val < G.m then
      let e : Fin G.m := ⟨idx.val, h⟩
      have hst : G.toMultigraph.EdgeStep x _ e := by
        left
        refine ⟨?_, ?_⟩
        · simpa [singleCopyStateGraph, h] using hsrc
        · simpa [singleCopyStateGraph, h] using hdst
      have hlen : (singleCopyStateGraph G).len idx = G.w e := by simp [singleCopyStateGraph, h, e]
      ⟨Multigraph.Walk.cons e hst p, fun leW ⟨h1, h2⟩ f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · rwa [← hlen]
        · exact hpall leW h2 f hf'⟩
    else
      let e : Fin G.m := ⟨idx.val - G.m, by have := idx.isLt; change idx.val < 2 * G.m at this; omega⟩
      have hst : G.toMultigraph.EdgeStep x _ e := by
        right
        refine ⟨?_, ?_⟩
        · simpa [singleCopyStateGraph, h] using hdst
        · simpa [singleCopyStateGraph, h] using hsrc
      have hlen : (singleCopyStateGraph G).len idx = G.w e := by simp [singleCopyStateGraph, h, e]
      ⟨Multigraph.Walk.cons e hst p, fun leW ⟨h1, h2⟩ f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · rwa [← hlen]
        · exact hpall leW h2 f hf'⟩

/-- In `singleCopyStateGraph G`, `StateDirSCC` at any downward-closed threshold `leW` with `leW 0`
is equivalent to `leW (b_T T x y)` for an MST `T`! -/
theorem singleCopy_scc_iff_b_T (T : SpanningTree G.toMultigraph) (hmst : T.IsMST)
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (x y : Fin G.n) :
    StateDirSCC (singleCopyStateGraph G) (fun i => leW ((singleCopyStateGraph G).len i)) x y ↔
      leW (b_T T x y) := by
  constructor
  · rintro ⟨⟨q, hq⟩, _⟩
    obtain ⟨p, hp⟩ := projectSingleCopyWalk G q
    have hmax : leW p.maxEdge := by
      by_cases hnil : p.edgeList = []
      · have h0 : p.maxEdge = 0 := by
          cases p with
          | nil _ => rfl
          | cons _ _ _ => simp [Multigraph.Walk.edgeList] at hnil
        rw [h0]; exact hle0
      · obtain ⟨e, he, hwe⟩ := walk_exists_edge_eq_maxEdge p hnil
        rw [hwe]; exact hp leW hq e he
    exact hdown (mst_bottleneck_le hmst p) hmax
  · intro hbt
    have hreach : ∀ a b : Fin G.n, leW (b_T T a b) →
        StateDirReach (singleCopyStateGraph G) (fun i => leW ((singleCopyStateGraph G).len i)) a b := by
      intro a b hab
      obtain ⟨q, _, hqall⟩ := liftWalkToSingleCopy G (treePath T a b)
      refine ⟨q, hqall leW fun e he => hdown (walk_w_le_maxEdge_of_mem_edgeList (treePath T a b) he) hab⟩
    exact ⟨hreach x y hbt, hreach y x (by rwa [b_T_comm])⟩

/-- Exact MST merge hierarchy (`c0 = 2`) on `singleCopyStateGraph G` via `buildLaminarHierarchyWithRoot`. -/
noncomputable def exactMSTHierarchyWithRoot (T : SpanningTree G.toMultigraph) (hmst : T.IsMST) :
    { H : OrderedHierarchy (singleCopyStateGraph G) //
      H.c0 = 2 ∧ ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r } := by
  classical
  let Wset : Finset ℝ := T.edges.image G.w
  let compLe : ℝ → Fin G.n → Finset (Fin G.n) := fun w x =>
    Finset.univ.filter fun y => b_T T x y ≤ w
  let compLt : ℝ → Fin G.n → Finset (Fin G.n) := fun w x =>
    Finset.univ.filter fun y => b_T T x y < w
  let leafCl : Finset (Finset (Fin G.n)) := Finset.univ.image fun x : Fin G.n => ({x} : Finset (Fin G.n))
  let mergeCl : Finset (Finset (Fin G.n)) :=
    Wset.biUnion fun w =>
      (Finset.univ.image (compLe w)).filter fun C =>
        ∃ x ∈ C, ∃ y ∈ C, b_T T x y = w
  let clusters : Finset (Finset (Fin G.n)) := leafCl ∪ mergeCl
  have hcomp_eq_of_mem : ∀ w x y, y ∈ compLe w x → compLe w y = compLe w x := by
    intro w x y hy
    have hxy : b_T T x y ≤ w := (Finset.mem_filter.mp hy).2
    ext z
    simp only [compLe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hyz; exact (b_T_triangle T x y z).trans (max_le hxy hyz)
    · intro hxz; exact (b_T_triangle T y x z).trans (max_le (by rwa [b_T_comm]) hxz)
  have hmerge_spec : ∀ C ∈ mergeCl,
      ∃ w ∈ Wset, (∀ x ∈ C, compLe w x = C) ∧ (∃ x ∈ C, ∃ y ∈ C, b_T T x y = w) := by
    intro C hC
    simp only [mergeCl, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hC
    obtain ⟨w, hw, ⟨x0, rfl⟩, hex⟩ := hC
    exact ⟨w, hw, fun x hx => hcomp_eq_of_mem w x0 x hx, hex⟩
  have hmerge_w_unique : ∀ {C : Finset (Fin G.n)} {w1 w2 : ℝ},
      (∀ x ∈ C, compLe w1 x = C) → (∃ x ∈ C, ∃ y ∈ C, b_T T x y = w1) →
      (∀ x ∈ C, compLe w2 x = C) → (∃ x ∈ C, ∃ y ∈ C, b_T T x y = w2) →
      w1 = w2 := by
    intro C w1 w2 h1 e1 h2 e2
    obtain ⟨x1, hx1, y1, hy1, hbt1⟩ := e1
    obtain ⟨x2, hx2, y2, hy2, hbt2⟩ := e2
    have hle1 : w1 ≤ w2 := by
      rw [← h2 x1 hx1] at hy1; have := (Finset.mem_filter.mp hy1).2; linarith
    have hle2 : w2 ≤ w1 := by
      rw [← h1 x2 hx2] at hy2; have := (Finset.mem_filter.mp hy2).2; linarith
    linarith
  have hW_pos : ∀ w ∈ Wset, 0 < w := by
    intro w hw; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hw; exact G.w_pos e
  let heightFn : Finset (Fin G.n) → ℝ := fun C =>
    if h : C ∈ mergeCl then (hmerge_spec C h).choose else 0
  have hheight_eq : ∀ {C : Finset (Fin G.n)} (hC : C ∈ mergeCl) {w : ℝ},
      (∀ x ∈ C, compLe w x = C) → (∃ x ∈ C, ∃ y ∈ C, b_T T x y = w) → heightFn C = w := by
    intro C hC w h1 e1
    dsimp only [heightFn]; rw [dif_pos hC]
    have hsp := (hmerge_spec C hC).choose_spec
    exact hmerge_w_unique hsp.2.1 hsp.2.2 h1 e1
  have hmem_merge_of_card2 : ∀ C ∈ clusters, 2 ≤ C.card → C ∈ mergeCl := by
    intro C hC h2
    rcases Finset.mem_union.mp hC with hl | hm
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hl; simp at h2
    · exact hm
  have hcompLt_mem : ∀ (W : ℝ) (x : Fin G.n), 0 < W → compLt W x ∈ clusters := by
    intro W x hW
    by_cases h1 : (compLt W x).card ≤ 1
    · have hx : x ∈ compLt W x := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [b_T_self]; exact hW⟩
      have heq : compLt W x = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => by
        by_contra hne
        have h2 := Finset.one_lt_card.mpr ⟨x, hx, y, hy, Ne.symm hne⟩; omega⟩
      rw [heq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    · have h2 : 1 < (compLt W x).card := by omega
      obtain ⟨a0, ha0, b0, hb0, hab0⟩ := Finset.one_lt_card.mp h2
      let pairs := (compLt W x) ×ˢ (compLt W x)
      have hpne : pairs.Nonempty := ⟨(a0, b0), Finset.mem_product.mpr ⟨ha0, hb0⟩⟩
      obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ := pairs.exists_max_image (fun p => b_T T p.1 p.2) hpne
      set w := b_T T a b
      have hw_pos : 0 < w := by
        have hne_list : (treePath T a0 b0).edgeList ≠ [] := by
          cases h : treePath T a0 b0 with
          | nil _ => exact absurd rfl hab0
          | cons _ _ _ => simp [Multigraph.Walk.edgeList]
        obtain ⟨e0, he0, hwe0⟩ := walk_exists_edge_eq_maxEdge (treePath T a0 b0) hne_list
        have h0le : b_T T a0 b0 ≤ w := hab_max (a0, b0) (Finset.mem_product.mpr ⟨ha0, hb0⟩)
        have hpos0 : 0 < b_T T a0 b0 := by
          change 0 < (treePath T a0 b0).maxEdge; rw [hwe0]; exact G.w_pos e0
        linarith
      have hab_ne : a ≠ b := by
        intro he; have : b_T T a b = 0 := by rw [he, b_T_self]
        linarith
      have hw_in_Wset : w ∈ Wset := by
        have hne_list : (treePath T a b).edgeList ≠ [] := by
          cases h : treePath T a b with
          | nil _ => exact absurd rfl hab_ne
          | cons _ _ _ => simp [Multigraph.Walk.edgeList]
        obtain ⟨e, he, hwe⟩ := walk_exists_edge_eq_maxEdge (treePath T a b) hne_list
        have heT : e ∈ T.edges := (walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T a b) e he
        exact Finset.mem_image.mpr ⟨e, heT, hwe.symm⟩
      have ha_lt : b_T T x a < W := (Finset.mem_filter.mp (Finset.mem_product.mp hab_mem).1).2
      have hb_lt : b_T T x b < W := (Finset.mem_filter.mp (Finset.mem_product.mp hab_mem).2).2
      have hw_lt : w < W := by
        calc w = b_T T a b := rfl
          _ ≤ max (b_T T a x) (b_T T x b) := b_T_triangle T a x b
          _ = max (b_T T x a) (b_T T x b) := by rw [b_T_comm T a x]
          _ < W := max_lt ha_lt hb_lt
      have heq : compLt W x = compLe w x := by
        ext z
        simp only [compLt, compLe, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hz
          have hx_in : x ∈ compLt W x := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [b_T_self]; exact hW⟩
          have hz_in : z ∈ compLt W x := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
          exact hab_max (x, z) (Finset.mem_product.mpr ⟨hx_in, hz_in⟩)
        · intro hz; exact lt_of_le_of_lt hz hw_lt
      refine Finset.mem_union_right _ ?_
      simp only [mergeCl, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨w, hw_in_Wset, ⟨x, heq.symm⟩, a, (Finset.mem_product.mp hab_mem).1,
        b, (Finset.mem_product.mp hab_mem).2, rfl⟩
  refine buildLaminarHierarchyWithRoot (D := singleCopyStateGraph G) (c0 := 2)
    { c0_ge_one := by norm_num
      clusters := clusters
      nonempty_mem := ?_
      singleton_mem := fun x => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
      laminar := ?_
      height := heightFn
      height_pos := ?_
      height_mono := ?_
      subclusters_lt_scc := ?_
      cluster_conn_scc := ?_
      roots_global_scc := ?_ }
  · intro C hC
    rcases Finset.mem_union.mp hC with hl | hm
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hl; exact Finset.singleton_nonempty x
    · obtain ⟨_, _, _, x, hx, _⟩ := hmerge_spec C hm; exact ⟨x, hx⟩
  · intro A hA B hB
    rcases Finset.mem_union.mp hA with hlA | hmA
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hlA
      by_cases hx : x ∈ B
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hx))
      · exact Or.inl (Finset.disjoint_singleton_left.mpr hx)
    · rcases Finset.mem_union.mp hB with hlB | hmB
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hlB
        by_cases hy : y ∈ A
        · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hy))
        · exact Or.inl (Finset.disjoint_singleton_right.mpr hy)
      · by_cases hdisj : Disjoint A B
        · exact Or.inl hdisj
        · rw [Finset.not_disjoint_iff] at hdisj
          obtain ⟨z, hzA, hzB⟩ := hdisj
          obtain ⟨wA, _, hAeq, _⟩ := hmerge_spec A hmA
          obtain ⟨wB, _, hBeq, _⟩ := hmerge_spec B hmB
          rw [← hAeq z hzA, ← hBeq z hzB]
          rcases le_total wA wB with hle | hle
          · right; left; intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans hle⟩
          · right; right; intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans hle⟩
  · intro C hC h2
    have hm := hmem_merge_of_card2 C hC h2
    dsimp only [heightFn]; rw [dif_pos hm]
    exact hW_pos _ (hmerge_spec C hm).choose_spec.1
  · intro A hA B hB h2A hAB
    have hmA := hmem_merge_of_card2 A hA h2A
    have hltAB : A.card < B.card := Finset.card_lt_card hAB
    have hmB := hmem_merge_of_card2 B hB (le_trans h2A (le_of_lt hltAB))
    obtain ⟨wA, _, hAeq, x, hxA, y, hyA, hbtA⟩ := hmerge_spec A hmA
    obtain ⟨wB, _, hBeq, xB, hxB, yB, hyB, hbtB⟩ := hmerge_spec B hmB
    rw [hheight_eq hmA hAeq ⟨x, hxA, y, hyA, hbtA⟩, hheight_eq hmB hBeq ⟨xB, hxB, yB, hyB, hbtB⟩]
    have hxB' : x ∈ B := hAB.1 hxA
    have hyB' : y ∈ B := hAB.1 hyA
    rw [← hBeq x hxB'] at hyB'
    have := (Finset.mem_filter.mp hyB').2
    linarith
  · intro C hC h2 x hx y hy
    change Fin G.n at x y
    have hm := hmem_merge_of_card2 C hC h2
    obtain ⟨w, hw, hCeq, a, ha, b, hb, hbt⟩ := hmerge_spec C hm
    have hh : heightFn C = w := hheight_eq hm hCeq ⟨a, ha, b, hb, hbt⟩
    rw [hh]
    have hscc_iff := singleCopy_scc_iff_b_T G T hmst (leW := (· < w)) (hW_pos w hw) (fun h1 h2 => lt_of_le_of_lt h1 h2) x y
    rw [hscc_iff]
    constructor
    · rintro ⟨M, hM, hMC, hxM, hyM⟩
      by_cases hM2 : 2 ≤ M.card
      · have hmM := hmem_merge_of_card2 M hM hM2
        obtain ⟨wM, _, hMeq, _, _, _, _, _⟩ := hmerge_spec M hmM
        have hwM_lt : wM < w := by
          by_contra hge; push Not at hge
          have hsub : C ⊆ M := by
            rw [← hCeq x hx, ← hMeq x hxM]
            intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hge⟩
          exact (Finset.ssubset_iff_subset_ne.mp hMC).2 (Finset.Subset.antisymm hMC.1 hsub)
        rw [← hMeq x hxM] at hyM
        exact lt_of_le_of_lt (Finset.mem_filter.mp hyM).2 hwM_lt
      · have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨x, hxM⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : M.card = 1)
        have hxy : x = y := by
          rw [hz] at hxM hyM
          exact (Finset.mem_singleton.mp hxM).trans (Finset.mem_singleton.mp hyM).symm
        rw [hxy, b_T_self]; exact hW_pos w hw
    · intro hlt
      refine ⟨compLt w x, hcompLt_mem w x (hW_pos w hw), ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [b_T_self]; exact hW_pos w hw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        rw [← hCeq x hx]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_of_lt (Finset.mem_filter.mp hz).2⟩
      · intro heq
        have ha' : a ∈ compLt w x := heq ▸ ha
        have hb' : b ∈ compLt w x := heq ▸ hb
        have hax : b_T T x a < w := (Finset.mem_filter.mp ha').2
        have hbx : b_T T x b < w := (Finset.mem_filter.mp hb').2
        have h1 : b_T T a b ≤ max (b_T T a x) (b_T T x b) := b_T_triangle T a x b
        rw [b_T_comm T a x] at h1
        have := max_lt hax hbx
        linarith
  · intro C hC h2
    have hm := hmem_merge_of_card2 C hC h2
    obtain ⟨w, hw, hCeq, a, ha, b, hb, hbt⟩ := hmerge_spec C hm
    have hh : heightFn C = w := hheight_eq hm hCeq ⟨a, ha, b, hb, hbt⟩
    rw [hh]
    refine ⟨fun i => (singleCopyStateGraph G).len i ≤ w, fun i hi => by linarith [hW_pos w hw], ?_⟩
    intro x hx y
    change Fin G.n at x y
    have hscc_iff := singleCopy_scc_iff_b_T G T hmst (leW := (· ≤ w)) (le_of_lt (hW_pos w hw)) (fun h1 h2 => le_trans h1 h2) x y
    rw [hscc_iff, ← hCeq x hx]
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩⟩
  · intro x y
    change Fin G.n at x y
    constructor
    · intro _
      refine ⟨?_, ?_⟩
      · obtain ⟨p⟩ := G.connected x y
        obtain ⟨q, _, hq⟩ := liftWalkToSingleCopy G p
        exact ⟨q, hq (fun _ => True) (fun _ _ => trivial)⟩
      · obtain ⟨p⟩ := G.connected y x
        obtain ⟨q, _, hq⟩ := liftWalkToSingleCopy G p
        exact ⟨q, hq (fun _ => True) (fun _ _ => trivial)⟩
    · intro _
      by_cases h1 : G.n ≤ 1
      · have hxy : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
        subst hxy
        exact ⟨{x}, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩),
          Finset.mem_singleton_self x, Finset.mem_singleton_self x⟩
      · have hWne : Wset.Nonempty := by
          obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp (by rw [Finset.card_fin]; omega : 1 < (Finset.univ : Finset (Fin G.n)).card)
          have hne_l : (treePath T u v).edgeList ≠ [] := by
            cases h : treePath T u v with | nil _ => exact absurd rfl huv | cons _ _ _ => simp [Multigraph.Walk.edgeList]
          obtain ⟨e, he, _⟩ := walk_exists_edge_eq_maxEdge (treePath T u v) hne_l
          exact ⟨G.w e, Finset.mem_image.mpr ⟨e, (walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T u v) e he, rfl⟩⟩
        obtain ⟨wmax, hwmax, hmax⟩ := Wset.exists_max_image id hWne
        obtain ⟨eStar, heStarT, heStarW⟩ := Finset.mem_image.mp hwmax
        have hall : compLe wmax x = Finset.univ := by
          ext z; simp only [compLe, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases hxz : x = z
          · subst hxz; rw [b_T_self]; exact le_of_lt (hW_pos wmax hwmax)
          · have hne_l : (treePath T x z).edgeList ≠ [] := by
              cases h : treePath T x z with | nil _ => exact absurd rfl hxz | cons _ _ _ => simp [Multigraph.Walk.edgeList]
            obtain ⟨e, he, hwe⟩ := walk_exists_edge_eq_maxEdge (treePath T x z) hne_l
            have heT : e ∈ T.edges := (walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T x z) e he
            change (treePath T x z).maxEdge ≤ wmax
            rw [hwe]
            exact hmax (G.w e) (Finset.mem_image.mpr ⟨e, heT, rfl⟩)
        have huniv_mem : (Finset.univ : Finset (Fin G.n)) ∈ mergeCl := by
          simp only [mergeCl, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨wmax, hwmax, ⟨x, hall⟩, G.u eStar, G.v eStar, ?_⟩
          rw [b_T_of_edge T heStarT (Or.inl ⟨rfl, rfl⟩), heStarW]
        exact ⟨Finset.univ, Finset.mem_union_right _ huniv_mem, Finset.mem_univ x, Finset.mem_univ y⟩

/-- Small-branch construction (`N ≤ 2 * (L N)^4`) in `Comp`, running in `O(m + N)` ops. -/
noncomputable def constructLocalSmall : Comp (LocalHierarchyResult G) :=
  (buildMST G.toMultigraph G.connected G.n_pos).bindWith fun T hT =>
    Comp.bind (Comp.emitN .realCompare (4 * G.n * L G.n) ()) fun _ =>
      Comp.bind (Comp.emitN .arrayWrite (8 * G.m + 8 * G.n) ()) fun _ =>
        let hr := exactMSTHierarchyWithRoot G T (hT ▸ buildMST_isMST G.toMultigraph G.connected G.n_pos)
        Comp.pure
          { D := singleCopyStateGraph G
            N_le := by change G.n ≤ 4 * G.n; omega
            copies_per_vertex_le := fun v => by
              have hle1 : (Finset.univ.filter fun x : Fin (singleCopyStateGraph G).N =>
                  (singleCopyStateGraph G).proj x = v).card ≤ 1 :=
                Finset.card_le_one.mpr fun a ha b hb =>
                  (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
              omega
            M_le := by change 2 * G.m ≤ 8 * G.m + 2 * G.n; omega
            H := hr.val
            c0_eq := hr.property.1
            isAnc_root := hr.property.2
            nativeEntry := id
            nativeEntry_proj := fun _ => rfl
            geodesic_realized := fun s t p _ =>
              let ⟨q, hqlen, _⟩ := liftWalkToSingleCopy G p
              ⟨t, rfl, q, hqlen⟩ }

theorem constructLocalSmall_cost_le (hsmall : G.n ≤ 2 * (L G.n) ^ 4) :
    ((constructLocalSmall G).cost : ℝ) ≤ 30000 * ((G.m : ℝ) + (G.n : ℝ)) := by
  have hN_le : G.n ≤ 2 ^ 1024 := bounded_L4_le G.n hsmall
  have hpow2 : 2 ^ 1025 = 2 ^ 1024 + 2 ^ 1024 := by
    rw [show (1025 : ℕ) = 1024 + 1 by norm_num, pow_succ]; omega
  have hL_le : L G.n ≤ 1025 := by
    unfold L
    apply Nat.clog_le_of_le_pow
    have h1 : 2 ≤ 2 ^ 1024 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 1024 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have htau_le : tau G.n ≤ 6 := by
    unfold tau
    have hN16 : (G.n : ℝ) + 16 ≤ (2 : ℝ) ^ (1025 : ℕ) := by
      have h16 : 16 ≤ 2 ^ 1024 := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ 1024 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      have hnat : G.n + 16 ≤ 2 ^ 1025 := by omega
      exact_mod_cast hnat
    have h1 : Real.logb 2 ((G.n : ℝ) + 16) ≤ 1025 := by
      calc Real.logb 2 ((G.n : ℝ) + 16)
          ≤ Real.logb 2 ((2 : ℝ) ^ (1025 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by have : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _; linarith) hN16
        _ = 1025 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    have hpos1 : 0 < Real.logb 2 ((G.n : ℝ) + 16) := by linarith [logb_two_ge_four G.n]
    have h2 : Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16)) ≤ 11 := by
      calc Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16))
          ≤ Real.logb 2 ((2 : ℝ) ^ (11 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos1 (by linarith [show (2 : ℝ) ^ (11 : ℕ) = 2048 by norm_num])
        _ = 11 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    have hpos2 : 0 < Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16)) := by linarith [logb_logb_two_ge_two G.n]
    have h3 : Real.logb 2 (Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16))) ≤ 4 := by
      calc Real.logb 2 (Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 16)))
          ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos2 (by linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num])
        _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    linarith
  have hmst := buildMST_cost G.toMultigraph G.connected G.n_pos
  unfold constructLocalSmall
  simp only [Comp.bindWith_cost, Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  push_cast
  have hL_R : (L G.n : ℝ) ≤ 1025 := by exact_mod_cast hL_le
  have hn0 : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  clear hN_le hpow2 hL_le hsmall
  nlinarith

end SmallBranch

/-! ## Section 3: General Branch (`N > 2 * (L N)^4`) — Local Scales, Alignment, Grids, Tiny `Y`, and Hierarchy -/

section GeneralBranch

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

/-! ### 3.1 Converting `RadialParams` to `StateGraph G.toMultigraph` -/

noncomputable def localStateEquiv
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    StateVertex (localRadialParams G T D) ≃
      Fin (Fintype.card (StateVertex (localRadialParams G T D))) := by
  classical exact Fintype.equivFin _

noncomputable def localArcList
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    List (StateVertex (localRadialParams G T D) ×
          StateVertex (localRadialParams G T D) ×
          ArcKind (reducedGraph G T).m) :=
  ((localRadialParams G T D).card_stateArcs_le).choose.toList

theorem mem_localArcList_iff
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (x y : StateVertex (localRadialParams G T D)) (k : ArcKind (reducedGraph G T).m) :
    (x, y, k) ∈ localArcList G T D ↔ (localRadialParams G T D).HasArc x y k := by
  unfold localArcList
  rw [Finset.mem_toList]
  exact ((localRadialParams G T D).card_stateArcs_le).choose_spec.1 x y k

theorem localArcList_length_le
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (localArcList G T D).length ≤ 8 * G.m + 2 * G.n := by
  unfold localArcList
  rw [Finset.length_toList]
  have h1 := ((localRadialParams G T D).card_stateArcs_le).choose_spec.2
  have hm_le : (reducedGraph G T).m ≤ G.m := by
    change (reducedEdgeList G T).length ≤ G.m
    calc (reducedEdgeList G T).length
        ≤ (List.finRange G.m).length := List.length_filter_le _ _
      _ = G.m := List.length_finRange
  change _ ≤ 8 * (reducedGraph G T).m + 2 * G.n at h1
  omega

/-- The local radial state graph packaged as a `StateGraph G.toMultigraph`. -/
noncomputable def localStateGraph
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    StateGraph G.toMultigraph := by
  classical
  let P := localRadialParams G T D
  let eqv := localStateEquiv G T D
  let al := localArcList G T D
  exact
    { N := Fintype.card (StateVertex P)
      M := al.length
      src := fun i => eqv (al[i]).1
      dst := fun i => eqv (al[i]).2.1
      len := fun i => P.arcLen (al[i]).2.2
      len_nonneg := fun i => P.arcLen_nonneg _
      proj := fun u => P.statePhys (eqv.symm u)
      arc_feasible := fun i => by
        have hmem : al[i] ∈ localArcList G T D := List.getElem_mem i.isLt
        have harc : P.HasArc (al[i]).1 (al[i]).2.1 (al[i]).2.2 :=
          (mem_localArcList_iff G T D _ _ _).mp hmem
        let hwalk : P.StateWalk (al[i]).1 (al[i]).2.1 := .cons (al[i]).2.2 harc (.nil _)
        have hdist := G.toMultigraph.dist_le_walk (reducedWalkToOrig G T hwalk.project)
        rw [reducedWalkToOrig_len, hwalk.project_len] at hdist
        simp only [Equiv.symm_apply_apply]
        simpa [hwalk, RadialParams.StateWalk.len] using hdist
      outAdj := fun u => (List.finRange al.length).filter fun i => decide (eqv (al[i]).1 = u)
      outAdj_mem := fun u i => by
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      outAdj_nodup := fun _ => (List.nodup_finRange _).filter _
      outAdj_sum_len := by
        have hcount : ∀ u : Fin (Fintype.card (StateVertex P)),
            ((List.finRange al.length).filter fun i => decide (eqv (al[i]).1 = u)).length =
            ∑ i : Fin al.length, if eqv (al[i]).1 = u then 1 else 0 := by
          intro u
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          rw [show ((List.finRange _).filter _).toFinset =
            Finset.univ.filter (fun i : Fin al.length => eqv (al[i]).1 = u) by
            ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]]
          rw [Finset.card_filter]
        simp_rw [hcount]; rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_fin al.length }

@[simp] theorem localStateGraph_N
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (localStateGraph G T D).N = Fintype.card (StateVertex (localRadialParams G T D)) := rfl

@[simp] theorem localStateGraph_M
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (localStateGraph G T D).M = (localArcList G T D).length := rfl

noncomputable def radialWalkToStateGraph
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    ∀ {x y : StateVertex (localRadialParams G T D)}
      (w : (localRadialParams G T D).StateWalk x y),
      { q : (localStateGraph G T D).Walk (localStateEquiv G T D x) (localStateEquiv G T D y) //
        q.len = w.len ∧
        ∀ (leW : ℝ → Prop), (∀ a, a ≤ w.maxArcLen → leW a) →
          StateWalkAllArcs (fun i => leW ((localStateGraph G T D).len i)) q }
  | _, _, .nil x => ⟨@StateGraph.Walk.nil _ (localStateGraph G T D) (localStateEquiv G T D x), rfl, fun _ _ => trivial⟩
  | x, _, @RadialParams.StateWalk.cons _ _ _ y _ k harc rest => by
    classical
    obtain ⟨q, hqlen, hqall⟩ := radialWalkToStateGraph D rest
    have hmem : (x, y, k) ∈ localArcList G T D := (mem_localArcList_iff G T D x y k).mpr harc
    let idx : Fin (localStateGraph G T D).M :=
      ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩
    have heq : (localArcList G T D)[idx.val]'idx.isLt = (x, y, k) :=
      (List.getElem_of_mem hmem).choose_spec.choose_spec
    have hsrc : (localStateGraph G T D).src idx = localStateEquiv G T D x := by
      change localStateEquiv G T D ((localArcList G T D)[idx.val]'idx.isLt).1 = _; rw [heq]
    have hdst : (localStateGraph G T D).dst idx = localStateEquiv G T D y := by
      change localStateEquiv G T D ((localArcList G T D)[idx.val]'idx.isLt).2.1 = _; rw [heq]
    have hlen : (localStateGraph G T D).len idx = (localRadialParams G T D).arcLen k := by
      change (localRadialParams G T D).arcLen ((localArcList G T D)[idx.val]'idx.isLt).2.2 = _; rw [heq]
    refine ⟨StateGraph.Walk.cons idx hsrc hdst q, ?_, ?_⟩
    · simp only [StateGraph.Walk.len, RadialParams.StateWalk.len, hlen, hqlen]
    · intro leW hle
      refine ⟨by dsimp only; rw [hlen]; exact hle _ (le_max_left _ _), ?_⟩
      exact hqall leW fun a ha => hle a (ha.trans (le_max_right _ _))

noncomputable def stateGraphWalkToRadial
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    ∀ {a b : Fin (localStateGraph G T D).N} (q : (localStateGraph G T D).Walk a b),
      { w : (localRadialParams G T D).StateWalk
          ((localStateEquiv G T D).symm a) ((localStateEquiv G T D).symm b) //
        w.len = q.len ∧
        ∀ (leW : ℝ → Prop), leW 0 →
          StateWalkAllArcs (fun i => leW ((localStateGraph G T D).len i)) q →
          leW w.maxArcLen }
  | _, _, .nil a => ⟨RadialParams.StateWalk.nil _, rfl, fun _ h0 _ => h0⟩
  | a, _, @StateGraph.Walk.cons _ _ _ b _ idx hsrc hdst rest => by
    obtain ⟨w, hwlen, hwall⟩ := stateGraphWalkToRadial D rest
    let item := (localArcList G T D)[idx.val]'idx.isLt
    have hmem : item ∈ localArcList G T D := List.getElem_mem idx.isLt
    have harc0 : (localRadialParams G T D).HasArc item.1 item.2.1 item.2.2 :=
      (mem_localArcList_iff G T D _ _ _).mp hmem
    have hsrc' : localStateEquiv G T D item.1 = a := hsrc
    have hdst' : localStateEquiv G T D item.2.1 = b := hdst
    have ha_eq : item.1 = (localStateEquiv G T D).symm a := by
      apply (localStateEquiv G T D).injective
      exact hsrc'.trans ((localStateEquiv G T D).apply_symm_apply a).symm
    have hb_eq : item.2.1 = (localStateEquiv G T D).symm b := by
      apply (localStateEquiv G T D).injective
      exact hdst'.trans ((localStateEquiv G T D).apply_symm_apply b).symm
    have harc : (localRadialParams G T D).HasArc
        ((localStateEquiv G T D).symm a) ((localStateEquiv G T D).symm b) item.2.2 := by
      rwa [← ha_eq, ← hb_eq]
    refine ⟨RadialParams.StateWalk.cons item.2.2 harc w, ?_, ?_⟩
    · simp only [RadialParams.StateWalk.len, StateGraph.Walk.len, hwlen]; rfl
    · intro leW h0 ⟨h1, h2⟩
      have hr := hwall leW h0 h2
      simp only [RadialParams.StateWalk.maxArcLen]
      rcases le_total ((localRadialParams G T D).arcLen item.2.2) w.maxArcLen with h | h
      · rw [max_eq_right h]; exact hr
      · rw [max_eq_left h]; exact h1

/-- Exact equivalence between `StateDirSCC` on `localStateGraph G T D`, `DirThresholdSCC`, and `JoinConnected`. -/
theorem localStateGraph_scc_iff_join (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (x y : StateVertex (localRadialParams G T D)) :
    StateDirSCC (localStateGraph G T D) (fun i => leW ((localStateGraph G T D).len i))
      (localStateEquiv G T D x) (localStateEquiv G T D y) ↔
      JoinConnected G T D leW x y := by
  rw [threshold_join_iff_scc G T hmst D hle0 hdown x y]
  constructor
  · rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    obtain ⟨w1, hlen1, hw1⟩ := stateGraphWalkToRadial G T D q1
    obtain ⟨w2, hlen2, hw2⟩ := stateGraphWalkToRadial G T D q2
    have h1 := hw1 leW hle0 hq1
    have h2 := hw2 leW hle0 hq2
    clear hlen1 hlen2 hw1 hw2
    have hx : (localStateEquiv G T D).symm (localStateEquiv G T D x) = x := Equiv.symm_apply_apply _ x
    have hy : (localStateEquiv G T D).symm (localStateEquiv G T D y) = y := Equiv.symm_apply_apply _ y
    refine ⟨?_, ?_⟩
    · revert w1 h1; rw [hx, hy]; intro w1 h1; exact ⟨w1, h1⟩
    · revert w2 h2; rw [hx, hy]; intro w2 h2; exact ⟨w2, h2⟩
  · rintro ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    obtain ⟨q1, _, hq1⟩ := radialWalkToStateGraph G T D w1
    obtain ⟨q2, _, hq2⟩ := radialWalkToStateGraph G T D w2
    exact ⟨⟨q1, hq1 leW (fun a ha => hdown ha hw1)⟩, ⟨q2, hq2 leW (fun a ha => hdown ha hw2)⟩⟩

theorem localStateGraph_scc_iff_join' (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (u v : Fin (localStateGraph G T D).N) :
    StateDirSCC (localStateGraph G T D) (fun i => leW ((localStateGraph G T D).len i)) u v ↔
      JoinConnected G T D leW ((localStateEquiv G T D).symm u) ((localStateEquiv G T D).symm v) := by
  have h := localStateGraph_scc_iff_join G T hmst D hle0 hdown
    ((localStateEquiv G T D).symm u) ((localStateEquiv G T D).symm v)
  have hu : localStateEquiv G T D ((localStateEquiv G T D).symm u) = u := Equiv.apply_symm_apply _ u
  have hv : localStateEquiv G T D ((localStateEquiv G T D).symm v) = v := Equiv.apply_symm_apply _ v
  change StateDirSCC (localStateGraph G T D) (fun i => leW ((localStateGraph G T D).len i))
      (localStateEquiv G T D ((localStateEquiv G T D).symm u))
      (localStateEquiv G T D ((localStateEquiv G T D).symm v)) ↔ _ at h
  rwa [hu, hv] at h

/-! ### 3.2 Block Scale `s_U`, Alignment Cutoff `c = 10`, and Subthreshold Tiny Components `Y` -/

noncomputable def stateBlockScale
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (z : StateVertex (localRadialParams G T D)) : ℝ :=
  if (localRadialParams G T D).stateIsInward z = true then
    (localRadialParams G T D).stateBottom z
  else if (localRadialParams G T D).stateShell z = 0 then
    (localRadialParams G T D).stateBottom z
  else
    (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys z) *
      ((localRadialParams G T D).K : ℝ) ^ ((localRadialParams G T D).stateShell z - 1)

theorem stateBlockScale_nonneg
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (z : StateVertex (localRadialParams G T D)) :
    0 ≤ stateBlockScale G T D z := by
  let P := localRadialParams G T D
  have hanc_nn : 0 ≤ P.compAnchor (P.statePhys z) := by
    by_cases hp : 0 < P.coord (P.statePhys z)
    · exact le_of_lt (P.compAnchor_pos hp)
    · classical simp [RadialParams.compAnchor, hp]
  have hbot_nn : 0 ≤ P.stateBottom z := mul_nonneg hanc_nn (pow_nonneg (Nat.cast_nonneg _) _)
  unfold stateBlockScale
  split_ifs
  · exact hbot_nn
  · exact hbot_nn
  · exact mul_nonneg hanc_nn (pow_nonneg (Nat.cast_nonneg _) _)

theorem block_invariants
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {x y : StateVertex (localRadialParams G T D)}
    (h : (localRadialParams G T D).InSameBlock x y) :
    (localRadialParams G T D).stateIsInward x = (localRadialParams G T D).stateIsInward y ∧
    (localRadialParams G T D).stateShell x = (localRadialParams G T D).stateShell y ∧
    (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys x) =
      (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys y) ∧
    stateBlockScale G T D x = stateBlockScale G T D y := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨e, harc⟩ := hstep
    have hanc := (localRadialParams G T D).compAnchor_eq_of_nearEdge harc.1 harc.2.1
    have hph : (localRadialParams G T D).stateIsInward b = (localRadialParams G T D).stateIsInward c ∧
        (localRadialParams G T D).stateShell b = (localRadialParams G T D).stateShell c := by
      rcases harc.2.2 with ⟨hb, hc, hs⟩ | ⟨hb, hc, hs⟩
      · exact ⟨hb.trans hc.symm, hs⟩
      · have hbi : (localRadialParams G T D).stateIsInward b = false := by
          cases hk : b.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hb ⊢
        have hci : (localRadialParams G T D).stateIsInward c = false := by
          cases hk : c.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hc ⊢
        exact ⟨hbi.trans hci.symm, hs⟩
    have hbot : (localRadialParams G T D).stateBottom b = (localRadialParams G T D).stateBottom c := by
      unfold RadialParams.stateBottom
      change (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys b) * _ =
        (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys c) * _
      rw [hanc, hph.2]
    refine ⟨ih.1.trans hph.1, ih.2.1.trans hph.2, ih.2.2.1.trans hanc, ?_⟩
    rw [ih.2.2.2]
    unfold stateBlockScale
    rw [hph.1, hph.2, hbot, hanc]

theorem block_statePhys_inj
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {x y : StateVertex (localRadialParams G T D)}
    (h : (localRadialParams G T D).InSameBlock x y)
    (hp : (localRadialParams G T D).statePhys x = (localRadialParams G T D).statePhys y) :
    x = y := by
  obtain ⟨hin, hsh, _, _⟩ := block_invariants G T D h
  apply Subtype.ext; apply Prod.ext; exact hp
  rcases x with ⟨⟨vx, kx⟩, hvx⟩
  rcases y with ⟨⟨vy, ky⟩, hvy⟩
  change vx = vy at hp; subst hp
  simp only [stateIsInward, stateShell, CopyKind.isInward] at hin hsh
  cases kx <;> cases ky <;> simp_all
  · have h1 : 1 ≤ (localRadialParams G T D).nativeShell vx := by
      classical simp [isValidCopy] at hvy; exact hvy.2
    omega
  · have h1 : 1 ≤ (localRadialParams G T D).nativeShell vx := by
      classical simp [isValidCopy] at hvx; exact hvx.2
    omega

theorem blockSize_le_n
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (B : Fin (localRadialParams G T D).numBlocks) :
    blockSize (localRadialParams G T D) B ≤ G.n := by
  let P := localRadialParams G T D
  have hinj : Function.Injective (fun u : { z : StateVertex P // P.blockOf z = B } => P.statePhys u.1) := by
    intro a b hab
    apply Subtype.ext
    exact block_statePhys_inj G T D ((P.blockOf_eq_iff a.1 b.1).mp (a.2.trans b.2.symm)) hab
  calc blockSize P B
      = Fintype.card { z : StateVertex P // P.blockOf z = B } := by
        unfold blockSize blockStates; rw [Fintype.card_subtype]
    _ ≤ Fintype.card (Fin (reducedGraph G T).n) := Fintype.card_le_of_injective _ hinj
    _ = G.n := by rw [Fintype.card_fin]; rfl

theorem nonsingleton_block_pos
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {z : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B) :
    0 < D.r ((localRadialParams G T D).statePhys z) := by
  let P := localRadialParams G T D
  have hcard2 : 2 ≤ (blockStates P B).card := hns
  have hz_mem : z ∈ blockStates P B := by
    classical exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
  obtain ⟨w, hw_mem, hwz⟩ : ∃ w ∈ blockStates P B, w ≠ z := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (blockStates P B).card)
    by_cases haz : a = z
    · exact ⟨b, hb, fun h => hab (haz.trans h.symm)⟩
    · exact ⟨a, ha, haz⟩
  have hw_blk : P.blockOf w = B := by classical exact (Finset.mem_filter.mp hw_mem).2
  have hsame : P.InSameBlock w z := (P.blockOf_eq_iff w z).mp (hw_blk.trans hz.symm)
  cases hsame with
  | refl => exact absurd rfl hwz
  | tail _ hstep =>
    obtain ⟨e, harc⟩ := hstep
    have hne := (P.isNearRadial_iff e).mp harc.1
    rcases harc.2.1 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hne.2.2.1
    · exact h1 ▸ hne.2.1

noncomputable def blockScale
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (B : Fin (localRadialParams G T D).numBlocks) : ℝ :=
  stateBlockScale G T D (blockStates_nonempty (localRadialParams G T D) B).choose

theorem blockScale_nonneg
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (B : Fin (localRadialParams G T D).numBlocks) :
    0 ≤ blockScale G T D B :=
  stateBlockScale_nonneg G T D _

theorem blockScale_eq_stateBlockScale
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (B : Fin (localRadialParams G T D).numBlocks)
    {z : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B) :
    blockScale G T D B = stateBlockScale G T D z := by
  let P := localRadialParams G T D
  let z0 := (blockStates_nonempty P B).choose
  have hz0 : P.blockOf z0 = B := by
    classical exact (Finset.mem_filter.mp (blockStates_nonempty P B).choose_spec).2
  exact (block_invariants G T D ((P.blockOf_eq_iff z0 z).mp (hz0.trans hz.symm))).2.2.2

theorem stateBlockScale_bounds
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {z : StateVertex (localRadialParams G T D)}
    (hpos : 0 < D.r ((localRadialParams G T D).statePhys z)) :
    0 < stateBlockScale G T D z ∧
    stateBlockScale G T D z ≤ D.r ((localRadialParams G T D).statePhys z) ∧
    D.r ((localRadialParams G T D).statePhys z) <
      ((localRadialParams G T D).K : ℝ) ^ 2 * stateBlockScale G T D z := by
  let P := localRadialParams G T D
  have ha_pos : 0 < P.compAnchor (P.statePhys z) := P.compAnchor_pos hpos
  have hK_pos : 0 < (P.K : ℝ) := P.K_real_pos
  have hK2 : (2 : ℝ) ≤ (P.K : ℝ) := P.K_real_ge_two
  unfold stateBlockScale
  by_cases hin : (localRadialParams G T D).stateIsInward z = true
  · rw [if_pos hin]
    have ⟨hlo, hhi⟩ := P.inward_state_bounds hpos hin
    exact ⟨P.stateBottom_pos hpos, hlo, hhi⟩
  · rw [if_neg hin]
    have ⟨hlo, hhi⟩ := P.nativeShell_spec hpos
    by_cases hsh0 : (localRadialParams G T D).stateShell z = 0
    · rw [if_pos hsh0]
      have hk_out : z.1.2 = .outNative := by
        cases hk : z.1.2 with
        | inNative => simp [stateIsInward, CopyKind.isInward, hk] at hin
        | inLower => simp [stateIsInward, CopyKind.isInward, hk] at hin
        | outNative => rfl
        | outUpper => simp [stateShell, hk] at hsh0
      have hns0 : P.nativeShell (P.statePhys z) = 0 := by
        simpa [stateShell, statePhys, hk_out] using hsh0
      have hbot_eq : P.stateBottom z = P.compAnchor (P.statePhys z) := by
        unfold RadialParams.stateBottom
        change P.compAnchor (P.statePhys z) * (P.K : ℝ) ^ (P.stateShell z) = P.compAnchor (P.statePhys z)
        rw [hsh0, pow_zero, mul_one]
      change 0 < P.stateBottom z ∧ P.stateBottom z ≤ P.coord (P.statePhys z) ∧
        P.coord (P.statePhys z) < (P.K : ℝ) ^ 2 * P.stateBottom z
      rw [hbot_eq]
      rw [hns0] at hlo hhi
      simp only [pow_zero, mul_one, zero_add, pow_one] at hlo hhi
      refine ⟨ha_pos, hlo, lt_of_lt_of_le hhi ?_⟩
      have hKK : (P.K : ℝ) ≤ (P.K : ℝ) ^ 2 := by nlinarith
      nlinarith
    · rw [if_neg hsh0]
      have hpos_s : 0 < P.compAnchor (P.statePhys z) * (P.K : ℝ) ^ (P.stateShell z - 1) :=
        mul_pos ha_pos (pow_pos hK_pos _)
      have hsh_cases : P.stateShell z = P.nativeShell (P.statePhys z) ∨
          P.stateShell z = P.nativeShell (P.statePhys z) + 1 := by
        cases hk : z.1.2 with
        | inNative => simp [stateIsInward, CopyKind.isInward, hk] at hin
        | inLower => simp [stateIsInward, CopyKind.isInward, hk] at hin
        | outNative => left; simp [stateShell, statePhys, hk]
        | outUpper => right; simp [stateShell, statePhys, hk]
      refine ⟨hpos_s, ?_, ?_⟩
      · have hpow_le : (P.K : ℝ) ^ (P.stateShell z - 1) ≤ (P.K : ℝ) ^ (P.nativeShell (P.statePhys z)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        exact (mul_le_mul_of_nonneg_left hpow_le (le_of_lt ha_pos)).trans hlo
      · have hpow_le : (P.K : ℝ) ^ (P.nativeShell (P.statePhys z) + 1) ≤
            (P.K : ℝ) ^ 2 * (P.K : ℝ) ^ (P.stateShell z - 1) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by linarith) (by omega)
        have h1 : P.compAnchor (P.statePhys z) * (P.K : ℝ) ^ (P.nativeShell (P.statePhys z) + 1) ≤
            (P.K : ℝ) ^ 2 * (P.compAnchor (P.statePhys z) * (P.K : ℝ) ^ (P.stateShell z - 1)) := by
          calc _ ≤ P.compAnchor (P.statePhys z) * ((P.K : ℝ) ^ 2 * (P.K : ℝ) ^ (P.stateShell z - 1)) :=
                mul_le_mul_of_nonneg_left hpow_le (le_of_lt ha_pos)
            _ = _ := by ring
        exact lt_of_lt_of_le hhi h1

theorem block_intrastate_edge_le (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    {x y : StateVertex (localRadialParams G T D)} {e : Fin (reducedGraph G T).m}
    (hx : (localRadialParams G T D).blockOf x = B)
    (harc : (localRadialParams G T D).HasArc x y (.intrastate e)) :
    (reducedGraph G T).w e ≤
      3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B := by
  let P := localRadialParams G T D
  have hne := (P.isNearRadial_iff e).mp harc.1
  have hrad : localIsMacro G T D e = false := hne.1
  have hy : P.blockOf y = B :=
    ((P.blockOf_eq_iff y x).mpr (Relation.ReflTransGen.single ⟨e, P.hasArc_intrastate_symm harc⟩)).trans hx
  have hx_pos : 0 < D.r (P.statePhys x) := by
    rcases harc.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hne.2.1
    · exact h2 ▸ hne.2.2.1
  have hy_pos : 0 < D.r (P.statePhys y) := by
    rcases harc.2.1 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hne.2.2.1
    · exact h1 ▸ hne.2.1
  have ⟨_, _, hrx⟩ := stateBlockScale_bounds G T D hx_pos
  have ⟨_, _, hry⟩ := stateBlockScale_bounds G T D hy_pos
  rw [← blockScale_eq_stateBlockScale G T D B hx] at hrx
  rw [← blockScale_eq_stateBlockScale G T D B hy] at hry
  have hle := local_radial_edge_le G T hN D harc.2.1 hrad
  have hmax : max (D.r (P.statePhys x)) (D.r (P.statePhys y)) ≤ (P.K : ℝ) ^ 2 * blockScale G T D B :=
    max_le (le_of_lt hrx) (le_of_lt hry)
  have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Key polynomial bound in the nontrivial range `N > 2 * (L N)^4`:
`3 * h * K^2 ≤ N^5` and `N * (3 * h * K^2) ≤ N^8` (cutoff `c = 10`). -/
theorem local_poly_factor_le (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 ≤ (G.n : ℝ) ^ 5 ∧
    (G.n : ℝ) * (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2) ≤ (G.n : ℝ) ^ 8 := by
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hh_le_N : D.h ≤ G.n := by
    change localB G.n + 1 ≤ G.n
    unfold localB; omega
  have hK_lt : (localRadialParams G T D).K < 16 * D.h := (localK_bounds (localB G.n)).2
  have hnat_main : 3 * D.h * (localRadialParams G T D).K ^ 2 ≤ G.n ^ 5 := by
    have hK_le : (localRadialParams G T D).K ≤ 16 * G.n := by omega
    have hK2 : (localRadialParams G T D).K ^ 2 ≤ 256 * G.n ^ 2 := by
      calc (localRadialParams G T D).K ^ 2 ≤ (16 * G.n) ^ 2 := Nat.pow_le_pow_left hK_le 2
        _ = 256 * G.n ^ 2 := by ring
    have h3 : 3 * D.h * (localRadialParams G T D).K ^ 2 ≤ 768 * G.n ^ 3 := by
      calc 3 * D.h * (localRadialParams G T D).K ^ 2
          ≤ 3 * G.n * (256 * G.n ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hh_le_N) hK2
        _ = 768 * G.n ^ 3 := by ring
    have h768 : 768 ≤ G.n ^ 2 := by
      calc 768 ≤ 32 ^ 2 := by norm_num
        _ ≤ G.n ^ 2 := Nat.pow_le_pow_left hN32 2
    calc 3 * D.h * (localRadialParams G T D).K ^ 2 ≤ 768 * G.n ^ 3 := h3
      _ ≤ G.n ^ 2 * G.n ^ 3 := Nat.mul_le_mul_right _ h768
      _ = G.n ^ 5 := by ring
  have hmain : 3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 ≤ (G.n : ℝ) ^ 5 := by
    exact_mod_cast hnat_main
  refine ⟨hmain, ?_⟩
  have hnat8 : G.n * (3 * D.h * (localRadialParams G T D).K ^ 2) ≤ G.n ^ 8 := by
    have hN68 : G.n ^ 6 ≤ G.n ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc G.n * (3 * D.h * (localRadialParams G T D).K ^ 2)
        ≤ G.n * G.n ^ 5 := Nat.mul_le_mul_left _ hnat_main
      _ = G.n ^ 6 := by ring
      _ ≤ G.n ^ 8 := hN68
  exact_mod_cast hnat8

/-- Every edge in `blockMultigraph P B` has strictly positive weight. -/
private theorem blockMultigraph_w_pos {G' : PosGraph} (P : RadialParams G')
    (B : Fin P.numBlocks) (e : Fin (blockMultigraph P B).m) :
    0 < (blockMultigraph P B).w e :=
  G'.w_pos ((blockEdgeList P B)[e]).2.2

/-- In an unaligned block (`s_U < σ_U / N^10`), the total weight of all edges in `blockMST B`
is `< σ_U / 2` (so every MST edge has weight `< σ_U / 2`), and every state `z ∈ B` shares the
same `theta z = theta z_U`! -/
theorem unaligned_block_properties (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    {zU : StateVertex (localRadialParams G T D)} (hzU : (localRadialParams G T D).blockOf zU = B)
    (hmin : ∀ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B →
      theta (localRadialParams G T D) zU ≤ theta (localRadialParams G T D) z)
    {thU σU : ℝ} (hthU : theta (localRadialParams G T D) zU = (thU : WithTop ℝ))
    (hσ_pos : 0 < σU) (hσ_le : σU ≤ thU)
    (hunaligned : blockScale G T D B < σU / (G.n : ℝ) ^ 10) :
    (∑ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e < σU / 2) ∧
    (∀ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e < σU / 2) ∧
    (∀ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B →
      theta (localRadialParams G T D) z = (thU : WithTop ℝ)) := by
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hN32R : (32 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hN32
  have ⟨_, hNpoly⟩ := local_poly_factor_le G T hN D
  have hedge_le : ∀ e ∈ (blockMST (localRadialParams G T D) B).edges,
      (blockMultigraph (localRadialParams G T D) B).w e ≤
        3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B := by
    intro e he
    let x := (blockStateEquiv (localRadialParams G T D) B ((blockMultigraph (localRadialParams G T D) B).u e)).1
    let y := (blockStateEquiv (localRadialParams G T D) B ((blockMultigraph (localRadialParams G T D) B).v e)).1
    have hxB : (localRadialParams G T D).blockOf x = B := (blockStateEquiv (localRadialParams G T D) B _).2
    have hbm : IsBlockMSTEdge (localRadialParams G T D) x y ((blockMultigraph (localRadialParams G T D) B).w e) :=
      ⟨B, e, he, rfl, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨f, harc, hwf⟩ := hasArc_of_isBlockMSTEdge (localRadialParams G T D) hbm
    rw [← hwf]
    exact block_intrastate_edge_le G T hN D hxB harc
  have hcard_le : ((blockMST (localRadialParams G T D) B).edges.card : ℝ) ≤ (G.n : ℝ) := by
    have h1 := (blockMST (localRadialParams G T D) B).card_edges (blockSize_pos (localRadialParams G T D) B)
    have h2 : blockSize (localRadialParams G T D) B ≤ G.n := blockSize_le_n G T D B
    change (blockMST (localRadialParams G T D) B).edges.card + 1 = blockSize (localRadialParams G T D) B at h1
    exact_mod_cast (by omega : (blockMST (localRadialParams G T D) B).edges.card ≤ G.n)
  have hsum_lt : ∑ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e < σU / 2 := by
    have hcoeff_nn : 0 ≤ 3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)
    have hscale_nn : 0 ≤ blockScale G T D B := blockScale_nonneg G T D B
    have hsum1 : ∑ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e ≤
        ((blockMST (localRadialParams G T D) B).edges.card : ℝ) *
          (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B) := by
      calc ∑ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e
          ≤ ∑ _e ∈ (blockMST (localRadialParams G T D) B).edges,
              (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B) :=
            Finset.sum_le_sum hedge_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ((blockMST (localRadialParams G T D) B).edges.card : ℝ) *
          (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B) ≤
        (G.n : ℝ) ^ 8 * blockScale G T D B := by
      calc _ ≤ (G.n : ℝ) * (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B) :=
            mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hcoeff_nn hscale_nn)
        _ = ((G.n : ℝ) * (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2)) * blockScale G T D B := by ring
        _ ≤ (G.n : ℝ) ^ 8 * blockScale G T D B := mul_le_mul_of_nonneg_right hNpoly hscale_nn
    have hN8_pos : (0 : ℝ) < (G.n : ℝ) ^ 8 := by positivity
    have hN10_eq : (G.n : ℝ) ^ 8 * (σU / (G.n : ℝ) ^ 10) = σU / (G.n : ℝ) ^ 2 := by
      have hNne : (G.n : ℝ) ≠ 0 := by linarith
      field_simp
    have hN2_gt : (2 : ℝ) < (G.n : ℝ) ^ 2 := by nlinarith
    have hdiv_lt : σU / (G.n : ℝ) ^ 2 < σU / 2 :=
      div_lt_div_of_pos_left hσ_pos (by norm_num) hN2_gt
    have hstrict : (G.n : ℝ) ^ 8 * blockScale G T D B < σU / (G.n : ℝ) ^ 2 := by
      rw [← hN10_eq]; exact mul_lt_mul_of_pos_left hunaligned hN8_pos
    linarith
  have heach_lt : ∀ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e < σU / 2 := by
    intro e he
    have hle : (blockMultigraph (localRadialParams G T D) B).w e ≤
        ∑ f ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w f :=
      Finset.single_le_sum (fun f _ => (blockMultigraph (localRadialParams G T D) B).w_nonneg f) he
    linarith
  refine ⟨hsum_lt, heach_lt, fun z hz => ?_⟩
  have hge := hmin z hz
  rw [hthU] at hge
  have hlift_mst : ∀ (i j : Fin (blockMultigraph (localRadialParams G T D) B).n),
      ∃ q : (localRadialParams G T D).StateWalk
          (blockStateEquiv (localRadialParams G T D) B i).1 (blockStateEquiv (localRadialParams G T D) B j).1,
        q.isMacroFree ∧ q.maxArcLen ≤ thU := by
    intro i j
    have hwalk : ∀ {a b : Fin (blockMultigraph (localRadialParams G T D) B).n}
        (w : (blockMultigraph (localRadialParams G T D) B).Walk a b),
        WalkUsesOnly (blockMST (localRadialParams G T D) B).edges w →
        ∃ q : (localRadialParams G T D).StateWalk
            (blockStateEquiv (localRadialParams G T D) B a).1 (blockStateEquiv (localRadialParams G T D) B b).1,
          q.isMacroFree ∧ q.maxArcLen ≤ thU := by
      intro a b w hw
      induction w with
      | nil a => exact ⟨.nil _, trivial, by change (0 : ℝ) ≤ thU; linarith⟩
      | @cons a' b' _ e hstep rest ih =>
        obtain ⟨qrest, hqmf, hqmax⟩ := ih hw.2
        have hbm : IsBlockMSTEdge (localRadialParams G T D)
            (blockStateEquiv (localRadialParams G T D) B a').1
            (blockStateEquiv (localRadialParams G T D) B b').1
            ((blockMultigraph (localRadialParams G T D) B).w e) := by
          refine ⟨B, e, hw.1, rfl, ?_⟩
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        obtain ⟨f, harc, hwf⟩ := hasArc_of_isBlockMSTEdge (localRadialParams G T D) hbm
        refine ⟨.cons (.intrastate f) harc qrest, ⟨rfl, hqmf⟩, ?_⟩
        simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen, hwf]
        exact max_le (by linarith [heach_lt e hw.1]) hqmax
    exact hwalk (treePath (blockMST (localRadialParams G T D) B) i j)
      (treePath_usesOnly (blockMST (localRadialParams G T D) B) i j)
  let izU := (blockStateEquiv (localRadialParams G T D) B).symm ⟨zU, hzU⟩
  let iz := (blockStateEquiv (localRadialParams G T D) B).symm ⟨z, hz⟩
  have heqU : (blockStateEquiv (localRadialParams G T D) B izU).1 = zU := by
    change (blockStateEquiv (localRadialParams G T D) B
      ((blockStateEquiv (localRadialParams G T D) B).symm ⟨zU, hzU⟩)).1 = zU
    rw [Equiv.apply_symm_apply]
  have heqz : (blockStateEquiv (localRadialParams G T D) B iz).1 = z := by
    change (blockStateEquiv (localRadialParams G T D) B
      ((blockStateEquiv (localRadialParams G T D) B).symm ⟨z, hz⟩)).1 = z
    rw [Equiv.apply_symm_apply]
  have hcast_walk : ∀ {a b a' b' : StateVertex (localRadialParams G T D)}, a = a' → b = b' →
      (∃ q : (localRadialParams G T D).StateWalk a b, q.isMacroFree ∧ q.maxArcLen ≤ thU) →
      ∃ q : (localRadialParams G T D).StateWalk a' b', q.isMacroFree ∧ q.maxArcLen ≤ thU := by
    rintro _ _ _ _ rfl rfl h; exact h
  obtain ⟨q_to, hmf_to, hmax_to⟩ := hcast_walk heqU heqz (hlift_mst izU iz)
  obtain ⟨q_from, hmf_from, hmax_from⟩ := hcast_walk heqz heqU (hlift_mst iz izU)
  have hI_le : I_star (localRadialParams G T D) zU ≤ (thU : WithTop ℝ) := hthU ▸ le_max_left _ _
  have hO_le : O_star (localRadialParams G T D) zU ≤ (thU : WithTop ℝ) := hthU ▸ le_max_right _ _
  obtain ⟨di, hdi⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hI_le (WithTop.coe_lt_top _)))
  obtain ⟨do_, hdo⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hO_le (WithTop.coe_lt_top _)))
  obtain ⟨e_in, h_in, q_in, hm_in, hmf_in, hmax_in⟩ := I_star_attained (localRadialParams G T D) hdi.symm
  obtain ⟨e_out, y_out, q_out, hm_out, hmf_out, hmax_out⟩ := O_star_attained (localRadialParams G T D) hdo.symm
  have hdi_le : di ≤ thU := WithTop.coe_le_coe.mp (hdi ▸ hI_le)
  have hdo_le : do_ ≤ thU := WithTop.coe_le_coe.mp (hdo ▸ hO_le)
  have hIz : I_star (localRadialParams G T D) z ≤ (thU : WithTop ℝ) := by
    refine (I_star_le_of_walk (localRadialParams G T D) hm_in (q_in.append q_to)
      ((RadialParams.StateWalk.isMacroFree_append _ _).mpr ⟨hmf_in, hmf_to⟩)).trans ?_
    apply WithTop.coe_le_coe.mpr
    rw [RadialParams.StateWalk.maxArcLen_append]
    exact max_le (le_trans (le_max_left _ _) (hmax_in.trans_le hdi_le))
      (max_le (le_trans (le_max_right _ _) (hmax_in.trans_le hdi_le)) hmax_to)
  have hOz : O_star (localRadialParams G T D) z ≤ (thU : WithTop ℝ) := by
    refine (O_star_le_of_walk (localRadialParams G T D) hm_out (q_from.append q_out)
      ((RadialParams.StateWalk.isMacroFree_append _ _).mpr ⟨hmf_from, hmf_out⟩)).trans ?_
    apply WithTop.coe_le_coe.mpr
    rw [RadialParams.StateWalk.maxArcLen_append]
    exact max_le (le_trans (le_max_left _ _) (hmax_out.trans_le hdo_le))
      (max_le hmax_from (le_trans (le_max_right _ _) (hmax_out.trans_le hdo_le)))
  exact le_antisymm (max_le hIz hOz) hge

/-- In an aligned block (`s_U ≥ σ_U / N^10`), `s_U ≤ θ(z_U) ≤ N^8 * σ_U` and every intrastate
block edge has weight `≤ 3 * h * K^2 * s_U ≤ N^13 * σ_U < N^16 * σ_U`! -/
theorem aligned_block_bounds (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {zU : StateVertex (localRadialParams G T D)} (hzU : (localRadialParams G T D).blockOf zU = B)
    {thU σU : ℝ} (hthU : theta (localRadialParams G T D) zU = (thU : WithTop ℝ))
    (hσ_pos : 0 < σU)
    (hθ_le : thU ≤ 3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * (G.n : ℝ) ^ 3 * σU) :
    blockScale G T D B ≤ thU ∧
    thU ≤ (G.n : ℝ) ^ 8 * σU ∧
    3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B ≤ (G.n : ℝ) ^ 13 * σU ∧
    3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B < (G.n : ℝ) ^ 16 * σU := by
  let P := localRadialParams G T D
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hN32R : (32 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hN32
  have ⟨hpoly, _⟩ := local_poly_factor_le G T hN D
  have hzU_pos : 0 < D.r (P.statePhys zU) := nonsingleton_block_pos G T D hns hzU
  have ⟨_, hs_le_r, _⟩ := stateBlockScale_bounds G T D hzU_pos
  rw [← blockScale_eq_stateBlockScale G T D B hzU] at hs_le_r
  have hB0_lt : B_0 P zU < ⊤ := (local_supportbase G T hmst hN D zU).1.mpr (by rw [hthU]; exact WithTop.coe_lt_top _)
  obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
  have hr_le_th : D.r (P.statePhys zU) ≤ thU :=
    ((local_supportbase G T hmst hN D zU).2 b0 thU hb0.symm hthU).1
  have hs_le_th : blockScale G T D B ≤ thU := hs_le_r.trans hr_le_th
  have hth_le8 : thU ≤ (G.n : ℝ) ^ 8 * σU := by
    calc thU ≤ (3 * (D.h : ℝ) * (P.K : ℝ) ^ 2) * ((G.n : ℝ) ^ 3 * σU) := by linarith
      _ ≤ (G.n : ℝ) ^ 5 * ((G.n : ℝ) ^ 3 * σU) := mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = (G.n : ℝ) ^ 8 * σU := by ring
  have h13 : 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * blockScale G T D B ≤ (G.n : ℝ) ^ 13 * σU := by
    have hs_nn : 0 ≤ blockScale G T D B := blockScale_nonneg G T D B
    calc (3 * (D.h : ℝ) * (P.K : ℝ) ^ 2) * blockScale G T D B
        ≤ (G.n : ℝ) ^ 5 * blockScale G T D B := mul_le_mul_of_nonneg_right hpoly hs_nn
      _ ≤ (G.n : ℝ) ^ 5 * ((G.n : ℝ) ^ 8 * σU) := mul_le_mul_of_nonneg_left (hs_le_th.trans hth_le8) (by positivity)
      _ = (G.n : ℝ) ^ 13 * σU := by ring
  have h16 : (G.n : ℝ) ^ 13 * σU < (G.n : ℝ) ^ 16 * σU := by
    have hnat : G.n ^ 13 < G.n ^ 16 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    have hpow : (G.n : ℝ) ^ 13 < (G.n : ℝ) ^ 16 := by exact_mod_cast hnat
    exact mul_lt_mul_of_pos_right hpow hσ_pos
  exact ⟨hs_le_th, hth_le8, h13, lt_of_le_of_lt h13 h16⟩

/-- **Subthreshold tiny components `Y`** (Section 5.4, lines 307–316). -/
theorem subthreshold_tiny_component_spec (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {tU : ℝ} (htU : tU ≤ blockScale G T D B)
    (x : StateVertex (localRadialParams G T D)) (hx : (localRadialParams G T D).blockOf x = B) :
    let P := localRadialParams G T D
    let G' := reducedGraph G T
    let T' := reducedSpanningTree G T
    let subStep : StateVertex P → StateVertex P → Prop := fun a b =>
      ∃ e : Fin G'.m, P.HasArc a b (.intrastate e) ∧ G'.w e < tU
    let Y : Finset (StateVertex P) := by
      classical exact Finset.univ.filter fun y => Relation.ReflTransGen subStep x y
    (∀ y ∈ Y, P.blockOf y = B) ∧
    (∀ y ∈ Y, D.owner (P.statePhys y) = D.owner (P.statePhys x)) ∧
    (∀ y ∈ Y, D.r (P.statePhys y) = D.r (P.statePhys x) ∧ blockScale G T D B ≤ D.r (P.statePhys y)) ∧
    (∀ y ∈ Y, P.statePhys y ∈ pivotDeletedComp G' T' D.A (P.statePhys x)) ∧
    Y.card < localB G.n := by
  classical
  let P := localRadialParams G T D
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  have hmst' : T'.IsMST := reducedSpanningTree_isMST G T hmst
  let subStep : StateVertex P → StateVertex P → Prop := fun a b =>
    ∃ e : Fin G'.m, P.HasArc a b (.intrastate e) ∧ G'.w e < tU
  let Y : Finset (StateVertex P) := Finset.univ.filter fun y => Relation.ReflTransGen subStep x y
  have hx_pos : 0 < D.r (P.statePhys x) := nonsingleton_block_pos G T D hns hx
  have hx_notA : P.statePhys x ∉ D.A := (D.r_pos_iff _).mp hx_pos
  have ⟨_, hs_le_rx, _⟩ := stateBlockScale_bounds G T D hx_pos
  rw [← blockScale_eq_stateBlockScale G T D B hx] at hs_le_rx
  have hstep_prop : ∀ a b : StateVertex P, P.blockOf a = B → subStep a b →
      P.blockOf b = B ∧
      D.owner (P.statePhys b) = D.owner (P.statePhys a) ∧
      D.r (P.statePhys b) = D.r (P.statePhys a) ∧
      (∀ w ∈ (treePath T' (P.statePhys a) (P.statePhys b)).support, w ∉ D.A) := by
    intro a b ha ⟨e, harc, hlt⟩
    have hb : P.blockOf b = B :=
      ((P.blockOf_eq_iff b a).mpr (Relation.ReflTransGen.single ⟨e, P.hasArc_intrastate_symm harc⟩)).trans ha
    have ha_pos : 0 < D.r (P.statePhys a) := nonsingleton_block_pos G T D hns ha
    have ⟨_, hs_le_ra, _⟩ := stateBlockScale_bounds G T D ha_pos
    rw [← blockScale_eq_stateBlockScale G T D B ha] at hs_le_ra
    have hw_lt_ra : G'.w e < D.r (P.statePhys a) := lt_of_lt_of_le hlt (htU.trans hs_le_ra)
    have hown : D.owner (P.statePhys b) = D.owner (P.statePhys a) := by
      by_contra hne
      have := (D.intercell_bounds hmst' harc.2.1 (Ne.symm hne)).1
      linarith
    have hr : D.r (P.statePhys b) = D.r (P.statePhys a) := by
      by_contra hne
      have := (D.diff_r_bounds hmst' harc.2.1 (Ne.symm hne)).1
      linarith
    have hnoA : ∀ w ∈ (treePath T' (P.statePhys a) (P.statePhys b)).support, w ∉ D.A := by
      intro w hw hwA
      have h1 : b_T T' (P.statePhys a) w ≤ b_T T' (P.statePhys a) (P.statePhys b) :=
        (b_T_le_of_mem_treePath T' hw).1
      have h2 : b_T T' (P.statePhys a) (P.statePhys b) ≤ G'.w e :=
        mst_bottleneck_le_edge hmst' harc.2.1
      have h3 : D.r (P.statePhys a) ≤ b_T T' (P.statePhys a) w := D.anypivot _ hwA
      linarith
    exact ⟨hb, hown, hr, hnoA⟩
  have hind : ∀ y : StateVertex P, Relation.ReflTransGen subStep x y →
      P.blockOf y = B ∧
      D.owner (P.statePhys y) = D.owner (P.statePhys x) ∧
      D.r (P.statePhys y) = D.r (P.statePhys x) ∧
      P.statePhys y ∈ pivotDeletedComp G' T' D.A (P.statePhys x) := by
    intro y hy
    induction hy with
    | refl =>
      refine ⟨hx, rfl, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩⟩
      rw [treePath_self] at hw
      simp only [Multigraph.Walk.support, List.mem_singleton] at hw
      rw [hw]; exact hx_notA
    | @tail b c _ hstep ih =>
      obtain ⟨hb, hown_b, hr_b, hcomp_b⟩ := ih
      obtain ⟨hc, hown_bc, hr_bc, hnoA_bc⟩ := hstep_prop b c hb hstep
      refine ⟨hc, hown_bc.trans hown_b, hr_bc.trans hr_b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩⟩
      rcases treePath_mem_support_of_append T' (P.statePhys x) (P.statePhys b) (P.statePhys c) w hw with h1 | h2
      · exact (Finset.mem_filter.mp hcomp_b).2 w h1
      · exact hnoA_bc w h2
  have hY_blk : ∀ y ∈ Y, P.blockOf y = B := fun y hy => (hind y (Finset.mem_filter.mp hy).2).1
  have hY_own : ∀ y ∈ Y, D.owner (P.statePhys y) = D.owner (P.statePhys x) :=
    fun y hy => (hind y (Finset.mem_filter.mp hy).2).2.1
  have hY_r : ∀ y ∈ Y, D.r (P.statePhys y) = D.r (P.statePhys x) ∧ blockScale G T D B ≤ D.r (P.statePhys y) :=
    fun y hy => by
      have hr := (hind y (Finset.mem_filter.mp hy).2).2.2.1
      exact ⟨hr, hr ▸ hs_le_rx⟩
  have hY_comp : ∀ y ∈ Y, P.statePhys y ∈ pivotDeletedComp G' T' D.A (P.statePhys x) :=
    fun y hy => (hind y (Finset.mem_filter.mp hy).2).2.2.2
  have hY_card : Y.card < localB G.n := by
    have hinj : Set.InjOn P.statePhys (Y : Set (StateVertex P)) := by
      intro a ha b hb hab
      have hba := hY_blk a ha
      have hbb := hY_blk b hb
      exact block_statePhys_inj G T D ((P.blockOf_eq_iff a b).mp (hba.trans hbb.symm)) hab
    have hsub : Y.image P.statePhys ⊆ pivotDeletedComp G' T' D.A (P.statePhys x) := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact hY_comp y hy
    calc Y.card = (Y.image P.statePhys).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (pivotDeletedComp G' T' D.A (P.statePhys x)).card := Finset.card_le_card hsub
      _ < localB G.n := D.comp_card_lt (P.statePhys x) hx_notA
  exact ⟨hY_blk, hY_own, hY_r, hY_comp, hY_card⟩

/-! ### 3.3 Global Doubling Grids and Binary Search Classification -/

structure DoublingGrid where
  len : ℕ
  base : Fin len → ℝ
  base_pos : ∀ k, 0 < base k
  disjoint_step : ∀ (k : Fin len) (hk : k.val + 1 < len), 2 * base k ≤ base ⟨k.val + 1, hk⟩

namespace DoublingGrid

theorem base_strictMono (G : DoublingGrid) {i j : Fin G.len} (hij : i.val < j.val) :
    2 * G.base i ≤ G.base j := by
  have hgen : ∀ d (a : Fin G.len) (ha : a.val + d + 1 < G.len),
      2 * G.base a ≤ G.base ⟨a.val + d + 1, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact G.disjoint_step a ha
    | succ d ih =>
      intro a ha
      have ha1 : a.val + d + 1 < G.len := by omega
      have h1 := ih a ha1
      have h2 := G.disjoint_step ⟨a.val + d + 1, ha1⟩ (by dsimp only; omega)
      have heq : (⟨a.val + d + 1 + 1, by omega⟩ : Fin G.len) = ⟨a.val + (d + 1) + 1, ha⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq] at h2
      have hpos := G.base_pos ⟨a.val + d + 1, ha1⟩
      linarith
  have hres := hgen (j.val - i.val - 1) i (by omega)
  have heq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin G.len) = j :=
    Fin.ext (by dsimp only; omega)
  rwa [heq] at hres

theorem class_mono (G : DoublingGrid) {i j : Fin G.len} {x y : ℝ}
    (hx1 : G.base i ≤ x) (_hx2 : x < 2 * G.base i)
    (_hy1 : G.base j ≤ y) (hy2 : y < 2 * G.base j) (hxy : x ≤ y) :
    i.val ≤ j.val := by
  by_contra hgt; push Not at hgt
  have hstep := G.base_strictMono hgt
  linarith

theorem class_unique (G : DoublingGrid) {i j : Fin G.len} {x : ℝ}
    (hi1 : G.base i ≤ x) (hi2 : x < 2 * G.base i)
    (hj1 : G.base j ≤ x) (hj2 : x < 2 * G.base j) : i = j := by
  have h1 := G.class_mono hi1 hi2 hj1 hj2 (le_refl x)
  have h2 := G.class_mono hj1 hj2 hi1 hi2 (le_refl x)
  exact Fin.ext (by omega)

end DoublingGrid

/-- Merge left-endpoint-sorted positive intervals whenever `next.1 ≤ 2 * cur.2`. -/
private noncomputable def mergeIntervalsAux : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | p :: q :: rest =>
    by
      classical
      exact if q.1 ≤ 2 * p.2 then mergeIntervalsAux ((p.1, max p.2 q.2) :: rest)
      else p :: mergeIntervalsAux (q :: rest)
termination_by l => l.length

private theorem mergeIntervalsAux_spec (l : List (ℝ × ℝ))
    (hp : ∀ p ∈ l, 0 < p.1 ∧ p.1 ≤ p.2) (hpw : l.Pairwise (fun p q => p.1 ≤ q.1)) :
    (∀ c ∈ mergeIntervalsAux l, 0 < c.1 ∧ c.1 ≤ c.2) ∧
    (mergeIntervalsAux l).Pairwise (fun c1 c2 => 2 * c1.2 < c2.1) ∧
    (∀ p ∈ l, ∃ c ∈ mergeIntervalsAux l, c.1 ≤ p.1 ∧ p.2 ≤ c.2) ∧
    (∀ a : ℝ, (∀ p ∈ l, a < p.1) → ∀ c ∈ mergeIntervalsAux l, a < c.1) := by
  classical
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [mergeIntervalsAux]
    | cons p tail =>
      cases tail with
      | nil =>
        simp only [mergeIntervalsAux]
        refine ⟨hp, List.pairwise_singleton _ _, fun x hx => ?_, fun a ha c hc => ha c hc⟩
        simp only [List.mem_singleton] at hx ⊢
        subst hx; exact ⟨x, rfl, le_refl _, le_refl _⟩
      | cons q rest =>
        have hp_pos := hp p List.mem_cons_self
        have hpq_le : p.1 ≤ q.1 := (List.pairwise_cons.mp hpw).1 q List.mem_cons_self
        unfold mergeIntervalsAux
        split_ifs with hov
        · let l' := (p.1, max p.2 q.2) :: rest
          have hlen' : l'.length < n := by simp [l', ← hn]
          have hp' : ∀ r ∈ l', 0 < r.1 ∧ r.1 ≤ r.2 := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hp_pos.1, hp_pos.2.trans (le_max_left _ _)⟩
            · exact hp r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))
          have hpw' : l'.Pairwise (fun a b => a.1 ≤ b.1) := by
            rw [List.pairwise_cons] at hpw ⊢
            refine ⟨fun r hr => hpw.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hpw.2).2⟩
          obtain ⟨h1, h2, h3, h4⟩ := ih l'.length hlen' l' hp' hpw' rfl
          refine ⟨h1, h2, fun r hr => ?_, fun a ha => h4 a fun r hr => ?_⟩
          · rcases List.mem_cons.mp hr with heq | hr1
            · rw [heq]
              obtain ⟨c, hc, hc1, hc2⟩ := h3 (p.1, max p.2 q.2) List.mem_cons_self
              exact ⟨c, hc, hc1, (le_max_left _ _).trans hc2⟩
            · rcases List.mem_cons.mp hr1 with heq | hr2
              · rw [heq]
                obtain ⟨c, hc, hc1, hc2⟩ := h3 (p.1, max p.2 q.2) List.mem_cons_self
                exact ⟨c, hc, hc1.trans hpq_le, (le_max_right _ _).trans hc2⟩
              · exact h3 r (List.mem_cons_of_mem _ hr2)
          · rcases List.mem_cons.mp hr with heq | hr'
            · rw [heq]; exact ha p List.mem_cons_self
            · exact ha r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))
        · push Not at hov
          let l' := q :: rest
          have hlen' : l'.length < n := by simp [l', ← hn]
          have hp' : ∀ r ∈ l', 0 < r.1 ∧ r.1 ≤ r.2 := fun r hr => hp r (List.mem_cons_of_mem _ hr)
          have hpw' : l'.Pairwise (fun a b => a.1 ≤ b.1) := (List.pairwise_cons.mp hpw).2
          obtain ⟨h1, h2, h3, h4⟩ := ih l'.length hlen' l' hp' hpw' rfl
          have hall_gt : ∀ r ∈ l', 2 * p.2 < r.1 := by
            intro r hr
            rcases List.mem_cons.mp hr with heq | hr'
            · rw [heq]; exact hov
            · exact lt_of_lt_of_le hov ((List.pairwise_cons.mp hpw').1 r hr')
          refine ⟨fun r hr => ?_, ?_, fun r hr => ?_, fun a ha c hc => ?_⟩
          · rcases List.mem_cons.mp hr with heq | hr'; rw [heq]; exact hp_pos; exact h1 r hr'
          · exact List.pairwise_cons.mpr ⟨h4 (2 * p.2) hall_gt, h2⟩
          · rcases List.mem_cons.mp hr with heq | hr'
            · rw [heq]; exact ⟨p, List.mem_cons_self, le_refl _, le_refl _⟩
            · obtain ⟨c, hc, hc1, hc2⟩ := h3 r hr'
              exact ⟨c, List.mem_cons_of_mem _ hc, hc1, hc2⟩
          · rcases List.mem_cons.mp hc with heq | hc'
            · rw [heq]; exact ha p List.mem_cons_self
            · exact h4 a (fun r hr => ha r (List.mem_cons_of_mem _ hr)) c hc'

private noncomputable def compDoublingPts (c : ℝ × ℝ) : List ℝ := by
  classical
  exact if hc1 : 0 < c.1 then
    let hex : ∃ k : ℕ, c.2 < c.1 * (2 : ℝ) ^ k := by
      obtain ⟨n, hn⟩ := exists_nat_gt (c.2 / c.1)
      refine ⟨n, ?_⟩
      have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      rw [mul_comm]; exact (div_lt_iff₀ hc1).mp (lt_trans hn hpow)
    (List.range (Nat.find hex)).map fun j => c.1 * (2 : ℝ) ^ j
  else []

private theorem compDoublingPts_spec (c : ℝ × ℝ) (hc1 : 0 < c.1) (hc12 : c.1 ≤ c.2) :
    (∀ g ∈ compDoublingPts c, 0 < g ∧ c.1 ≤ g ∧ g ≤ c.2) ∧
    (compDoublingPts c).Pairwise (fun a b => 2 * a ≤ b) ∧
    (∀ x : ℝ, c.1 ≤ x → x ≤ c.2 → ∃ g ∈ compDoublingPts c, g ≤ x ∧ x < 2 * g) := by
  classical
  unfold compDoublingPts
  rw [dif_pos hc1]
  let hex : ∃ k : ℕ, c.2 < c.1 * (2 : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := exists_nat_gt (c.2 / c.1)
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    rw [mul_comm]; exact (div_lt_iff₀ hc1).mp (lt_trans hn hpow)
  set d := Nat.find hex
  have hd_spec : c.2 < c.1 * (2 : ℝ) ^ d := Nat.find_spec hex
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hj
    have hj_le : c.1 * (2 : ℝ) ^ j ≤ c.2 := by
      have hnot := Nat.find_min hex hj; linarith
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    exact ⟨mul_pos hc1 (by positivity), by nlinarith, hj_le⟩
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {i j} hij => ?_
    have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 2 * (c.1 * (2 : ℝ) ^ i) = c.1 * (2 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring
      _ ≤ c.1 * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hpow (le_of_lt hc1)
  · intro x hx1 hx2
    have hex_x : ∃ k : ℕ, x < c.1 * (2 : ℝ) ^ k := ⟨d, lt_of_le_of_lt hx2 hd_spec⟩
    set k := Nat.find hex_x
    have hk_spec : x < c.1 * (2 : ℝ) ^ k := Nat.find_spec hex_x
    have hk_pos : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, mul_one] at hk_spec; linarith
    have hk_le_d : k ≤ d := Nat.find_min' hex_x (lt_of_le_of_lt hx2 hd_spec)
    have hprev : c.1 * (2 : ℝ) ^ (k - 1) ≤ x := by
      have hnot := Nat.find_min hex_x (by omega : k - 1 < k); linarith
    refine ⟨c.1 * (2 : ℝ) ^ (k - 1), List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), rfl⟩,
      hprev, ?_⟩
    have h2k : 2 * (c.1 * (2 : ℝ) ^ (k - 1)) = c.1 * (2 : ℝ) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    linarith

noncomputable def buildMergedDoublingGrid (intervals : List (ℝ × ℝ))
    (hpos : ∀ p ∈ intervals, 0 < p.1 ∧ p.1 ≤ p.2) :
    { grid : DoublingGrid //
      (∀ p ∈ intervals, ∀ x : ℝ, p.1 ≤ x → x ≤ p.2 →
        ∃ k : Fin grid.len, grid.base k ≤ x ∧ x < 2 * grid.base k) } := by
  classical
  let sorted := intervals.mergeSort (fun p q => decide (p.1 ≤ q.1))
  have hperm : sorted.Perm intervals := List.mergeSort_perm intervals _
  have hpos_s : ∀ p ∈ sorted, 0 < p.1 ∧ p.1 ≤ p.2 := fun p hp => hpos p (hperm.mem_iff.mp hp)
  have hpair_s : sorted.Pairwise (fun p q => p.1 ≤ q.1) := by
    have hpw := List.pairwise_mergeSort (le := fun p q : ℝ × ℝ => decide (p.1 ≤ q.1))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b => by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact le_total a.1 b.1)
      intervals
    exact hpw.imp (by intro a b h; exact of_decide_eq_true h)
  obtain ⟨hc_pos, hc_gap, hc_cov, _⟩ := mergeIntervalsAux_spec sorted hpos_s hpair_s
  let merged := mergeIntervalsAux sorted
  let allPts : List ℝ := merged.flatMap compDoublingPts
  have hall_pos : ∀ g ∈ allPts, 0 < g := by
    intro g hg
    obtain ⟨c, hc, hg'⟩ := List.mem_flatMap.mp hg
    exact ((compDoublingPts_spec c (hc_pos c hc).1 (hc_pos c hc).2).1 g hg').1
  have hall_pw : allPts.Pairwise (fun a b => 2 * a ≤ b) := by
    have hflat : ∀ (l : List (ℝ × ℝ)),
        (∀ c ∈ l, 0 < c.1 ∧ c.1 ≤ c.2) →
        l.Pairwise (fun c1 c2 => 2 * c1.2 < c2.1) →
        (l.flatMap compDoublingPts).Pairwise (fun a b => 2 * a ≤ b) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons c rest ih =>
        intro hlp hpw
        rw [List.flatMap_cons, List.pairwise_append]
        have hcp := compDoublingPts_spec c (hlp c List.mem_cons_self).1 (hlp c List.mem_cons_self).2
        refine ⟨hcp.2.1, ih (fun r hr => hlp r (List.mem_cons_of_mem _ hr)) (List.pairwise_cons.mp hpw).2,
          fun a ha b hb => ?_⟩
        obtain ⟨r, hr, hb'⟩ := List.mem_flatMap.mp hb
        have hgap := (List.pairwise_cons.mp hpw).1 r hr
        have ha_le := (hcp.1 a ha).2.2
        have hb_ge := ((compDoublingPts_spec r (hlp r (List.mem_cons_of_mem _ hr)).1
          (hlp r (List.mem_cons_of_mem _ hr)).2).1 b hb').2.1
        linarith
    exact hflat merged hc_pos hc_gap
  let grid : DoublingGrid :=
    { len := allPts.length
      base := fun k => allPts[k]
      base_pos := fun k => hall_pos _ (List.getElem_mem k.isLt)
      disjoint_step := fun k hk => List.pairwise_iff_getElem.mp hall_pw k.val (k.val + 1) k.isLt hk (by omega) }
  refine ⟨grid, fun p hp x hx1 hx2 => ?_⟩
  obtain ⟨c, hc_mem, hc1, hc2⟩ := hc_cov p (hperm.mem_iff.mpr hp)
  have hcp := compDoublingPts_spec c (hc_pos c hc_mem).1 (hc_pos c hc_mem).2
  obtain ⟨g, hg_mem, hg1, hg2⟩ := hcp.2.2 x (hc1.trans hx1) (hx2.trans hc2)
  have hg_all : g ∈ allPts := List.mem_flatMap.mpr ⟨c, hc_mem, hg_mem⟩
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hg_all
  exact ⟨⟨idx, hidx⟩, by simpa [grid, heq] using hg1, by simpa [grid, heq] using hg2⟩

noncomputable def classifyInGrid (grid : DoublingGrid) (lo hi : ℕ) (x : ℝ) : Comp ℕ :=
  let span := hi - lo + 1
  let fuel := Nat.clog 2 (span + 1) + 1
  Comp.binarySearchAux
    (fun mid =>
      if h : mid < grid.len then Comp.realLt x (2 * grid.base ⟨mid, h⟩)
      else Comp.pure true)
    fuel lo hi

theorem classifyInGrid_cost_le (grid : DoublingGrid) (lo hi : ℕ) (x : ℝ) :
    (classifyInGrid grid lo hi x).cost ≤ 3 * (Nat.clog 2 (hi - lo + 2) + 1) := by
  unfold classifyInGrid
  dsimp only
  have h1 := Comp.binarySearchAux_cost_le
    (fun mid => if h : mid < grid.len then Comp.realLt x (2 * grid.base ⟨mid, h⟩) else Comp.pure true)
    1
    (fun mid => by split_ifs <;> simp [Comp.realLt_cost])
    (Nat.clog 2 (hi - lo + 1 + 1) + 1) lo hi
  have heq : hi - lo + 1 + 1 = hi - lo + 2 := by omega
  rw [heq] at h1 ⊢
  omega

/-! ### 3.4 Modular General-Branch Hierarchy Construction -/

/-- Bundled global grid, alignment classification, and cutoffs for the general branch. -/
private structure GeneralGridCtx (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) where
  globGrid : DoublingGrid
  blkHasAtt : Fin (localRadialParams G T D).numBlocks → Prop
  blkAligned : Fin (localRadialParams G T D).numBlocks → Prop
  blkCutoff : Fin (localRadialParams G T D).numBlocks → ℝ
  localSteps : ℕ
  sepUpper : Fin (localRadialParams G T D).numBlocks → ℕ → ℝ
  blkHasAtt_iff : ∀ B, blkHasAtt B ↔
    ∃ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B ∧
      theta (localRadialParams G T D) z < ⊤
  blkAligned_ns : ∀ B, blkAligned B → 2 ≤ blockSize (localRadialParams G T D) B
  blkCutoff_le_scale : ∀ B, blkCutoff B ≤ blockScale G T D B
  blkCutoff_pos : ∀ B, 2 ≤ blockSize (localRadialParams G T D) B → 0 < blkCutoff B
  blkCutoff_notAligned : ∀ B, ¬ blkAligned B → blkCutoff B = blockScale G T D B
  blkCutoff_aligned : ∀ B, blkAligned B → ∃ kB : Fin globGrid.len,
    blkCutoff B = globGrid.base kB ∧ blockScale G T D B < 2 * globGrid.base kB
  glob_covers_corridor : ∀ e ∈ D.cutEdges,
    ∃ k : Fin globGrid.len, globGrid.base k ≤ (reducedGraph G T).w e ∧
      (reducedGraph G T).w e < 2 * globGrid.base k
  glob_covers_theta : ∀ (z : StateVertex (localRadialParams G T D)) {th : ℝ},
    theta (localRadialParams G T D) z = (th : WithTop ℝ) →
    ∃ k : Fin globGrid.len, globGrid.base k ≤ th ∧ th < 2 * globGrid.base k
  glob_covers_aligned_edge : ∀ (B : Fin (localRadialParams G T D).numBlocks),
    blkAligned B → ∀ (e : Fin (blockMultigraph (localRadialParams G T D) B).m),
    blkCutoff B ≤ (blockMultigraph (localRadialParams G T D) B).w e →
    ∃ k : Fin globGrid.len, globGrid.base k ≤ (blockMultigraph (localRadialParams G T D) B).w e ∧
      (blockMultigraph (localRadialParams G T D) B).w e < 2 * globGrid.base k
  localSteps_cov : ∀ (B : Fin (localRadialParams G T D).numBlocks),
    2 ≤ blockSize (localRadialParams G T D) B →
    ∀ e : Fin (blockMultigraph (localRadialParams G T D) B).m,
      (blockMultigraph (localRadialParams G T D) B).w e <
        (2 : ℝ) ^ localSteps * blockScale G T D B
  sepUpper_le_double : ∀ B r, sepUpper B r ≤ (2 : ℝ) ^ (r + 1) * blockScale G T D B
  sepUpper_mono : ∀ B {r1 r2 : ℕ}, r1 ≤ r2 → sepUpper B r1 ≤ sepUpper B r2
  unaligned_spec : ∀ B, 2 ≤ blockSize (localRadialParams G T D) B → ¬ blkAligned B → blkHasAtt B →
    ∃ (thU σU : ℝ) (kStar : Fin globGrid.len),
      0 < σU ∧ σU ≤ thU ∧
      blockScale G T D B < σU / 2 ∧
      (∀ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B →
        theta (localRadialParams G T D) z = (thU : WithTop ℝ)) ∧
      (∀ e ∈ (blockMST (localRadialParams G T D) B).edges,
        (blockMultigraph (localRadialParams G T D) B).w e < σU / 2) ∧
      (∀ r : ℕ, sepUpper B r = min ((2 : ℝ) ^ (r + 1) * blockScale G T D B) (σU / 2)) ∧
      globGrid.base kStar ≤ thU ∧ thU < 2 * globGrid.base kStar ∧ σU / 2 < globGrid.base kStar
  noAtt_sepUpper : ∀ B, ¬ blkHasAtt B → ∀ r : ℕ,
    sepUpper B r = (2 : ℝ) ^ (r + 1) * blockScale G T D B

private noncomputable def mkGeneralGridCtx (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    GeneralGridCtx G T hmst hN D := by
  classical
  let G' := reducedGraph G T
  let P := localRadialParams G T D
  have hcorridor_ex : ∀ z : StateVertex P, theta P z < ⊤ →
      ∃ σ : ℝ, (∃ e ∈ D.cutEdges, G'.w e = σ) ∧ 0 < σ ∧
        ∀ th : ℝ, theta P z = (th : WithTop ℝ) →
          σ ≤ th ∧ th ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * (G.n : ℝ) ^ 3 * σ := by
    intro z hz
    obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hz)
    have hB0_lt := (local_supportbase G T hmst hN D z).1.mpr hz
    obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
    obtain ⟨_, _, _, eMac, heMac, hsig_le, hth_le⟩ :=
      (local_supportbase G T hmst hN D z).2 b0 th hb0.symm hth.symm
    have hown_ne : D.owner (G'.u eMac) ≠ D.owner (G'.v eMac) := ((localIsMacro_iff G T D eMac).mp heMac).1
    obtain ⟨ec, hec_cut, _, hec_w⟩ := D.pivot_bottleneck_cutEdge
      (D.owner (G'.u eMac)) (D.owner_mem_A _) (D.owner (G'.v eMac)) (D.owner_mem_A _) hown_ne
    refine ⟨G'.w ec, ⟨ec, hec_cut, rfl⟩, G'.w_pos ec, fun th' hth' => ?_⟩
    have hteq : th' = th := WithTop.coe_injective (hth'.symm.trans hth.symm)
    subst hteq
    have hsig_eq : D.sigma (D.owner (G'.u eMac)) (D.owner (G'.v eMac)) = G'.w ec := hec_w.symm
    rw [hsig_eq] at hsig_le hth_le
    exact ⟨hsig_le, hth_le⟩
  let blkHasAtt : Fin P.numBlocks → Prop := fun B =>
    ∃ z : StateVertex P, P.blockOf z = B ∧ theta P z < ⊤
  let blkMinZ : Fin P.numBlocks → StateVertex P := fun B =>
    ((blockStates P B).exists_min_image (theta P) (blockStates_nonempty P B)).choose
  have hblkMinZ_spec : ∀ B, P.blockOf (blkMinZ B) = B ∧
      ∀ z : StateVertex P, P.blockOf z = B → theta P (blkMinZ B) ≤ theta P z := by
    intro B
    have hsp := ((blockStates P B).exists_min_image (theta P) (blockStates_nonempty P B)).choose_spec
    exact ⟨(Finset.mem_filter.mp hsp.1).2, fun z hz => hsp.2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)⟩
  have hblkMinZ_lt : ∀ B, blkHasAtt B → theta P (blkMinZ B) < ⊤ := by
    intro B ⟨z0, hz0B, hz0lt⟩; exact lt_of_le_of_lt ((hblkMinZ_spec B).2 z0 hz0B) hz0lt
  -- Independent of proof of `blkHasAtt B`:
  let blkSigma : Fin P.numBlocks → ℝ := fun B =>
    if h : blkHasAtt B then (hcorridor_ex (blkMinZ B) (hblkMinZ_lt B h)).choose else 0
  have hblkSigma_spec : ∀ B (h : blkHasAtt B),
      (∃ e ∈ D.cutEdges, G'.w e = blkSigma B) ∧ 0 < blkSigma B ∧
      ∀ th : ℝ, theta P (blkMinZ B) = (th : WithTop ℝ) →
        blkSigma B ≤ th ∧ th ≤ 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * (G.n : ℝ) ^ 3 * blkSigma B := by
    intro B h; dsimp only [blkSigma]; rw [dif_pos h]
    exact (hcorridor_ex (blkMinZ B) (hblkMinZ_lt B h)).choose_spec
  let blkAligned : Fin P.numBlocks → Prop := fun B =>
    2 ≤ blockSize P B ∧ blkHasAtt B ∧ blkSigma B / (G.n : ℝ) ^ 10 ≤ blockScale G T D B
  let sigList : List ℝ := (D.cutEdges.image G'.w).toList
  let alignedScalesFor : ℝ → List ℝ := fun σ =>
    (List.finRange P.numBlocks).filterMap fun B =>
      if blkAligned B ∧ blkSigma B = σ then some (blockScale G T D B) else none
  let loFor : ℝ → ℝ := fun σ => (alignedScalesFor σ).foldr min σ
  have hloFor_le : ∀ σ, loFor σ ≤ σ := by
    intro σ; dsimp only [loFor]
    induction (alignedScalesFor σ) with
    | nil => exact le_refl _
    | cons a rest ih => exact le_trans (min_le_right _ _) ih
  have hloFor_le_mem : ∀ σ s, s ∈ alignedScalesFor σ → loFor σ ≤ s := by
    intro σ s hs; dsimp only [loFor]
    generalize alignedScalesFor σ = l at hs ⊢
    induction l with
    | nil => cases hs
    | cons a rest ih =>
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hs')
  have hloFor_pos : ∀ σ, 0 < σ → 0 < loFor σ := by
    intro σ hσ
    have hge : σ / (G.n : ℝ) ^ 10 ≤ loFor σ := by
      dsimp only [loFor]
      have haux : ∀ l : List ℝ, (∀ s ∈ l, σ / (G.n : ℝ) ^ 10 ≤ s) →
          σ / (G.n : ℝ) ^ 10 ≤ l.foldr min σ := by
        intro l hl
        induction l with
        | nil =>
          simp only [List.foldr_nil]
          have hN1 : (1 : ℝ) ≤ (G.n : ℝ) ^ 10 := one_le_pow₀ (by exact_mod_cast G.n_pos)
          rw [div_le_iff₀ (by positivity)]; nlinarith
        | cons a rest ih =>
          exact le_min (hl a List.mem_cons_self) (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))
      apply haux; intro s hs
      obtain ⟨B, _, hfm⟩ := List.mem_filterMap.mp hs
      split_ifs at hfm with h1
      · cases hfm; rw [← h1.2]; exact h1.1.2.2
    have hdiv_pos : 0 < σ / (G.n : ℝ) ^ 10 := div_pos hσ (pow_pos (by exact_mod_cast G.n_pos) 10)
    linarith
  let globIntervals : List (ℝ × ℝ) := sigList.map fun σ => (loFor σ, (G.n : ℝ) ^ 16 * σ)
  have hglobInt_pos : ∀ p ∈ globIntervals, 0 < p.1 ∧ p.1 ≤ p.2 := by
    intro p hp
    obtain ⟨σ, hσm, rfl⟩ := List.mem_map.mp hp
    rw [Finset.mem_toList] at hσm
    obtain ⟨ec, _, rfl⟩ := Finset.mem_image.mp hσm
    have hpos := G'.w_pos ec
    have hN1 : (1 : ℝ) ≤ (G.n : ℝ) ^ 16 := one_le_pow₀ (by exact_mod_cast G.n_pos)
    exact ⟨hloFor_pos _ hpos, (hloFor_le _).trans (by nlinarith)⟩
  let globPair := buildMergedDoublingGrid globIntervals hglobInt_pos
  let globGrid := globPair.1
  have hglobCov := globPair.2
  have hglob_cor : ∀ e ∈ D.cutEdges,
      ∃ k : Fin globGrid.len, globGrid.base k ≤ G'.w e ∧ G'.w e < 2 * globGrid.base k := by
    intro e he
    have hmem : (loFor (G'.w e), (G.n : ℝ) ^ 16 * G'.w e) ∈ globIntervals :=
      List.mem_map.mpr ⟨G'.w e, Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨e, he, rfl⟩), rfl⟩
    have hN1 : (1 : ℝ) ≤ (G.n : ℝ) ^ 16 := one_le_pow₀ (by exact_mod_cast G.n_pos)
    exact hglobCov _ hmem (G'.w e) (hloFor_le _) (by nlinarith [G'.w_pos e])
  have hglob_th : ∀ (z : StateVertex P) {th : ℝ}, theta P z = (th : WithTop ℝ) →
      ∃ k : Fin globGrid.len, globGrid.base k ≤ th ∧ th < 2 * globGrid.base k := by
    intro z th hth
    have hlt : theta P z < ⊤ := by rw [hth]; exact WithTop.coe_lt_top _
    obtain ⟨σ, ⟨ec, hec, rfl⟩, hσpos, hbounds⟩ := hcorridor_ex z hlt
    obtain ⟨hσ_le, hth_le⟩ := hbounds th hth
    have ⟨hpoly, _⟩ := local_poly_factor_le G T hN D
    have hth_le16 : th ≤ (G.n : ℝ) ^ 16 * G'.w ec := by
      have h8 : th ≤ (G.n : ℝ) ^ 8 * G'.w ec := by
        calc th ≤ (3 * (D.h : ℝ) * (P.K : ℝ) ^ 2) * ((G.n : ℝ) ^ 3 * G'.w ec) := by linarith
          _ ≤ (G.n : ℝ) ^ 5 * ((G.n : ℝ) ^ 3 * G'.w ec) := mul_le_mul_of_nonneg_right hpoly (by positivity)
          _ = (G.n : ℝ) ^ 8 * G'.w ec := by ring
      have h816 : (G.n : ℝ) ^ 8 ≤ (G.n : ℝ) ^ 16 := pow_le_pow_right₀ (by exact_mod_cast G.n_pos) (by norm_num)
      exact h8.trans (mul_le_mul_of_nonneg_right h816 (le_of_lt hσpos))
    have hmem : (loFor (G'.w ec), (G.n : ℝ) ^ 16 * G'.w ec) ∈ globIntervals :=
      List.mem_map.mpr ⟨G'.w ec, Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨ec, hec, rfl⟩), rfl⟩
    exact hglobCov _ hmem th ((hloFor_le _).trans hσ_le) hth_le16
  have hglob_al_scale : ∀ B, blkAligned B →
      ∃ k : Fin globGrid.len, globGrid.base k ≤ blockScale G T D B ∧ blockScale G T D B < 2 * globGrid.base k := by
    intro B hAl
    have hσ_sp := hblkSigma_spec B hAl.2.1
    obtain ⟨ec, hec, hec_w⟩ := hσ_sp.1
    obtain ⟨thU, hthU⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B hAl.2.1))
    have hbounds := hσ_sp.2.2 thU hthU.symm
    have hAlB := aligned_block_bounds G T hmst hN D hAl.1 (hblkMinZ_spec B).1 hthU.symm hσ_sp.2.1 hbounds.2
    have h816 : (G.n : ℝ) ^ 8 ≤ (G.n : ℝ) ^ 16 := pow_le_pow_right₀ (by exact_mod_cast G.n_pos) (by norm_num)
    have hN16 : blockScale G T D B ≤ (G.n : ℝ) ^ 16 * blkSigma B :=
      (hAlB.1.trans hAlB.2.1).trans (mul_le_mul_of_nonneg_right h816 (le_of_lt hσ_sp.2.1))
    have hs_in : blockScale G T D B ∈ alignedScalesFor (blkSigma B) :=
      List.mem_filterMap.mpr ⟨B, List.mem_finRange B, by simp [hAl]⟩
    have hmem : (loFor (blkSigma B), (G.n : ℝ) ^ 16 * blkSigma B) ∈ globIntervals :=
      List.mem_map.mpr ⟨blkSigma B, Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨ec, hec, hec_w⟩), rfl⟩
    exact hglobCov _ hmem (blockScale G T D B) (hloFor_le_mem _ _ hs_in) hN16
  let blkCutoff : Fin P.numBlocks → ℝ := fun B =>
    if hAl : blkAligned B then globGrid.base (hglob_al_scale B hAl).choose else blockScale G T D B
  let localSteps : ℕ := Nat.clog 2 (3 * D.h * P.K ^ 2 + 1) + 1
  let sepUpper : Fin P.numBlocks → ℕ → ℝ := fun B r =>
    if blkHasAtt B then min ((2 : ℝ) ^ (r + 1) * blockScale G T D B) (blkSigma B / 2)
    else (2 : ℝ) ^ (r + 1) * blockScale G T D B
  refine
    { globGrid := globGrid
      blkHasAtt := blkHasAtt
      blkAligned := blkAligned
      blkCutoff := blkCutoff
      localSteps := localSteps
      sepUpper := sepUpper
      blkHasAtt_iff := fun _ => Iff.rfl
      blkAligned_ns := fun _ h => h.1
      blkCutoff_le_scale := fun B => by
        dsimp only [blkCutoff]; split_ifs with hAl
        · exact (hglob_al_scale B hAl).choose_spec.1
        · exact le_refl _
      blkCutoff_pos := fun B hns => by
        dsimp only [blkCutoff]; split_ifs with hAl
        · exact globGrid.base_pos _
        · have hz0 := (blockStates_nonempty P B).choose_spec
          exact (stateBlockScale_bounds G T D (nonsingleton_block_pos G T D hns (Finset.mem_filter.mp hz0).2)).1
      blkCutoff_notAligned := fun B hna => by dsimp only [blkCutoff]; rw [dif_neg hna]
      blkCutoff_aligned := fun B hAl => ⟨(hglob_al_scale B hAl).choose,
        by dsimp only [blkCutoff]; rw [dif_pos hAl], (hglob_al_scale B hAl).choose_spec.2⟩
      glob_covers_corridor := hglob_cor
      glob_covers_theta := hglob_th
      glob_covers_aligned_edge := fun B hAl e hge => by
        have hσ_sp := hblkSigma_spec B hAl.2.1
        obtain ⟨ec, hec, hec_w⟩ := hσ_sp.1
        obtain ⟨thU, hthU⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B hAl.2.1))
        have hbounds := hσ_sp.2.2 thU hthU.symm
        have hAlB := aligned_block_bounds G T hmst hN D hAl.1 (hblkMinZ_spec B).1 hthU.symm hσ_sp.2.1 hbounds.2
        have hw_le : (blockMultigraph P B).w e ≤ (G.n : ℝ) ^ 16 * blkSigma B := by
          let t := (blockEdgeList P B)[e]
          have ht_mem : t ∈ blockEdgeList P B := List.getElem_mem e.isLt
          let i := t.1
          let j := t.2.1
          let f := t.2.2
          have harc := (mem_blockEdgeList P B i j f).mp ht_mem
          have hteq : (i,j,f) = t := rfl
          have hwf : (blockMultigraph P B).w e = G'.w f := by change G'.w t.2.2 = G'.w f; rw [← hteq]
          rw [hwf]
          exact (block_intrastate_edge_le G T hN D (blockStateEquiv P B i).2 harc).trans (le_of_lt hAlB.2.2.2)
        set kB := (hglob_al_scale B hAl).choose
        have hge_kB : globGrid.base kB ≤ (blockMultigraph P B).w e := by simpa [blkCutoff, hAl] using hge
        by_cases hlt2 : (blockMultigraph P B).w e < 2 * globGrid.base kB
        · exact ⟨kB, hge_kB, hlt2⟩
        · push Not at hlt2
          have hkB_gt := (hglob_al_scale B hAl).choose_spec.2
          have hs_in : blockScale G T D B ∈ alignedScalesFor (blkSigma B) :=
            List.mem_filterMap.mpr ⟨B, List.mem_finRange B, by simp [hAl]⟩
          have hlo_le : loFor (blkSigma B) ≤ (blockMultigraph P B).w e :=
            (hloFor_le_mem _ _ hs_in).trans (le_of_lt (lt_of_lt_of_le hkB_gt hlt2))
          have hmem : (loFor (blkSigma B), (G.n : ℝ) ^ 16 * blkSigma B) ∈ globIntervals :=
            List.mem_map.mpr ⟨blkSigma B, Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨ec, hec, hec_w⟩), rfl⟩
          exact hglobCov _ hmem _ hlo_le hw_le
      localSteps_cov := fun B hns e => by
        let t := (blockEdgeList P B)[e]
        have ht_mem : t ∈ blockEdgeList P B := List.getElem_mem e.isLt
        let i := t.1
        let j := t.2.1
        let f := t.2.2
        have harc := (mem_blockEdgeList P B i j f).mp ht_mem
        have hteq : (i,j,f) = t := rfl
        have hwf : (blockMultigraph P B).w e = G'.w f := by change G'.w t.2.2 = G'.w f; rw [← hteq]
        rw [hwf]
        have hle := block_intrastate_edge_le G T hN D (blockStateEquiv P B i).2 harc
        have hs_pos : 0 < blockScale G T D B := by
          have hz0 := (blockStates_nonempty P B).choose_spec
          exact (stateBlockScale_bounds G T D (nonsingleton_block_pos G T D hns (Finset.mem_filter.mp hz0).2)).1
        have hpow : (3 * (D.h : ℝ) * (P.K : ℝ) ^ 2) < (2 : ℝ) ^ localSteps := by
          have hnat : 3 * D.h * P.K ^ 2 + 1 ≤ 2 ^ Nat.clog 2 (3 * D.h * P.K ^ 2 + 1) :=
            Nat.le_pow_clog (by norm_num) _
          have hnat2 : 3 * D.h * P.K ^ 2 < 2 ^ localSteps := by
            have hstep : 2 ^ localSteps = 2 ^ Nat.clog 2 (3 * D.h * P.K ^ 2 + 1) * 2 := by
              dsimp only [localSteps]; rw [Nat.pow_succ]
            omega
          exact_mod_cast hnat2
        nlinarith
      sepUpper_le_double := fun B r => by
        dsimp only [sepUpper]; split_ifs; exact min_le_left _ _; exact le_refl _
      sepUpper_mono := fun B {r1 r2} h12 => by
        dsimp only [sepUpper]
        have hpow : (2 : ℝ) ^ (r1 + 1) ≤ (2 : ℝ) ^ (r2 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hm := mul_le_mul_of_nonneg_right hpow (blockScale_nonneg G T D B)
        split_ifs
        · exact min_le_min hm (le_refl _)
        · exact hm
      unaligned_spec := fun B hns hna hAtt => by
        obtain ⟨thU, hthU⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hblkMinZ_lt B hAtt))
        have hσ_sp := hblkSigma_spec B hAtt
        have hunal : blockScale G T D B < blkSigma B / (G.n : ℝ) ^ 10 := by
          by_contra hge; push Not at hge; exact hna ⟨hns, hAtt, hge⟩
        have ⟨_, hedge_lt, hth_const⟩ := unaligned_block_properties G T hmst hN D
          (hblkMinZ_spec B).1 (hblkMinZ_spec B).2 hthU.symm hσ_sp.2.1 (hσ_sp.2.2 thU hthU.symm).1 hunal
        obtain ⟨kStar, hk1, hk2⟩ := hglob_th (blkMinZ B) hthU.symm
        have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
        have hN10 : (2 : ℝ) ≤ (G.n : ℝ) ^ 10 := by
          have : 2 ≤ G.n ^ 10 := by calc 2 ≤ G.n := by omega
            _ = G.n ^ 1 := (pow_one _).symm
            _ ≤ G.n ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
          exact_mod_cast this
        have hsc_lt : blockScale G T D B < blkSigma B / 2 :=
          lt_of_lt_of_le hunal (div_le_div_of_nonneg_left (le_of_lt hσ_sp.2.1) (by norm_num) hN10)
        refine ⟨thU, blkSigma B, kStar, hσ_sp.2.1, (hσ_sp.2.2 thU hthU.symm).1, hsc_lt,
          hth_const, hedge_lt, fun r => by dsimp only [sepUpper]; rw [if_pos hAtt],
          hk1, hk2, by linarith [(hσ_sp.2.2 thU hthU.symm).1]⟩
      noAtt_sepUpper := fun B hno r => by dsimp only [sepUpper]; rw [if_neg hno] }

/-- Block isolation lemma: if no state in `B` has `theta` satisfying `leW`, then `JoinConnected leW`
from any `z ∈ B` stays inside `B`. -/
private theorem joinConnected_block_isol
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks} {leW : ℝ → Prop}
    (hno_att : ∀ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B →
      ∀ th : ℝ, theta (localRadialParams G T D) z = (th : WithTop ℝ) → ¬ leW th)
    {z y : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B)
    (hconn : JoinConnected G T D leW z y) :
    (localRadialParams G T D).blockOf y = B := by
  let P := localRadialParams G T D
  have hgen : ∀ v : JoinVertex G T D, Relation.ReflTransGen (JoinEdge G T D leW) (.inl z) v →
      ∃ w : StateVertex P, v = .inl w ∧ P.blockOf w = B := by
    intro v hv
    induction hv with
    | refl => exact ⟨z, rfl, hz⟩
    | @tail a b _ hab ih =>
      obtain ⟨w, rfl, hwB⟩ := ih
      cases b with
      | inl w' =>
        obtain ⟨_, hbm, _⟩ := hab
        obtain ⟨f, harc, _⟩ := hasArc_of_isBlockMSTEdge P hbm
        exact ⟨w', rfl,
          ((P.blockOf_eq_iff w' w).mpr (Relation.ReflTransGen.single ⟨f, P.hasArc_intrastate_symm harc⟩)).trans hwB⟩
      | inr p =>
        obtain ⟨_, th, hth, hlw⟩ := hab
        exact absurd hlw (hno_att w hwB th hth)
  obtain ⟨w, heq, hwB⟩ := hgen (.inl y) hconn
  cases heq; exact hwB

private theorem joinConnected_tiny_isol (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D)
    {B : Fin (localRadialParams G T D).numBlocks} (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {leW : ℝ → Prop} (hbelow : ∀ a : ℝ, leW a → a < ctx.blkCutoff B)
    {z y : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B)
    (hconn : JoinConnected G T D leW z y) :
    (localRadialParams G T D).blockOf y = B := by
  apply joinConnected_block_isol G T D _ hz hconn
  intro w hwB th hth hlw
  have hlt := hbelow th hlw
  have hw_pos := nonsingleton_block_pos G T D hns hwB
  have ⟨_, hs_le_r, _⟩ := stateBlockScale_bounds G T D hw_pos
  rw [← blockScale_eq_stateBlockScale G T D B hwB] at hs_le_r
  have hB0_lt := (local_supportbase G T hmst hN D w).1.mpr (by rw [hth]; exact WithTop.coe_lt_top _)
  obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
  have hr_le_th := ((local_supportbase G T hmst hN D w).2 b0 th hb0.symm hth).1
  linarith [ctx.blkCutoff_le_scale B]

/-- Predicate that a state `z` is globally active at threshold `W`. -/
private def IsGlobActive (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D) (W : ℝ)
    (z : StateVertex (localRadialParams G T D)) : Prop :=
  theta (localRadialParams G T D) z < (W : WithTop ℝ) ∨
    (ctx.blkAligned ((localRadialParams G T D).blockOf z) ∧
      ctx.blkCutoff ((localRadialParams G T D).blockOf z) < W)

/-- No state in a nonsingleton block `B` can be `IsGlobActive W` when `W ≤ ctx.blkCutoff B` (aligned)
or `W ≤ thU` (unaligned) or `¬ ctx.blkHasAtt B` (no-attachment). -/
private theorem not_globActive_in_block (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D)
    {B : Fin (localRadialParams G T D).numBlocks} (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {W : ℝ} {z : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B)
    (hW : (ctx.blkAligned B → W ≤ ctx.blkCutoff B) ∧
          (¬ ctx.blkAligned B → ∀ th : ℝ, theta (localRadialParams G T D) z = (th : WithTop ℝ) → W ≤ th)) :
    ¬ IsGlobActive G T hmst hN D ctx W z := by
  intro hact
  rcases hact with hth_lt | ⟨hAl, hcut_lt⟩
  · by_cases hAl : ctx.blkAligned B
    · obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_trans hth_lt (WithTop.coe_lt_top _)))
      have hth_lt' := WithTop.coe_lt_coe.mp (hth ▸ hth_lt)
      have hz_pos := nonsingleton_block_pos G T D hns hz
      have ⟨_, hs_le_r, _⟩ := stateBlockScale_bounds G T D hz_pos
      rw [← blockScale_eq_stateBlockScale G T D B hz] at hs_le_r
      have hB0_lt := (local_supportbase G T hmst hN D z).1.mpr (by rw [← hth]; exact WithTop.coe_lt_top _)
      obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
      have hr_le_th := ((local_supportbase G T hmst hN D z).2 b0 th hb0.symm hth.symm).1
      linarith [ctx.blkCutoff_le_scale B, hW.1 hAl]
    · obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_trans hth_lt (WithTop.coe_lt_top _)))
      have hth_lt' := WithTop.coe_lt_coe.mp (hth ▸ hth_lt)
      linarith [hW.2 hAl th hth.symm]
  · rw [hz] at hAl hcut_lt
    linarith [hW.1 hAl]

/-- Key helper: if `z ∈ B` (nonsingleton) is `JoinConnected (< 2 * base k)` to a state `z_act`
satisfying `IsGlobActive (2 * base k) z_act`, then:
- `ctx.blkCutoff B ≤ ctx.globGrid.base k`
- if `¬ ctx.blkAligned B`, then `ctx.blkHasAtt B` AND `∀ r, ctx.sepUpper B r < ctx.globGrid.base k`! -/
private theorem active_overlap_block_bound (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D)
    {B : Fin (localRadialParams G T D).numBlocks} (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {k : Fin ctx.globGrid.len}
    {z0 zact : StateVertex (localRadialParams G T D)} (hz0 : (localRadialParams G T D).blockOf z0 = B)
    (hconn : JoinConnected G T D (· < 2 * ctx.globGrid.base k) z0 zact)
    (hact : IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) zact) :
    ctx.blkCutoff B ≤ ctx.globGrid.base k ∧
    (¬ ctx.blkAligned B → ctx.blkHasAtt B ∧ ∀ r, ctx.sepUpper B r < ctx.globGrid.base k) := by
  by_cases hAl : ctx.blkAligned B
  · refine ⟨?_, fun hna => absurd hAl hna⟩
    obtain ⟨kB, hcut_eq, _⟩ := ctx.blkCutoff_aligned B hAl
    rw [hcut_eq]
    by_contra hlt_k; push Not at hlt_k
    have hk_lt : k.val < kB.val := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [show k = kB from Fin.ext heq.symm] at hlt_k; exact lt_irrefl _ hlt_k
      · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kB]
    have h2k_le : 2 * ctx.globGrid.base k ≤ ctx.blkCutoff B := by
      rw [hcut_eq]; exact ctx.globGrid.base_strictMono hk_lt
    have hzactB : (localRadialParams G T D).blockOf zact = B :=
      joinConnected_tiny_isol G T hmst hN D ctx hns (fun a ha => lt_of_lt_of_le ha h2k_le) hz0 hconn
    exact not_globActive_in_block G T hmst hN D ctx hns hzactB ⟨fun _ => h2k_le, fun hna => absurd hAl hna⟩ hact
  · have hAtt : ctx.blkHasAtt B := by
      by_contra hno
      have hzactB : (localRadialParams G T D).blockOf zact = B := by
        apply joinConnected_block_isol G T D _ hz0 hconn
        intro w hwB th hth _; exact hno ((ctx.blkHasAtt_iff B).mpr ⟨w, hwB, by rw [hth]; exact WithTop.coe_lt_top _⟩)
      exact not_globActive_in_block G T hmst hN D ctx hns hzactB
        ⟨fun h => absurd h hAl, fun _ th hth =>
          absurd ((ctx.blkHasAtt_iff B).mpr ⟨zact, hzactB, by rw [hth]; exact WithTop.coe_lt_top _⟩) hno⟩ hact
    obtain ⟨thU, σU, kStar, _, _, hsc_lt, hth_const, _, hsep_eq, hkS1, _, hsig_lt⟩ :=
      ctx.unaligned_spec B hns hAl hAtt
    have hkStar_le : kStar.val ≤ k.val := by
      by_contra hgt; push Not at hgt
      have h2k_le := ctx.globGrid.base_strictMono hgt
      have hzactB : (localRadialParams G T D).blockOf zact = B := by
        apply joinConnected_block_isol G T D _ hz0 hconn
        intro w hwB th hth hlt
        have := WithTop.coe_injective (hth.symm.trans (hth_const w hwB)); linarith
      exact not_globActive_in_block G T hmst hN D ctx hns hzactB
        ⟨fun h => absurd h hAl, fun _ th hth => by
          have := WithTop.coe_injective (hth.symm.trans (hth_const zact hzactB)); linarith⟩ hact
    have hbase_le : ctx.globGrid.base kStar ≤ ctx.globGrid.base k := by
      rcases eq_or_lt_of_le hkStar_le with heq | hlt
      · rw [show kStar = k from Fin.ext heq]
      · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos kStar]
    have hcut_eq := ctx.blkCutoff_notAligned B hAl
    refine ⟨by linarith, fun _ => ⟨hAtt, fun r => ?_⟩⟩
    rw [hsep_eq r]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hsig_lt hbase_le)

set_option maxHeartbeats 600000 in
/-- Classify any `JoinEdge G T D leP` path starting at `.inl x0` into either an intra-block
`blockMST` path or a global-grid path at some `k : Fin ctx.globGrid.len`. -/
private theorem join_path_classify (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (ctx : GeneralGridCtx G T hmst hN D)
    {leP : ℝ → Prop} (_hleP0 : leP 0) (hleP_down : ∀ {a c : ℝ}, a ≤ c → leP c → leP a)
    (x0 : StateVertex (localRadialParams G T D)) (b : JoinVertex G T D)
    (hab : Relation.ReflTransGen (JoinEdge G T D leP) (.inl x0) b) :
    (∃ (y : StateVertex (localRadialParams G T D)) (w : ℝ),
      b = .inl y ∧ (localRadialParams G T D).blockOf y = (localRadialParams G T D).blockOf x0 ∧
      (y = x0 ∨ (0 < w ∧ leP w ∧
        (∃ e ∈ (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges,
          (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).w e = w) ∧
        Relation.ReflTransGen (JoinEdge G T D (· ≤ w)) (.inl x0) (.inl y)))) ∨
    (∃ (k : Fin ctx.globGrid.len),
      leP (ctx.globGrid.base k) ∧
      Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k)) (.inl x0) b ∧
      (∃ z : StateVertex (localRadialParams G T D),
        Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k)) (.inl x0) (.inl z) ∧
        IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) z)) := by
  have hlift_join : ∀ {P1 P2 : ℝ → Prop}, (∀ a, P1 a → P2 a) →
      ∀ {a c : JoinVertex G T D},
        Relation.ReflTransGen (JoinEdge G T D P1) a c →
        Relation.ReflTransGen (JoinEdge G T D P2) a c := by
    intro P1 P2 h12 a c h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      refine Relation.ReflTransGen.tail ih ?_
      cases u <;> cases v
      · obtain ⟨w, hbm, h1⟩ := huv; exact ⟨w, hbm, h12 w h1⟩
      · obtain ⟨hown, th, hth, h1⟩ := huv; exact ⟨hown, th, hth, h12 th h1⟩
      · obtain ⟨hown, th, hth, h1⟩ := huv; exact ⟨hown, th, hth, h12 th h1⟩
      · obtain ⟨e, he, h1, hor⟩ := huv; exact ⟨e, he, h12 _ h1, hor⟩
  have hact_mono : ∀ {W1 W2 : ℝ} {z : StateVertex (localRadialParams G T D)}, W1 ≤ W2 →
      IsGlobActive G T hmst hN D ctx W1 z → IsGlobActive G T hmst hN D ctx W2 z := by
    intro W1 W2 z h12 h
    rcases h with h1 | ⟨h1, h2⟩
    · exact Or.inl (lt_of_lt_of_le h1 (WithTop.coe_le_coe.mpr h12))
    · exact Or.inr ⟨h1, lt_of_lt_of_le h2 h12⟩
  have hbm_edge_mem : ∀ {y1 y2 : StateVertex (localRadialParams G T D)} {w : ℝ},
      IsBlockMSTEdge (localRadialParams G T D) y1 y2 w →
      (localRadialParams G T D).blockOf y2 = (localRadialParams G T D).blockOf y1 ∧ 0 < w ∧
      ∃ e ∈ (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf y1)).edges,
        (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf y1)).w e = w := by
    intro y1 y2 w hbm
    obtain ⟨B, e, he, hw, hor⟩ := hbm
    have hB1 : (localRadialParams G T D).blockOf y1 = B := by
      rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> exact (blockStateEquiv (localRadialParams G T D) B _).2
    have hB2 : (localRadialParams G T D).blockOf y2 = B := by
      rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [← h2]; rw [← h1]] <;> exact (blockStateEquiv (localRadialParams G T D) B _).2
    have hwpos : 0 < w := by rw [← hw]; exact blockMultigraph_w_pos (localRadialParams G T D) B e
    subst hB1; exact ⟨hB2, hwpos, e, he, hw⟩
  have hns_of_edge : ∀ (B : Fin (localRadialParams G T D).numBlocks)
      (e : Fin (blockMultigraph (localRadialParams G T D) B).m),
      e ∈ (blockMST (localRadialParams G T D) B).edges → 2 ≤ blockSize (localRadialParams G T D) B := by
    intro B e he
    have hcard := (blockMST (localRadialParams G T D) B).card_edges (blockSize_pos (localRadialParams G T D) B)
    have hpos_e : 1 ≤ (blockMST (localRadialParams G T D) B).edges.card := Finset.card_pos.mpr ⟨e, he⟩
    change (blockMST (localRadialParams G T D) B).edges.card + 1 = blockSize (localRadialParams G T D) B at hcard; omega
  induction hab with
  | refl => exact Or.inl ⟨x0, 0, rfl, rfl, Or.inl rfl⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨y, w1, rfl, hyB, hy_eq | ⟨hw1_pos, hw1_le, ⟨e1, he1, hwe1⟩, hpath1⟩⟩ | ⟨k1, hk1_le, hpath1, z1, hz1_path, hz1_act⟩
    · subst hy_eq
      cases d with
      | inl y' =>
        obtain ⟨w2, hbm, hw2_le⟩ := hcd
        obtain ⟨hy'B, hw2_pos, e2, he2, hwe2⟩ := hbm_edge_mem hbm
        have hstep : JoinEdge G T D (· ≤ w2) (.inl y) (.inl y') := ⟨w2, hbm, le_refl w2⟩
        have hrt : Relation.ReflTransGen (JoinEdge G T D (· ≤ w2)) (.inl y) (.inl y') :=
          Relation.ReflTransGen.single hstep
        exact Or.inl ⟨y', w2, rfl, hy'B, Or.inr ⟨hw2_pos, hw2_le, ⟨e2, he2, hwe2⟩, hrt⟩⟩
      | inr p =>
        obtain ⟨hown, th, hth, hth_le⟩ := hcd
        obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_theta y hth
        have hstep : JoinEdge G T D (· < 2 * ctx.globGrid.base k) (.inl y) (.inr p) := ⟨hown, th, hth, hk2⟩
        have hrt : Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k)) (.inl y) (.inr p) :=
          Relation.ReflTransGen.single hstep
        exact Or.inr ⟨k, hleP_down hk1 hth_le, hrt,
          y, Relation.ReflTransGen.refl, Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hk2)⟩
    · cases d with
      | inl y' =>
        obtain ⟨w2, hbm, hw2_le⟩ := hcd
        obtain ⟨hy'B, hw2_pos, hex2⟩ := hbm_edge_mem hbm
        rw [hyB] at hy'B hex2
        obtain ⟨e2, he2, hwe2⟩ := hex2
        rcases le_total w1 w2 with h12 | h12
        · have hstep : JoinEdge G T D (· ≤ w2) (.inl y) (.inl y') := ⟨w2, hbm, le_refl w2⟩
          exact Or.inl ⟨y', w2, rfl, hy'B, Or.inr ⟨hw2_pos, hw2_le, ⟨e2, he2, hwe2⟩,
            Relation.ReflTransGen.tail (hlift_join (fun a ha => ha.trans h12) hpath1) hstep⟩⟩
        · have hstep : JoinEdge G T D (· ≤ w1) (.inl y) (.inl y') := ⟨w2, hbm, h12⟩
          exact Or.inl ⟨y', w1, rfl, hy'B, Or.inr ⟨hw1_pos, hw1_le, ⟨e1, he1, hwe1⟩,
            Relation.ReflTransGen.tail hpath1 hstep⟩⟩
      | inr p =>
        obtain ⟨hown, th, hth, hth_le⟩ := hcd
        obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_theta y hth
        by_cases hw1_lt : w1 < 2 * ctx.globGrid.base k
        · have hstep : JoinEdge G T D (· < 2 * ctx.globGrid.base k) (.inl y) (.inr p) := ⟨hown, th, hth, hk2⟩
          refine Or.inr ⟨k, hleP_down hk1 hth_le,
            Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_le_of_lt ha hw1_lt) hpath1) hstep,
            y, hlift_join (fun a ha => lt_of_le_of_lt ha hw1_lt) hpath1,
            Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hk2)⟩
        · push Not at hw1_lt
          have hns0 := hns_of_edge ((localRadialParams G T D).blockOf x0) e1 he1
          have hAtt0 : ctx.blkHasAtt ((localRadialParams G T D).blockOf x0) :=
            (ctx.blkHasAtt_iff _).mpr ⟨y, hyB, by rw [hth]; exact WithTop.coe_lt_top _⟩
          have hAl0 : ctx.blkAligned ((localRadialParams G T D).blockOf x0) := by
            by_contra hna
            obtain ⟨thU, σU, _, hσpos, hσle, _, hth_const, hedge_lt, _, _, _, _⟩ :=
              ctx.unaligned_spec ((localRadialParams G T D).blockOf x0) hns0 hna hAtt0
            have := WithTop.coe_injective (hth.symm.trans (hth_const y hyB))
            have hlt := hedge_lt e1 he1; rw [hwe1] at hlt; linarith
          have hcut_le : ctx.blkCutoff ((localRadialParams G T D).blockOf x0) ≤ w1 := by
            have hy_pos := nonsingleton_block_pos G T D hns0 hyB
            have ⟨_, hs_le_r, _⟩ := stateBlockScale_bounds G T D hy_pos
            rw [← blockScale_eq_stateBlockScale G T D ((localRadialParams G T D).blockOf x0) hyB] at hs_le_r
            have hB0_lt := (local_supportbase G T hmst hN D y).1.mpr (by rw [hth]; exact WithTop.coe_lt_top _)
            obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
            have hr_le_th := ((local_supportbase G T hmst hN D y).2 b0 th hb0.symm hth).1
            linarith [ctx.blkCutoff_le_scale ((localRadialParams G T D).blockOf x0)]
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_aligned_edge ((localRadialParams G T D).blockOf x0) hAl0 e1 (hwe1.symm ▸ hcut_le)
          rw [hwe1] at hk2_1 hk2_2
          have hth_lt2 : th < 2 * ctx.globGrid.base k2 := lt_of_lt_of_le hk2 (hw1_lt.trans (le_of_lt hk2_2))
          have hstep : JoinEdge G T D (· < 2 * ctx.globGrid.base k2) (.inl y) (.inr p) := ⟨hown, th, hth, hth_lt2⟩
          exact Or.inr ⟨k2, hleP_down hk2_1 hw1_le,
            Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_le_of_lt ha hk2_2) hpath1) hstep,
            y, hlift_join (fun a ha => lt_of_le_of_lt ha hk2_2) hpath1,
            Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hth_lt2)⟩
    · cases c with
      | inl y =>
        cases d with
        | inl y' =>
          obtain ⟨w2, hbm, hw2_le⟩ := hcd
          by_cases hw2_lt : w2 < 2 * ctx.globGrid.base k1
          · exact Or.inr ⟨k1, hk1_le, Relation.ReflTransGen.tail hpath1 ⟨w2, hbm, hw2_lt⟩, z1, hz1_path, hz1_act⟩
          · push Not at hw2_lt
            obtain ⟨_, _, e2, he2, hwe2⟩ := hbm_edge_mem hbm
            have hnsy := hns_of_edge ((localRadialParams G T D).blockOf y) e2 he2
            have hsymm_k1 : ∀ {u v : JoinVertex G T D},
                Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k1)) u v →
                Relation.ReflTransGen (JoinEdge G T D (· < 2 * ctx.globGrid.base k1)) v u := by
              intro u v h
              induction h with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hst ihs => exact Relation.ReflTransGen.head (joinEdge_symm G T D hst) ihs
            have hy_z1 : JoinConnected G T D (· < 2 * ctx.globGrid.base k1) y z1 :=
              Relation.ReflTransGen.trans (hsymm_k1 hpath1) hz1_path
            have ⟨hcut_le_k1, hna_spec⟩ := active_overlap_block_bound G T hmst hN D ctx hnsy rfl hy_z1 hz1_act
            have hAl_y : ctx.blkAligned ((localRadialParams G T D).blockOf y) := by
              by_contra hna
              obtain ⟨hAtt, _⟩ := hna_spec hna
              obtain ⟨_, σU, kStar, _, _, _, _, hedge_lt, hsep_eq, _, _, hsig_lt⟩ :=
                ctx.unaligned_spec ((localRadialParams G T D).blockOf y) hnsy hna hAtt
              have hlt := hwe2 ▸ hedge_lt e2 he2
              have hw_ls := hwe2 ▸ ctx.localSteps_cov ((localRadialParams G T D).blockOf y) hnsy e2
              have hsep_ls := (hna_spec hna).2 ctx.localSteps
              have hle_min : w2 < min ((2 : ℝ) ^ (ctx.localSteps + 1) * blockScale G T D ((localRadialParams G T D).blockOf y)) (σU / 2) := by
                refine lt_min ?_ hlt
                have hs_nn := blockScale_nonneg G T D ((localRadialParams G T D).blockOf y)
                have : (2 : ℝ) ^ ctx.localSteps ≤ (2 : ℝ) ^ (ctx.localSteps + 1) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith
              rw [← hsep_eq ctx.localSteps] at hle_min
              linarith [ctx.globGrid.base_pos k1]
            have hcut_le_w2 : ctx.blkCutoff ((localRadialParams G T D).blockOf y) ≤ w2 := by linarith [ctx.globGrid.base_pos k1]
            obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_aligned_edge ((localRadialParams G T D).blockOf y) hAl_y e2 (hwe2.symm ▸ hcut_le_w2)
            rw [hwe2] at hk2_1 hk2_2
            have h12 : 2 * ctx.globGrid.base k1 ≤ 2 * ctx.globGrid.base k2 := by linarith
            exact Or.inr ⟨k2, hleP_down hk2_1 hw2_le,
              Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_lt_of_le ha h12) hpath1) ⟨w2, hbm, hk2_2⟩,
              z1, hlift_join (fun a ha => lt_of_lt_of_le ha h12) hz1_path, hact_mono h12 hz1_act⟩
        | inr p =>
          obtain ⟨hown, th, hth, hth_le⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_theta y hth
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr ⟨k2, hleP_down hk2_1 hth_le,
              Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨hown, th, hth, hk2_2⟩,
              z1, hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩
          · exact Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨hown, th, hth, lt_of_lt_of_le hk2_2 (by linarith)⟩,
              z1, hz1_path, hz1_act⟩
      | inr p =>
        cases d with
        | inl y =>
          obtain ⟨hown, th, hth, hth_le⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_theta y hth
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr ⟨k2, hleP_down hk2_1 hth_le,
              Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨hown, th, hth, hk2_2⟩,
              z1, hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩
          · exact Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨hown, th, hth, lt_of_lt_of_le hk2_2 (by linarith)⟩,
              z1, hz1_path, hz1_act⟩
        | inr q =>
          obtain ⟨e, he_cut, hwe_le, hor⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_corridor e he_cut
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr ⟨k2, hleP_down hk2_1 hwe_le,
              Relation.ReflTransGen.tail (hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨e, he_cut, hk2_2, hor⟩,
              z1, hlift_join (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩
          · exact Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨e, he_cut, lt_of_lt_of_le hk2_2 (by linarith), hor⟩,
              z1, hz1_path, hz1_act⟩

set_option maxHeartbeats 2000000 in
/-- **General-Branch Ordered Hierarchy (`N > 2 * (L N)^4`)** via `buildLaminarHierarchyWithRoot`. -/
noncomputable def generalLocalHierarchyWithRoot (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    { H : OrderedHierarchy (localStateGraph G T D) //
      H.c0 = 2 ∧ ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r } := by
  classical
  let P := localRadialParams G T D
  let DS := localStateGraph G T D
  let eqv := localStateEquiv G T D
  let ctx := mkGeneralGridCtx G T hmst hN D
  let sccLe : ℝ → Fin DS.N → Finset (Fin DS.N) := fun W u =>
    Finset.univ.filter fun v => StateDirSCC DS (fun i => DS.len i ≤ W) u v
  let sccLt : ℝ → Fin DS.N → Finset (Fin DS.N) := fun W u =>
    Finset.univ.filter fun v => StateDirSCC DS (fun i => DS.len i < W) u v
  let sccAll : Fin DS.N → Finset (Fin DS.N) := fun u =>
    Finset.univ.filter fun v => StateDirSCC DS (fun _ => True) u v
  let isSepBlk : Fin P.numBlocks → Prop := fun B => 2 ≤ blockSize P B ∧ ¬ ctx.blkAligned B
  let type1Cl : Finset (Finset (Fin DS.N)) :=
    (Finset.univ : Finset (Fin (localRadialParams G T D).numBlocks)).biUnion fun B =>
      if 2 ≤ blockSize (localRadialParams G T D) B then
        ((blockMST (localRadialParams G T D) B).edges.filter fun e =>
          (blockMultigraph (localRadialParams G T D) B).w e < ctx.blkCutoff B).biUnion fun e =>
          let w := (blockMultigraph (localRadialParams G T D) B).w e
          ((blockStates (localRadialParams G T D) B).image fun z => sccLe w (eqv z)).filter fun C =>
            ∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => DS.len i < w) u v
      else ∅
  let type2Cl : Finset (Finset (Fin DS.N)) :=
    (Finset.univ : Finset (Fin P.numBlocks)).biUnion fun B =>
      if isSepBlk B then
        (Finset.range ctx.localSteps).biUnion fun r =>
          let h0 := (2 : ℝ) ^ r * blockScale G T D B
          let u0 := ctx.sepUpper B r
          if h0 < u0 then
            ((blockStates P B).image fun z => sccLt u0 (eqv z)).filter fun C =>
              ∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => DS.len i < h0) u v
          else ∅
      else ∅
  let type3Cl : Finset (Finset (Fin DS.N)) :=
    (Finset.univ : Finset (Fin ctx.globGrid.len)).biUnion fun k =>
      let h0 := ctx.globGrid.base k
      let u0 := 2 * h0
      ((Finset.univ : Finset (Fin DS.N)).image fun u => sccLt u0 u).filter fun C =>
        (∃ u ∈ C, IsGlobActive G T hmst hN D ctx u0 (eqv.symm u)) ∧
        (∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => DS.len i < h0) u v)
  let leafCl : Finset (Finset (Fin DS.N)) := Finset.univ.image fun u : Fin DS.N => ({u} : Finset (Fin DS.N))
  let nonLeafCl : Finset (Finset (Fin DS.N)) := type1Cl ∪ type2Cl ∪ type3Cl
  let allClusters : Finset (Finset (Fin DS.N)) := leafCl ∪ nonLeafCl
  let IsLevelCluster : Finset (Fin DS.N) → ℝ → (Fin DS.M → Prop) → Prop := fun C h P_up =>
    0 < h ∧
    (∀ i, P_up i → DS.len i ≤ 2 * h) ∧
    (∀ i, DS.len i < h → P_up i) ∧
    (∀ u ∈ C, ∀ v : Fin DS.N, v ∈ C ↔ StateDirSCC DS P_up u v) ∧
    (∃ u ∈ C, ∃ v ∈ C, ¬ StateDirSCC DS (fun i => DS.len i < h) u v)
  -- Specs of Type 1, 2, 3 clusters:
  have htype1_spec : ∀ C ∈ type1Cl,
      ∃ (B : Fin P.numBlocks) (w : ℝ),
        2 ≤ blockSize P B ∧ 0 < w ∧ w < ctx.blkCutoff B ∧
        (∀ u ∈ C, P.blockOf (eqv.symm u) = B) ∧
        IsLevelCluster C w (fun i => DS.len i ≤ w) := by
    intro C hC
    simp only [type1Cl, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
    obtain ⟨B, hC⟩ := hC; split_ifs at hC with hns
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hC
      obtain ⟨e, ⟨_, he_lt⟩, ⟨z0, hz0, rfl⟩, hsplit⟩ := hC
      have hw_pos : 0 < (blockMultigraph (localRadialParams G T D) B).w e := blockMultigraph_w_pos (localRadialParams G T D) B e
      have hz0B : P.blockOf z0 = B := (Finset.mem_filter.mp hz0).2
      refine ⟨B, (blockMultigraph (localRadialParams G T D) B).w e, hns, hw_pos, he_lt, fun u hu => ?_, hw_pos,
        fun _ hi => by linarith, fun _ hi => le_of_lt hi, fun u hu v => ?_, hsplit⟩
      · have hscc := (Finset.mem_filter.mp hu).2
        have hjoin := (localStateGraph_scc_iff_join' G T hmst D
          (leW := (· ≤ (blockMultigraph (localRadialParams G T D) B).w e)) (le_of_lt hw_pos) (fun h1 h2 => le_trans h1 h2)
          (eqv z0) u).mp hscc
        rw [Equiv.symm_apply_apply] at hjoin
        exact joinConnected_tiny_isol G T hmst hN D ctx hns (fun a ha => lt_of_le_of_lt ha he_lt) hz0B hjoin
      · have hscc0 := (Finset.mem_filter.mp hu).2
        simp only [sccLe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hv => stateDirSCC_trans (stateDirSCC_symm hscc0) hv, fun huv => stateDirSCC_trans hscc0 huv⟩
    · exact absurd hC (Finset.notMem_empty _)
  have htype2_spec : ∀ C ∈ type2Cl,
      ∃ (B : Fin P.numBlocks) (r : ℕ),
        isSepBlk B ∧ r < ctx.localSteps ∧
        (2 : ℝ) ^ r * blockScale G T D B < ctx.sepUpper B r ∧
        ctx.sepUpper B r ≤ 2 * ((2 : ℝ) ^ r * blockScale G T D B) ∧
        (∀ u ∈ C, P.blockOf (eqv.symm u) = B) ∧
        IsLevelCluster C ((2 : ℝ) ^ r * blockScale G T D B) (fun i => DS.len i < ctx.sepUpper B r) := by
    intro C hC
    simp only [type2Cl, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
    obtain ⟨B, hC⟩ := hC; split_ifs at hC with hSep
    · simp only [Finset.mem_biUnion, Finset.mem_range] at hC
      obtain ⟨r, hr, hC⟩ := hC; split_ifs at hC with hlt
      · simp only [Finset.mem_filter, Finset.mem_image] at hC
        obtain ⟨⟨z0, hz0, rfl⟩, hsplit⟩ := hC
        have hz0B : P.blockOf z0 = B := (Finset.mem_filter.mp hz0).2
        have hs_pos : 0 < blockScale G T D B := by
          rw [blockScale_eq_stateBlockScale G T D B hz0B]
          exact (stateBlockScale_bounds G T D (nonsingleton_block_pos G T D hSep.1 hz0B)).1
        have hh0_pos : 0 < (2 : ℝ) ^ r * blockScale G T D B := mul_pos (pow_pos (by norm_num) r) hs_pos
        have hu0_pos : 0 < ctx.sepUpper B r := lt_trans hh0_pos hlt
        have hu0_le : ctx.sepUpper B r ≤ 2 * ((2 : ℝ) ^ r * blockScale G T D B) := by
          have := ctx.sepUpper_le_double B r; rw [pow_succ] at this; linarith
        refine ⟨B, r, hSep, hr, hlt, hu0_le, fun u hu => ?_, hh0_pos,
          fun _ hi => le_of_lt (lt_of_lt_of_le hi hu0_le), fun _ hi => lt_trans hi hlt, fun u hu v => ?_, hsplit⟩
        · have hscc := (Finset.mem_filter.mp hu).2
          have hjoin := (localStateGraph_scc_iff_join' G T hmst D
            (leW := (· < ctx.sepUpper B r)) hu0_pos (fun h1 h2 => lt_of_le_of_lt h1 h2)
            (eqv z0) u).mp hscc
          rw [Equiv.symm_apply_apply] at hjoin
          apply joinConnected_block_isol G T D _ hz0B hjoin
          intro w hwB th hth hlt_th
          have hAtt : ctx.blkHasAtt B := (ctx.blkHasAtt_iff B).mpr ⟨w, hwB, by rw [hth]; exact WithTop.coe_lt_top _⟩
          obtain ⟨thU, σU, _, hσpos, hσle, _, hth_const, _, hsep_eq, _, _, _⟩ := ctx.unaligned_spec B hSep.1 hSep.2 hAtt
          have := WithTop.coe_injective (hth.symm.trans (hth_const w hwB))
          rw [hsep_eq r] at hlt_th; have := lt_of_lt_of_le hlt_th (min_le_right _ _); linarith
        · have hscc0 := (Finset.mem_filter.mp hu).2
          simp only [sccLt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hv => stateDirSCC_trans (stateDirSCC_symm hscc0) hv, fun huv => stateDirSCC_trans hscc0 huv⟩
      · exact absurd hC (Finset.notMem_empty _)
    · exact absurd hC (Finset.notMem_empty _)
  have htype3_spec : ∀ C ∈ type3Cl,
      ∃ k : Fin ctx.globGrid.len,
        (∃ u ∈ C, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) ∧
        IsLevelCluster C (ctx.globGrid.base k) (fun i => DS.len i < 2 * ctx.globGrid.base k) := by
    intro C hC
    simp only [type3Cl, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image] at hC
    obtain ⟨k, ⟨u0, rfl⟩, hact, hsplit⟩ := hC
    have hk_pos := ctx.globGrid.base_pos k
    refine ⟨k, hact, hk_pos, fun _ hi => le_of_lt hi, fun _ hi => by linarith, fun u hu v => ?_, hsplit⟩
    have hscc0 := (Finset.mem_filter.mp hu).2
    simp only [sccLt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv => stateDirSCC_trans (stateDirSCC_symm hscc0) hv, fun huv => stateDirSCC_trans hscc0 huv⟩
  -- Overlap ordering lemmas (1 vs 3, 2 vs 3):
  have h13_order : ∀ {C1 C3 : Finset (Fin DS.N)}, ¬ Disjoint C1 C3 →
      ∀ (B : Fin P.numBlocks) (w : ℝ), 2 ≤ blockSize P B → w < ctx.blkCutoff B →
        (∀ u ∈ C1, P.blockOf (eqv.symm u) = B) → IsLevelCluster C1 w (fun i => DS.len i ≤ w) →
        ∀ k : Fin ctx.globGrid.len,
          (∃ u ∈ C3, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) →
          IsLevelCluster C3 (ctx.globGrid.base k) (fun i => DS.len i < 2 * ctx.globGrid.base k) →
          w < ctx.globGrid.base k ∧ C1 ⊆ C3 := by
    intro C1 C3 hnd B w hns hw_lt hC1B hC1_lc k ⟨uact, huact, hact⟩ hC3_lc
    obtain ⟨u0, hu01, hu03⟩ := Finset.not_disjoint_iff.mp hnd
    have hscc_0a := (hC3_lc.2.2.2.1 u0 hu03 uact).mp huact
    have hjoin_0a := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
      (by linarith [ctx.globGrid.base_pos k]) (fun a b => lt_of_le_of_lt a b) u0 uact).mp hscc_0a
    have ⟨hcut_le, _⟩ := active_overlap_block_bound G T hmst hN D ctx hns (hC1B u0 hu01) hjoin_0a hact
    have hw_lt_k : w < ctx.globGrid.base k := lt_of_lt_of_le hw_lt hcut_le
    refine ⟨hw_lt_k, fun u hu1 => (hC3_lc.2.2.2.1 u0 hu03 u).mpr
      (stateDirSCC_mono (fun _ hi => by linarith [ctx.globGrid.base_pos k]) ((hC1_lc.2.2.2.1 u0 hu01 u).mp hu1))⟩
  have h23_order : ∀ {C2 C3 : Finset (Fin DS.N)}, ¬ Disjoint C2 C3 →
      ∀ (B : Fin P.numBlocks) (r : ℕ), isSepBlk B →
        (∀ u ∈ C2, P.blockOf (eqv.symm u) = B) →
        IsLevelCluster C2 ((2 : ℝ) ^ r * blockScale G T D B) (fun i => DS.len i < ctx.sepUpper B r) →
        ∀ k : Fin ctx.globGrid.len,
          (∃ u ∈ C3, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) →
          IsLevelCluster C3 (ctx.globGrid.base k) (fun i => DS.len i < 2 * ctx.globGrid.base k) →
          ctx.sepUpper B r < ctx.globGrid.base k ∧ C2 ⊆ C3 := by
    intro C2 C3 hnd B r hSep hC2B hC2_lc k ⟨uact, huact, hact⟩ hC3_lc
    obtain ⟨u0, hu02, hu03⟩ := Finset.not_disjoint_iff.mp hnd
    have hscc_0a := (hC3_lc.2.2.2.1 u0 hu03 uact).mp huact
    have hjoin_0a := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
      (by linarith [ctx.globGrid.base_pos k]) (fun a b => lt_of_le_of_lt a b) u0 uact).mp hscc_0a
    have ⟨_, hna⟩ := active_overlap_block_bound G T hmst hN D ctx hSep.1 (hC2B u0 hu02) hjoin_0a hact
    have hlt_k : ctx.sepUpper B r < ctx.globGrid.base k := (hna hSep.2).2 r
    refine ⟨hlt_k, fun u hu2 => (hC3_lc.2.2.2.1 u0 hu03 u).mpr
      (stateDirSCC_mono (fun _ hi => by linarith [ctx.globGrid.base_pos k]) ((hC2_lc.2.2.2.1 u0 hu02 u).mp hu2))⟩
  -- Pairwise disjointness of `type1Cl`, `type2Cl`, `type3Cl`:
  have htype_disj_12 : ∀ C, C ∈ type1Cl → C ∈ type2Cl → False := by
    intro C h1 h2
    obtain ⟨B1, w1, _, _, hw1_lt, hC1B, hlc1⟩ := htype1_spec C h1
    obtain ⟨B2, r2, hSep2, _, _, _, hC2B, hlc2⟩ := htype2_spec C h2
    obtain ⟨u0, hu0, _, _, _⟩ := hlc1.2.2.2.2
    have hBeq : B1 = B2 := (hC1B u0 hu0).symm.trans (hC2B u0 hu0)
    subst hBeq
    have hcut_eq := ctx.blkCutoff_notAligned B1 hSep2.2
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ r2 := one_le_pow₀ (by norm_num)
    have hs_pos : 0 < blockScale G T D B1 := by linarith [ctx.blkCutoff_pos B1 hSep2.1, hcut_eq]
    have hw1_lt_h2 : w1 < (2 : ℝ) ^ r2 * blockScale G T D B1 := by nlinarith
    obtain ⟨u, hu, v, hv, hnot⟩ := hlc2.2.2.2.2
    exact hnot (stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hw1_lt_h2) ((hlc1.2.2.2.1 u hu v).mp hv))
  have htype_disj_13 : ∀ C, C ∈ type1Cl → C ∈ type3Cl → False := by
    intro C h1 h3
    obtain ⟨B1, w1, hns1, _, hw1_lt, hC1B, hlc1⟩ := htype1_spec C h1
    obtain ⟨k3, hact3, hlc3⟩ := htype3_spec C h3
    obtain ⟨u0, hu0, _, _, _⟩ := hlc1.2.2.2.2
    have ⟨hw_lt_k, _⟩ := h13_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0, hu0⟩) B1 w1 hns1 hw1_lt hC1B hlc1 k3 hact3 hlc3
    obtain ⟨u, hu, v, hv, hnot⟩ := hlc3.2.2.2.2
    exact hnot (stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hw_lt_k) ((hlc1.2.2.2.1 u hu v).mp hv))
  have htype_disj_23 : ∀ C, C ∈ type2Cl → C ∈ type3Cl → False := by
    intro C h2 h3
    obtain ⟨B2, r2, hSep2, _, _, _, hC2B, hlc2⟩ := htype2_spec C h2
    obtain ⟨k3, hact3, hlc3⟩ := htype3_spec C h3
    obtain ⟨u0, hu0, _, _, _⟩ := hlc2.2.2.2.2
    have ⟨hu_lt_k, _⟩ := h23_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0, hu0⟩) B2 r2 hSep2 hC2B hlc2 k3 hact3 hlc3
    obtain ⟨u, hu, v, hv, hnot⟩ := hlc3.2.2.2.2
    exact hnot (stateDirSCC_mono (fun _ hi => lt_trans hi hu_lt_k) ((hlc2.2.2.2.1 u hu v).mp hv))
  -- Canonical height and upper predicate on `nonLeafCl`:
  let heightFn : Finset (Fin DS.N) → ℝ := fun C =>
    if h1 : C ∈ type1Cl then (htype1_spec C h1).choose_spec.choose
    else if h2 : C ∈ type2Cl then
      (2 : ℝ) ^ (htype2_spec C h2).choose_spec.choose * blockScale G T D (htype2_spec C h2).choose
    else if h3 : C ∈ type3Cl then ctx.globGrid.base (htype3_spec C h3).choose
    else 0
  let upperPred : Finset (Fin DS.N) → Fin DS.M → Prop := fun C =>
    if h1 : C ∈ type1Cl then fun i => DS.len i ≤ (htype1_spec C h1).choose_spec.choose
    else if h2 : C ∈ type2Cl then fun i => DS.len i < ctx.sepUpper (htype2_spec C h2).choose (htype2_spec C h2).choose_spec.choose
    else if h3 : C ∈ type3Cl then fun i => DS.len i < 2 * ctx.globGrid.base (htype3_spec C h3).choose
    else fun _ => False
  have hcanon_lc : ∀ C ∈ nonLeafCl, IsLevelCluster C (heightFn C) (upperPred C) := by
    intro C hC
    simp only [nonLeafCl, Finset.mem_union] at hC
    rcases hC with (h1 | h2) | h3
    · dsimp only [heightFn, upperPred]; rw [dif_pos h1, dif_pos h1]
      exact (htype1_spec C h1).choose_spec.choose_spec.2.2.2.2
    · have hn1 : C ∉ type1Cl := fun h1 => htype_disj_12 C h1 h2
      dsimp only [heightFn, upperPred]; rw [dif_neg hn1, dif_pos h2, dif_neg hn1, dif_pos h2]
      exact (htype2_spec C h2).choose_spec.choose_spec.2.2.2.2.2
    · have hn1 : C ∉ type1Cl := fun h1 => htype_disj_13 C h1 h3
      have hn2 : C ∉ type2Cl := fun h2 => htype_disj_23 C h2 h3
      dsimp only [heightFn, upperPred]
      rw [dif_neg hn1, dif_neg hn2, dif_pos h3, dif_neg hn1, dif_neg hn2, dif_pos h3]
      exact (htype3_spec C h3).choose_spec.2
  have hnonLeaf_card2 : ∀ C ∈ nonLeafCl, 2 ≤ C.card := fun C hC => by
    obtain ⟨u, hu, v, hv, hnot⟩ := (hcanon_lc C hC).2.2.2.2
    exact Finset.one_lt_card.mpr ⟨u, hu, v, hv, fun he => hnot (he ▸ stateDirSCC_refl DS _ u)⟩
  have hmem_nonLeaf_of_card2 : ∀ C ∈ allClusters, 2 ≤ C.card → C ∈ nonLeafCl := by
    intro C hC h2
    rcases Finset.mem_union.mp hC with hl | hnl
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl; simp at h2
    · exact hnl
  -- Laminarity on `nonLeafCl`:
  have hpair_compare : ∀ {A B : Finset (Fin DS.N)}, A ∈ nonLeafCl → B ∈ nonLeafCl →
      ¬ Disjoint A B → A ⊆ B ∨ B ⊆ A := by
    intro A B hA hB hnd
    obtain ⟨u0, hu0A, hu0B⟩ := Finset.not_disjoint_iff.mp hnd
    simp only [nonLeafCl, Finset.mem_union] at hA hB
    rcases hA with (hA1 | hA2) | hA3 <;> rcases hB with (hB1 | hB2) | hB3
    · obtain ⟨_, wA, _, _, _, _, hlcA⟩ := htype1_spec A hA1
      obtain ⟨_, wB, _, _, _, _, hlcB⟩ := htype1_spec B hB1
      rcases le_total wA wB with hle | hle
      · left; intro u hu; exact (hlcB.2.2.2.1 u0 hu0B u).mpr (stateDirSCC_mono (fun _ hi => hi.trans hle) ((hlcA.2.2.2.1 u0 hu0A u).mp hu))
      · right; intro u hu; exact (hlcA.2.2.2.1 u0 hu0A u).mpr (stateDirSCC_mono (fun _ hi => hi.trans hle) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
    · obtain ⟨BA, wA, _, _, hwA_lt, hABlk, hlcA⟩ := htype1_spec A hA1
      obtain ⟨BB, rB, hSepB, _, hrB_lt, _, hBBlk, hlcB⟩ := htype2_spec B hB2
      have hBeq : BA = BB := (hABlk u0 hu0A).symm.trans (hBBlk u0 hu0B); subst hBeq
      have hcut_eq := ctx.blkCutoff_notAligned BA hSepB.2
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ rB := one_le_pow₀ (by norm_num)
      have hs_pos : 0 < blockScale G T D BA := by linarith [ctx.blkCutoff_pos BA hSepB.1, hcut_eq]
      have hwA_lt_u : wA < ctx.sepUpper BA rB := by nlinarith
      left; intro u hu
      exact (hlcB.2.2.2.1 u0 hu0B u).mpr (stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hwA_lt_u) ((hlcA.2.2.2.1 u0 hu0A u).mp hu))
    · obtain ⟨BA, wA, hnsA, _, hwA_lt, hABlk, hlcA⟩ := htype1_spec A hA1
      obtain ⟨kB, hactB, hlcB⟩ := htype3_spec B hB3
      exact Or.inl (h13_order hnd BA wA hnsA hwA_lt hABlk hlcA kB hactB hlcB).2
    · obtain ⟨BA, rA, hSepA, _, hrA_lt, _, hABlk, hlcA⟩ := htype2_spec A hA2
      obtain ⟨BB, wB, _, _, hwB_lt, hBBlk, hlcB⟩ := htype1_spec B hB1
      have hBeq : BA = BB := (hABlk u0 hu0A).symm.trans (hBBlk u0 hu0B); subst hBeq
      have hcut_eq := ctx.blkCutoff_notAligned BA hSepA.2
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ rA := one_le_pow₀ (by norm_num)
      have hs_pos : 0 < blockScale G T D BA := by linarith [ctx.blkCutoff_pos BA hSepA.1, hcut_eq]
      have hwB_lt_u : wB < ctx.sepUpper BA rA := by nlinarith
      right; intro u hu
      exact (hlcA.2.2.2.1 u0 hu0A u).mpr (stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hwB_lt_u) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
    · obtain ⟨BA, rA, _, _, _, _, hABlk, hlcA⟩ := htype2_spec A hA2
      obtain ⟨BB, rB, _, _, _, _, hBBlk, hlcB⟩ := htype2_spec B hB2
      have hBeq : BA = BB := (hABlk u0 hu0A).symm.trans (hBBlk u0 hu0B); subst hBeq
      rcases le_total (ctx.sepUpper BA rA) (ctx.sepUpper BA rB) with hle | hle
      · left; intro u hu; exact (hlcB.2.2.2.1 u0 hu0B u).mpr (stateDirSCC_mono (fun _ hi => lt_of_lt_of_le hi hle) ((hlcA.2.2.2.1 u0 hu0A u).mp hu))
      · right; intro u hu; exact (hlcA.2.2.2.1 u0 hu0A u).mpr (stateDirSCC_mono (fun _ hi => lt_of_lt_of_le hi hle) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
    · obtain ⟨BA, rA, hSepA, _, _, _, hABlk, hlcA⟩ := htype2_spec A hA2
      obtain ⟨kB, hactB, hlcB⟩ := htype3_spec B hB3
      exact Or.inl (h23_order hnd BA rA hSepA hABlk hlcA kB hactB hlcB).2
    · obtain ⟨kA, hactA, hlcA⟩ := htype3_spec A hA3
      obtain ⟨BB, wB, hnsB, _, hwB_lt, hBBlk, hlcB⟩ := htype1_spec B hB1
      exact Or.inr (h13_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩) BB wB hnsB hwB_lt hBBlk hlcB kA hactA hlcA).2
    · obtain ⟨kA, hactA, hlcA⟩ := htype3_spec A hA3
      obtain ⟨BB, rB, hSepB, _, _, _, hBBlk, hlcB⟩ := htype2_spec B hB2
      exact Or.inr (h23_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩) BB rB hSepB hBBlk hlcB kA hactA hlcA).2
    · obtain ⟨kA, _, hlcA⟩ := htype3_spec A hA3
      obtain ⟨kB, _, hlcB⟩ := htype3_spec B hB3
      rcases le_total (ctx.globGrid.base kA) (ctx.globGrid.base kB) with hle | hle
      · left; intro u hu; exact (hlcB.2.2.2.1 u0 hu0B u).mpr (stateDirSCC_mono (fun _ hi => lt_of_lt_of_le hi (by linarith)) ((hlcA.2.2.2.1 u0 hu0A u).mp hu))
      · right; intro u hu; exact (hlcA.2.2.2.1 u0 hu0A u).mpr (stateDirSCC_mono (fun _ hi => lt_of_lt_of_le hi (by linarith)) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
  -- Strict-subset separation (`A ⊂ B → heightFn A < heightFn B ∧ upperPred A → < heightFn B`):
  have hssub_sep : ∀ {A B : Finset (Fin DS.N)}, A ∈ nonLeafCl → B ∈ nonLeafCl → A ⊂ B →
      heightFn A < heightFn B ∧ ∀ i, upperPred A i → DS.len i < heightFn B := by
    intro A B hA hB hAB
    have hlcA := hcanon_lc A hA
    have hlcB := hcanon_lc B hB
    obtain ⟨u0, hu0A, _, _, _⟩ := hlcA.2.2.2.2
    have hu0B : u0 ∈ B := hAB.1 hu0A
    have hnd : ¬ Disjoint A B := Finset.not_disjoint_iff.mpr ⟨u0, hu0A, hu0B⟩
    simp only [nonLeafCl, Finset.mem_union] at hA hB
    rcases hA with (hA1 | hA2) | hA3 <;> rcases hB with (hB1 | hB2) | hB3
    · have hA_eq : heightFn A = (htype1_spec A hA1).choose_spec.choose := by simp [heightFn, hA1]
      have hB_eq : heightFn B = (htype1_spec B hB1).choose_spec.choose := by simp [heightFn, hB1]
      have hPA_eq : upperPred A = fun i => DS.len i ≤ heightFn A := by simp [upperPred, hA_eq, hA1]
      have hlt : heightFn A < heightFn B := by
        by_contra hge; push Not at hge
        have hBA : B ⊆ A := fun u hu => (hlcA.2.2.2.1 u0 hu0A u).mpr
          (stateDirSCC_mono (fun i hi => by
            have : DS.len i ≤ heightFn B := by simpa [upperPred, hB_eq, hB1] using hi
            rw [hPA_eq]; linarith) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
        exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
      exact ⟨hlt, fun i hi => by rw [hPA_eq] at hi; exact lt_of_le_of_lt hi hlt⟩
    · have hA_eq : heightFn A = (htype1_spec A hA1).choose_spec.choose := by simp [heightFn, hA1]
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_12 B h hB2
      have hB_eq : heightFn B = (2 : ℝ) ^ (htype2_spec B hB2).choose_spec.choose *
          blockScale G T D (htype2_spec B hB2).choose := by simp [heightFn, hnB1, hB2]
      have hPA_eq : upperPred A = fun i => DS.len i ≤ heightFn A := by simp [upperPred, hA_eq, hA1]
      have hspA := (htype1_spec A hA1).choose_spec.choose_spec
      have hspB := (htype2_spec B hB2).choose_spec.choose_spec
      have hBeq : (htype1_spec A hA1).choose = (htype2_spec B hB2).choose :=
        (hspA.2.2.2.1 u0 hu0A).symm.trans (hspB.2.2.2.2.1 u0 hu0B)
      have hcut_eq := ctx.blkCutoff_notAligned (htype2_spec B hB2).choose hspB.1.2
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (htype2_spec B hB2).choose_spec.choose := one_le_pow₀ (by norm_num)
      have hs_pos : 0 < blockScale G T D (htype2_spec B hB2).choose := by
        linarith [ctx.blkCutoff_pos _ hspB.1.1, hcut_eq]
      have hlt : heightFn A < heightFn B := by
        rw [hA_eq, hB_eq]
        have h1 : (htype1_spec A hA1).choose_spec.choose < ctx.blkCutoff (htype1_spec A hA1).choose := hspA.2.2.1
        have hcut_eq2 : ctx.blkCutoff (htype1_spec A hA1).choose = blockScale G T D (htype2_spec B hB2).choose := by
          rw [hBeq, hcut_eq]
        nlinarith
      exact ⟨hlt, fun i hi => by rw [hPA_eq] at hi; exact lt_of_le_of_lt hi hlt⟩
    · have hA_eq : heightFn A = (htype1_spec A hA1).choose_spec.choose := by simp [heightFn, hA1]
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_13 B h hB3
      have hnB2 : B ∉ type2Cl := fun h => htype_disj_23 B h hB3
      have hB_eq : heightFn B = ctx.globGrid.base (htype3_spec B hB3).choose := by simp [heightFn, hnB1, hnB2, hB3]
      have hPA_eq : upperPred A = fun i => DS.len i ≤ heightFn A := by simp [upperPred, hA_eq, hA1]
      have hspA := (htype1_spec A hA1).choose_spec.choose_spec
      have hspB := (htype3_spec B hB3).choose_spec
      have ⟨hlt, _⟩ := h13_order hnd _ _ hspA.1 hspA.2.2.1 hspA.2.2.2.1 hspA.2.2.2.2 _ hspB.1 hspB.2
      rw [← hA_eq, ← hB_eq] at hlt
      exact ⟨hlt, fun i hi => by rw [hPA_eq] at hi; exact lt_of_le_of_lt hi hlt⟩
    · exfalso
      have hnA1 : A ∉ type1Cl := fun h => htype_disj_12 A h hA2
      have hspA := (htype2_spec A hA2).choose_spec.choose_spec
      have hspB := (htype1_spec B hB1).choose_spec.choose_spec
      have hBeq : (htype2_spec A hA2).choose = (htype1_spec B hB1).choose :=
        (hspA.2.2.2.2.1 u0 hu0A).symm.trans (hspB.2.2.2.1 u0 hu0B)
      have hcut_eq := ctx.blkCutoff_notAligned (htype2_spec A hA2).choose hspA.1.2
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (htype2_spec A hA2).choose_spec.choose := one_le_pow₀ (by norm_num)
      have hs_pos : 0 < blockScale G T D (htype2_spec A hA2).choose := by
        linarith [ctx.blkCutoff_pos _ hspA.1.1, hcut_eq]
      have hwB_lt : (htype1_spec B hB1).choose_spec.choose <
          ctx.sepUpper (htype2_spec A hA2).choose (htype2_spec A hA2).choose_spec.choose := by
        have h1 : (htype1_spec B hB1).choose_spec.choose < ctx.blkCutoff (htype1_spec B hB1).choose := hspB.2.2.1
        have hcut_eq2 : ctx.blkCutoff (htype1_spec B hB1).choose = blockScale G T D (htype2_spec A hA2).choose := by
          rw [← hBeq, hcut_eq]
        nlinarith [hspA.2.2.1]
      have hBA : B ⊆ A := fun u hu => (hlcA.2.2.2.1 u0 hu0A u).mpr
        (stateDirSCC_mono (fun i hi => by
          have : DS.len i ≤ (htype1_spec B hB1).choose_spec.choose := by simpa [upperPred, hB1] using hi
          simpa [upperPred, hnA1, hA2] using lt_of_le_of_lt this hwB_lt) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
      exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
    · have hnA1 : A ∉ type1Cl := fun h => htype_disj_12 A h hA2
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_12 B h hB2
      set BA := (htype2_spec A hA2).choose
      set rA := (htype2_spec A hA2).choose_spec.choose
      set BB := (htype2_spec B hB2).choose
      set rB := (htype2_spec B hB2).choose_spec.choose
      have hspA := (htype2_spec A hA2).choose_spec.choose_spec
      have hspB := (htype2_spec B hB2).choose_spec.choose_spec
      have hBeq : BA = BB := (hspA.2.2.2.2.1 u0 hu0A).symm.trans (hspB.2.2.2.2.1 u0 hu0B)
      have hrA_lt_rB : rA < rB := by
        by_contra hge; push Not at hge
        have hsep_le : ctx.sepUpper BB rB ≤ ctx.sepUpper BA rA := by
          rw [← hBeq]; exact ctx.sepUpper_mono BA hge
        have hBA : B ⊆ A := fun u hu => (hlcA.2.2.2.1 u0 hu0A u).mpr
          (stateDirSCC_mono (fun i hi => by
            have h1 : DS.len i < ctx.sepUpper BB rB := by simpa [upperPred, hnB1, hB2, BB, rB] using hi
            simpa [upperPred, hnA1, hA2, BA, rA] using lt_of_lt_of_le h1 hsep_le) ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
        exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
      have hs_pos : 0 < blockScale G T D BA := by
        have hcut_eq := ctx.blkCutoff_notAligned BA hspA.1.2
        linarith [ctx.blkCutoff_pos BA hspA.1.1, hcut_eq]
      have huA_le_hB : ctx.sepUpper BA rA ≤ (2 : ℝ) ^ rB * blockScale G T D BB := by
        rw [← hBeq]
        have hpow : (2 : ℝ) ^ (rA + 1) ≤ (2 : ℝ) ^ rB := pow_le_pow_right₀ (by norm_num) (by omega)
        exact (ctx.sepUpper_le_double BA rA).trans (mul_le_mul_of_nonneg_right hpow (le_of_lt hs_pos))
      have hA_eq : heightFn A = (2 : ℝ) ^ rA * blockScale G T D BA := by simp [heightFn, hnA1, hA2, BA, rA]
      have hB_eq : heightFn B = (2 : ℝ) ^ rB * blockScale G T D BB := by simp [heightFn, hnB1, hB2, BB, rB]
      refine ⟨by rw [hA_eq, hB_eq]; exact lt_of_lt_of_le hspA.2.2.1 huA_le_hB, fun i hi => ?_⟩
      have h1 : DS.len i < ctx.sepUpper BA rA := by simpa [upperPred, hnA1, hA2, BA, rA] using hi
      rw [hB_eq]; exact lt_of_lt_of_le h1 huA_le_hB
    · have hnA1 : A ∉ type1Cl := fun h => htype_disj_12 A h hA2
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_13 B h hB3
      have hnB2 : B ∉ type2Cl := fun h => htype_disj_23 B h hB3
      have hspA := (htype2_spec A hA2).choose_spec.choose_spec
      have hspB := (htype3_spec B hB3).choose_spec
      have ⟨hu_lt_k, _⟩ := h23_order hnd _ _ hspA.1 hspA.2.2.2.2.1 hspA.2.2.2.2.2 _ hspB.1 hspB.2
      have hA_eq : heightFn A = (2 : ℝ) ^ (htype2_spec A hA2).choose_spec.choose *
          blockScale G T D (htype2_spec A hA2).choose := by simp [heightFn, hnA1, hA2]
      have hB_eq : heightFn B = ctx.globGrid.base (htype3_spec B hB3).choose := by simp [heightFn, hnB1, hnB2, hB3]
      refine ⟨by rw [hA_eq, hB_eq]; exact lt_trans hspA.2.2.1 hu_lt_k, fun i hi => ?_⟩
      have h1 : DS.len i < ctx.sepUpper (htype2_spec A hA2).choose (htype2_spec A hA2).choose_spec.choose := by
        simpa [upperPred, hnA1, hA2] using hi
      rw [hB_eq]; exact lt_trans h1 hu_lt_k
    · exfalso
      have hspA := (htype3_spec A hA3).choose_spec
      have hspB := (htype1_spec B hB1).choose_spec.choose_spec
      have hBA := (h13_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩)
        _ _ hspB.1 hspB.2.2.1 hspB.2.2.2.1 hspB.2.2.2.2 _ hspA.1 hspA.2).2
      exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
    · exfalso
      have hspA := (htype3_spec A hA3).choose_spec
      have hspB := (htype2_spec B hB2).choose_spec.choose_spec
      have hBA := (h23_order (Finset.not_disjoint_iff.mpr ⟨u0, hu0B, hu0A⟩)
        _ _ hspB.1 hspB.2.2.2.2.1 hspB.2.2.2.2.2 _ hspA.1 hspA.2).2
      exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
    · have hnA1 : A ∉ type1Cl := fun h => htype_disj_13 A h hA3
      have hnA2 : A ∉ type2Cl := fun h => htype_disj_23 A h hA3
      have hnB1 : B ∉ type1Cl := fun h => htype_disj_13 B h hB3
      have hnB2 : B ∉ type2Cl := fun h => htype_disj_23 B h hB3
      set kA := (htype3_spec A hA3).choose
      set kB := (htype3_spec B hB3).choose
      have hk_lt : kA.val < kB.val := by
        by_contra hge; push Not at hge
        have hbase : ctx.globGrid.base kB ≤ ctx.globGrid.base kA := by
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [show kB = kA from Fin.ext heq]
          · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos kB]
        have hBA : B ⊆ A := fun u hu => (hlcA.2.2.2.1 u0 hu0A u).mpr
          (stateDirSCC_mono (fun i hi => by
            have h1 : DS.len i < 2 * ctx.globGrid.base kB := by simpa [upperPred, hnB1, hnB2, hB3, kB] using hi
            simpa [upperPred, hnA1, hnA2, hA3, kA] using lt_of_lt_of_le h1 (by linarith))
            ((hlcB.2.2.2.1 u0 hu0B u).mp hu))
        exact (Finset.ssubset_iff_subset_ne.mp hAB).2 (Finset.Subset.antisymm hAB.1 hBA)
      have hstep := ctx.globGrid.base_strictMono hk_lt
      have hA_eq : heightFn A = ctx.globGrid.base kA := by simp [heightFn, hnA1, hnA2, hA3, kA]
      have hB_eq : heightFn B = ctx.globGrid.base kB := by simp [heightFn, hnB1, hnB2, hB3, kB]
      refine ⟨by rw [hA_eq, hB_eq]; linarith [ctx.globGrid.base_pos kA], fun i hi => ?_⟩
      have h1 : DS.len i < 2 * ctx.globGrid.base kA := by simpa [upperPred, hnA1, hnA2, hA3, kA] using hi
      rw [hB_eq]; exact lt_of_lt_of_le h1 hstep
  -- Completeness: every `sccLt (heightFn C) u0` (`u0 ∈ C ∈ nonLeafCl`) and every `sccAll u0` is in `allClusters`!
  have hcomplete : ∀ (M : Finset (Fin DS.N)) (u0 : Fin DS.N) (hu0 : u0 ∈ M),
      ((∃ C ∈ nonLeafCl, M = sccLt (heightFn C) u0 ∧ u0 ∈ C) ∨ M = sccAll u0) →
      M ∈ allClusters := by
    intro M u0 hu0 hM_kind
    let cands : Finset (Finset (Fin DS.N)) := allClusters.filter fun K => u0 ∈ K ∧ K ⊆ M
    have hcands_ne : cands.Nonempty :=
      ⟨{u0}, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, rfl⟩),
        Finset.mem_singleton_self u0, Finset.singleton_subset_iff.mpr hu0⟩⟩
    obtain ⟨Kmax, hKmax_mem, hKmax_max⟩ := cands.exists_max_image Finset.card hcands_ne
    obtain ⟨hKmax_cl, hu0_Kmax, hKmax_sub⟩ := Finset.mem_filter.mp hKmax_mem
    by_cases heq : Kmax = M
    · exact heq ▸ hKmax_cl
    · exfalso
      have hno_bigger : ∀ K' ∈ nonLeafCl, u0 ∈ K' → K' ⊆ M → K' ⊆ Kmax := by
        intro K' hK' hu0' hK'M
        have hcard_le : K'.card ≤ Kmax.card :=
          hKmax_max K' (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hK', hu0', hK'M⟩)
        have hcomp : K' ⊆ Kmax ∨ Kmax ⊆ K' := by
          by_cases hK2 : 2 ≤ Kmax.card
          · exact hpair_compare hK' (hmem_nonLeaf_of_card2 Kmax hKmax_cl hK2)
              (Finset.not_disjoint_iff.mpr ⟨u0, hu0', hu0_Kmax⟩)
          · have h1 : Kmax.card = 1 := by have := Finset.card_pos.mpr ⟨u0, hu0_Kmax⟩; omega
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
            have hz_eq : z = u0 := by rw [hz, Finset.mem_singleton] at hu0_Kmax; exact hu0_Kmax.symm
            rw [hz, hz_eq]; exact Or.inr (Finset.singleton_subset_iff.mpr hu0')
        rcases hcomp with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 hcard_le).symm.subset
      obtain ⟨v0, hv0M, hv0_not⟩ : ∃ v0 ∈ M, v0 ∉ Kmax := by
        by_contra hall; push Not at hall; exact heq (Finset.Subset.antisymm hKmax_sub hall)
      set x0 := eqv.symm u0
      set B0 := P.blockOf x0
      have hns_of_edge : ∀ (e : Fin (blockMultigraph P B0).m), e ∈ (blockMST P B0).edges → 2 ≤ blockSize P B0 := by
        intro e he
        have hcard := (blockMST P B0).card_edges (blockSize_pos P B0)
        have hpos_e : 1 ≤ (blockMST P B0).edges.card := Finset.card_pos.mpr ⟨e, he⟩
        change (blockMST P B0).edges.card + 1 = blockSize P B0 at hcard; omega
      have hleM_ex : ∃ leM : ℝ → Prop, leM 0 ∧ (∀ {a c : ℝ}, a ≤ c → leM c → leM a) ∧
          (∀ v : Fin DS.N, v ∈ M ↔ StateDirSCC DS (fun i => leM (DS.len i)) u0 v) ∧
          (∀ (r : ℕ), isSepBlk B0 → leM ((2 : ℝ) ^ r * blockScale G T D B0) →
            ∀ a : ℝ, a < ctx.sepUpper B0 r → leM a) ∧
          (∀ (k : Fin ctx.globGrid.len), leM (ctx.globGrid.base k) →
            (∃ u ∈ sccLt (2 * ctx.globGrid.base k) u0, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) →
            ∀ a : ℝ, a < 2 * ctx.globGrid.base k → leM a) := by
        rcases hM_kind with ⟨C, hC_nl, rfl, hu0C⟩ | rfl
        · refine ⟨fun a => a < heightFn C, (hcanon_lc C hC_nl).1, fun h1 h2 => lt_of_le_of_lt h1 h2,
            fun v => by simp [sccLt], ?_, ?_⟩
          · intro r hSep hlr a ha
            simp only [nonLeafCl, Finset.mem_union] at hC_nl
            rcases hC_nl with (hC1 | hC2) | hC3
            · have hsp := (htype1_spec C hC1).choose_spec.choose_spec
              have hBeq : (htype1_spec C hC1).choose = B0 := (hsp.2.2.2.1 u0 hu0C).symm
              have hcut_eq := ctx.blkCutoff_notAligned B0 hSep.2
              have hC_eq : heightFn C = (htype1_spec C hC1).choose_spec.choose := by simp [heightFn, hC1]
              have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
              have hs_pos : 0 < blockScale G T D B0 := by linarith [ctx.blkCutoff_pos B0 hSep.1, hcut_eq]
              have hwlt : (htype1_spec C hC1).choose_spec.choose < ctx.blkCutoff (htype1_spec C hC1).choose := hsp.2.2.1
              have hcut2 : ctx.blkCutoff (htype1_spec C hC1).choose = blockScale G T D B0 := by rw [hBeq, hcut_eq]
              rw [hC_eq] at hlr; nlinarith
            · have hnC1 : C ∉ type1Cl := fun hc1 => htype_disj_12 C hc1 hC2
              have hsp := (htype2_spec C hC2).choose_spec.choose_spec
              set BC := (htype2_spec C hC2).choose; set rC := (htype2_spec C hC2).choose_spec.choose
              have hBeq : BC = B0 := (hsp.2.2.2.2.1 u0 hu0C).symm
              have hC_eq : heightFn C = (2 : ℝ) ^ rC * blockScale G T D BC := by simp [heightFn, hnC1, hC2, BC, rC]
              rw [hC_eq, hBeq] at hlr
              have hcut_eq := ctx.blkCutoff_notAligned B0 hSep.2
              have hs_pos : 0 < blockScale G T D B0 := by linarith [ctx.blkCutoff_pos B0 hSep.1, hcut_eq]
              have hr_lt : r < rC := by
                by_contra hge; push Not at hge
                have : (2 : ℝ) ^ rC ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hge
                nlinarith
              have hpow_le : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ rC := pow_le_pow_right₀ (by norm_num) (by omega)
              have hsep_le := (ctx.sepUpper_le_double B0 r).trans (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hs_pos))
              rw [hC_eq, hBeq]; linarith
            · have hnC1 : C ∉ type1Cl := fun hc1 => htype_disj_13 C hc1 hC3
              have hnC2 : C ∉ type2Cl := fun hc2 => htype_disj_23 C hc2 hC3
              set kC := (htype3_spec C hC3).choose; have hsp := (htype3_spec C hC3).choose_spec
              have hC_eq : heightFn C = ctx.globGrid.base kC := by simp [heightFn, hnC1, hnC2, hC3, kC]
              obtain ⟨uact, huact, hact⟩ := hsp.1
              have hscc := (hsp.2.2.2.2.1 u0 hu0C uact).mp huact
              have hjoin := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base kC))
                (by linarith [ctx.globGrid.base_pos kC]) (fun x y => lt_of_le_of_lt x y) u0 uact).mp hscc
              have ⟨_, hna⟩ := active_overlap_block_bound G T hmst hN D ctx hSep.1 rfl hjoin hact
              rw [hC_eq]; exact lt_trans ha ((hna hSep.2).2 r)
          · intro k hlk ⟨uact, huact_in, hact⟩ a ha
            simp only [nonLeafCl, Finset.mem_union] at hC_nl
            rcases hC_nl with (hC1 | hC2) | hC3
            · exfalso
              have hsp := (htype1_spec C hC1).choose_spec.choose_spec
              have hC_eq : heightFn C = (htype1_spec C hC1).choose_spec.choose := by simp [heightFn, hC1]
              have hscc := (Finset.mem_filter.mp huact_in).2
              have hjoin := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
                (by linarith [ctx.globGrid.base_pos k]) (fun x y => lt_of_le_of_lt x y) u0 uact).mp hscc
              have ⟨hcut_le, _⟩ := active_overlap_block_bound G T hmst hN D ctx hsp.1 (hsp.2.2.2.1 u0 hu0C) hjoin hact
              rw [hC_eq] at hlk
              have hlt1 : (htype1_spec C hC1).choose_spec.choose < ctx.blkCutoff (htype1_spec C hC1).choose := hsp.2.2.1
              linarith
            · exfalso
              have hnC1 : C ∉ type1Cl := fun hc1 => htype_disj_12 C hc1 hC2
              have hsp := (htype2_spec C hC2).choose_spec.choose_spec
              set BC := (htype2_spec C hC2).choose; set rC := (htype2_spec C hC2).choose_spec.choose
              have hC_eq : heightFn C = (2 : ℝ) ^ rC * blockScale G T D BC := by simp [heightFn, hnC1, hC2, BC, rC]
              have hscc := (Finset.mem_filter.mp huact_in).2
              have hjoin := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
                (by linarith [ctx.globGrid.base_pos k]) (fun x y => lt_of_le_of_lt x y) u0 uact).mp hscc
              have ⟨_, hna⟩ := active_overlap_block_bound G T hmst hN D ctx hsp.1.1 (hsp.2.2.2.2.1 u0 hu0C) hjoin hact
              have hlt_k := (hna hsp.1.2).2 rC
              rw [hC_eq] at hlk
              have hlt1 : (2 : ℝ) ^ rC * blockScale G T D BC < ctx.sepUpper BC rC := hsp.2.2.1
              linarith
            · have hnC1 : C ∉ type1Cl := fun hc1 => htype_disj_13 C hc1 hC3
              have hnC2 : C ∉ type2Cl := fun hc2 => htype_disj_23 C hc2 hC3
              set kC := (htype3_spec C hC3).choose
              have hC_eq : heightFn C = ctx.globGrid.base kC := by simp [heightFn, hnC1, hnC2, hC3, kC]
              rw [hC_eq] at hlk ⊢
              have hk_lt : k.val < kC.val := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq | hgt
                · rw [show k = kC from Fin.ext heq.symm] at hlk; exact lt_irrefl _ hlk
                · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kC]
              exact lt_of_lt_of_le ha (ctx.globGrid.base_strictMono hk_lt)
        · exact ⟨fun _ => True, trivial, fun _ _ => trivial, fun v => by simp [sccAll],
            fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
      obtain ⟨leM, hleM0, hleM_down, hM_eq_scc, hleM_sep, hleM_glob⟩ := hleM_ex
      -- Now run Case 1 (local `blockMST` edges `< blkCutoff` or `isSepBlk`) vs Case 2 (global `k`)!
      let localEdges : Finset (Fin (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).m) :=
        (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges.filter fun e =>
          let w := (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).w e
          leM w ∧ (w < ctx.blkCutoff B0 ∨ isSepBlk B0) ∧
          ∃ v : Fin DS.N, v ∈ M ∧ v ∉ Kmax ∧ JoinConnected G T D (· ≤ w) x0 (eqv.symm v)
      have hns_of_edge' : ∀ (e : Fin (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).m),
          e ∈ (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges → 2 ≤ blockSize P B0 := by
        intro e he
        have hcard := (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).card_edges
          (blockSize_pos (localRadialParams G T D) ((localRadialParams G T D).blockOf x0))
        have hpos_e : 1 ≤ (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges.card :=
          Finset.card_pos.mpr ⟨e, he⟩
        change (blockMST (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).edges.card + 1 =
          blockSize P B0 at hcard
        omega
      by_cases hloc_ne : localEdges.Nonempty
      · obtain ⟨eMin, heMin_mem, heMin_min⟩ := localEdges.exists_min_image
          (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).w hloc_ne
        obtain ⟨heMinT, hw_leM, hw_kind, v1, hv1M, hv1_not, hconn1⟩ := Finset.mem_filter.mp heMin_mem
        set w := (blockMultigraph (localRadialParams G T D) ((localRadialParams G T D).blockOf x0)).w eMin
        have hw_pos : 0 < w := blockMultigraph_w_pos (localRadialParams G T D) ((localRadialParams G T D).blockOf x0) eMin
        have hns0 := hns_of_edge' eMin heMinT
        by_cases hlt_cut : w < ctx.blkCutoff B0
        · have hnot_lt : ¬ StateDirSCC DS (fun i => DS.len i < w) u0 v1 := by
            intro hscc_lt
            have hjoin_lt := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < w)) hw_pos
              (fun a b => lt_of_le_of_lt a b) u0 v1).mp hscc_lt
            rcases join_path_classify G T hmst hN D ctx hw_pos (fun a b => lt_of_le_of_lt a b) x0 (.inl (eqv.symm v1)) hjoin_lt with
              ⟨_, w', heqy, _, hy_eq | ⟨_, hw'_lt, ⟨e', he'T, hwe'⟩, hpath'⟩⟩ | ⟨k', hk'_lt, _, z', hz'_path, hz'_act⟩
            · cases heqy; exact hv1_not ((eqv.symm.injective hy_eq) ▸ hu0_Kmax)
            · cases heqy
              have he'_in : e' ∈ localEdges := by
                refine Finset.mem_filter.mpr ⟨he'T, ?_, ?_, v1, hv1M, hv1_not, ?_⟩
                · rw [hwe']; exact hleM_down (le_of_lt hw'_lt) hw_leM
                · rw [hwe']; exact Or.inl (lt_trans hw'_lt hlt_cut)
                · rw [hwe']; exact hpath'
              have := heMin_min e' he'_in; linarith
            · have ⟨hcut_le, _⟩ := active_overlap_block_bound G T hmst hN D ctx hns0 rfl hz'_path hz'_act
              linarith
          have hv1_scc : StateDirSCC DS (fun i => DS.len i ≤ w) u0 v1 :=
            (localStateGraph_scc_iff_join' G T hmst D (leW := (· ≤ w)) (le_of_lt hw_pos)
              (fun a b => le_trans a b) u0 v1).mpr hconn1
          have hK'_in : sccLe w u0 ∈ type1Cl := by
            simp only [type1Cl, Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨(localRadialParams G T D).blockOf x0, ?_⟩; rw [if_pos hns0]
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
            refine ⟨eMin, ⟨heMinT, hlt_cut⟩,
              ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                by congr 1; exact Equiv.apply_symm_apply (localStateEquiv G T D) u0⟩,
              u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩,
              v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1_scc⟩, hnot_lt⟩
          have hK'_sub : sccLe w u0 ⊆ M := fun v hv =>
            (hM_eq_scc v).mpr (stateDirSCC_mono (fun _ hi => hleM_down hi hw_leM) (Finset.mem_filter.mp hv).2)
          have hsub_Kmax := hno_bigger (sccLe w u0) (Finset.mem_union_left _ (Finset.mem_union_left _ hK'_in))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩) hK'_sub
          exact hv1_not (hsub_Kmax (Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1_scc⟩))
        · push Not at hlt_cut
          have hSep0 : isSepBlk B0 := hw_kind.resolve_left (not_lt.mpr hlt_cut)
          have hcut_eq := ctx.blkCutoff_notAligned B0 hSep0.2
          have hs_pos : 0 < blockScale G T D B0 := by linarith [ctx.blkCutoff_pos B0 hSep0.1, hcut_eq]
          have hw_lt_top : w < (2 : ℝ) ^ ctx.localSteps * blockScale G T D B0 :=
            ctx.localSteps_cov ((localRadialParams G T D).blockOf x0) hSep0.1 eMin
          have hex_r : ∃ r : ℕ, w < (2 : ℝ) ^ r * blockScale G T D B0 := ⟨ctx.localSteps, hw_lt_top⟩
          set r1 := Nat.find hex_r
          have hr1_spec : w < (2 : ℝ) ^ r1 * blockScale G T D B0 := Nat.find_spec hex_r
          have hr1_pos : 1 ≤ r1 := by
            by_contra h0; have hr0 : r1 = 0 := by omega
            rw [hr0, pow_zero, one_mul] at hr1_spec; linarith
          have hr1_le : r1 ≤ ctx.localSteps := Nat.find_min' hex_r hw_lt_top
          set r := r1 - 1
          have hr_lt : r < ctx.localSteps := by omega
          have hh0_le : (2 : ℝ) ^ r * blockScale G T D B0 ≤ w := by
            have hnot := Nat.find_min hex_r (by omega : r < r1); linarith
          have hw_lt_2 : w < (2 : ℝ) ^ (r + 1) * blockScale G T D B0 := by
            rw [show r + 1 = r1 by omega]; exact hr1_spec
          have hw_lt_sep : w < ctx.sepUpper B0 r := by
            by_cases hAtt : ctx.blkHasAtt B0
            · obtain ⟨_, σU, _, _, _, _, _, hedge_lt, hsep_eq, _, _, _⟩ :=
                ctx.unaligned_spec ((localRadialParams G T D).blockOf x0) hSep0.1 hSep0.2 hAtt
              rw [hsep_eq r]; exact lt_min hw_lt_2 (hedge_lt eMin heMinT)
            · rw [ctx.noAtt_sepUpper B0 hAtt r]; exact hw_lt_2
          have hh0_lt_sep : (2 : ℝ) ^ r * blockScale G T D B0 < ctx.sepUpper B0 r := lt_of_le_of_lt hh0_le hw_lt_sep
          have hh0_pos : 0 < (2 : ℝ) ^ r * blockScale G T D B0 := mul_pos (pow_pos (by norm_num) r) hs_pos
          have hnot_lt : ¬ StateDirSCC DS (fun i => DS.len i < (2 : ℝ) ^ r * blockScale G T D B0) u0 v1 := by
            intro hscc_lt
            have hjoin_lt := (localStateGraph_scc_iff_join' G T hmst D
              (leW := (· < (2 : ℝ) ^ r * blockScale G T D B0)) hh0_pos (fun a b => lt_of_le_of_lt a b) u0 v1).mp hscc_lt
            rcases join_path_classify G T hmst hN D ctx hh0_pos (fun a b => lt_of_le_of_lt a b) x0 (.inl (eqv.symm v1)) hjoin_lt with
              ⟨_, w', heqy, _, hy_eq | ⟨_, hw'_lt, ⟨e', he'T, hwe'⟩, hpath'⟩⟩ | ⟨k', hk'_lt, _, z', hz'_path, hz'_act⟩
            · cases heqy; exact hv1_not ((eqv.symm.injective hy_eq) ▸ hu0_Kmax)
            · cases heqy
              have he'_in : e' ∈ localEdges := by
                refine Finset.mem_filter.mpr ⟨he'T, ?_, Or.inr hSep0, v1, hv1M, hv1_not, ?_⟩
                · rw [hwe']; exact hleM_down (le_of_lt (lt_of_lt_of_le hw'_lt hh0_le)) hw_leM
                · rw [hwe']; exact hpath'
              have := heMin_min e' he'_in; linarith
            · have ⟨_, hna⟩ := active_overlap_block_bound G T hmst hN D ctx hSep0.1 rfl hz'_path hz'_act
              have := (hna hSep0.2).2 r; linarith
          have hv1_scc_sep : StateDirSCC DS (fun i => DS.len i < ctx.sepUpper B0 r) u0 v1 :=
            stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hw_lt_sep)
              ((localStateGraph_scc_iff_join' G T hmst D (leW := (· ≤ w)) (le_of_lt hw_pos)
                (fun a b => le_trans a b) u0 v1).mpr hconn1)
          have hK'_in : sccLt (ctx.sepUpper B0 r) u0 ∈ type2Cl := by
            simp only [type2Cl, Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨B0, ?_⟩; rw [if_pos hSep0]
            simp only [Finset.mem_biUnion, Finset.mem_range]
            refine ⟨r, hr_lt, ?_⟩; rw [if_pos hh0_lt_sep]
            simp only [Finset.mem_filter, Finset.mem_image]
            refine ⟨⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                by congr 1; exact Equiv.apply_symm_apply (localStateEquiv G T D) u0⟩,
              u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩,
              v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1_scc_sep⟩, hnot_lt⟩
          have hK'_sub : sccLt (ctx.sepUpper B0 r) u0 ⊆ M := fun v hv =>
            (hM_eq_scc v).mpr (stateDirSCC_mono
              (fun _ hi => hleM_sep r hSep0 (hleM_down hh0_le hw_leM) _ hi) (Finset.mem_filter.mp hv).2)
          have hsub_Kmax := hno_bigger (sccLt (ctx.sepUpper B0 r) u0)
            (Finset.mem_union_left _ (Finset.mem_union_right _ hK'_in))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩) hK'_sub
          exact hv1_not (hsub_Kmax (Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1_scc_sep⟩))
      · -- Case 2: `localEdges = ∅`! Pick minimum global grid class `kMin`!
        have hjoin_uv : JoinConnected G T D leM x0 (eqv.symm v0) :=
          (localStateGraph_scc_iff_join' G T hmst D (leW := leM) hleM0 hleM_down u0 v0).mp ((hM_eq_scc v0).mp hv0M)
        let globCands : Finset (Fin ctx.globGrid.len) :=
          Finset.univ.filter fun k =>
            leM (ctx.globGrid.base k) ∧
            (∃ u ∈ sccLt (2 * ctx.globGrid.base k) u0, IsGlobActive G T hmst hN D ctx (2 * ctx.globGrid.base k) (eqv.symm u)) ∧
            (∃ v ∈ sccLt (2 * ctx.globGrid.base k) u0, v ∈ M ∧ v ∉ Kmax)
        have hglob_ne : globCands.Nonempty := by
          rcases join_path_classify G T hmst hN D ctx hleM0 hleM_down x0 (.inl (eqv.symm v0)) hjoin_uv with
            ⟨_, w, heqy, _, hy_eq | ⟨hw_pos, hw_leM, ⟨e, heT, hwe⟩, hpath⟩⟩ | ⟨k, hk_le, hpath, z, hz_path, hz_act⟩
          · cases heqy; exact absurd ((eqv.symm.injective hy_eq) ▸ hu0_Kmax) hv0_not
          · cases heqy
            have hnot_loc : ¬ (w < ctx.blkCutoff B0 ∨ isSepBlk B0) := by
              intro h; apply hloc_ne; refine ⟨e, Finset.mem_filter.mpr ⟨heT, ?_, ?_, v0, hv0M, hv0_not, ?_⟩⟩
              · rw [hwe]; exact hw_leM
              · rw [hwe]; exact h
              · rw [hwe]; exact hpath
            push Not at hnot_loc
            have hns0 := hns_of_edge' e heT
            have hAl0 : ctx.blkAligned B0 := by by_contra hna; exact hnot_loc.2 ⟨hns0, hna⟩
            obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_aligned_edge ((localRadialParams G T D).blockOf x0) hAl0 e
              (by rw [hwe]; exact hnot_loc.1)
            rw [hwe] at hk1 hk2
            refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hleM_down hk1 hw_leM,
              ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩,
               Or.inr ⟨hAl0, lt_of_le_of_lt hnot_loc.1 hk2⟩⟩,
              ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hk2)
                  ((localStateGraph_scc_iff_join' G T hmst D (leW := (· ≤ w)) (le_of_lt hw_pos)
                    (fun a b => le_trans a b) u0 v0).mpr hpath)⟩,
               hv0M, hv0_not⟩⟩⟩
          · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_le,
              ⟨eqv z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h1 := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
                  (by linarith [ctx.globGrid.base_pos k]) (fun a b => lt_of_le_of_lt a b) u0 (eqv z)).mpr
                  (by rw [Equiv.symm_apply_apply]; exact hz_path)
                exact h1⟩, by simpa [eqv] using hz_act⟩,
              ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0,
                (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k))
                  (by linarith [ctx.globGrid.base_pos k]) (fun a b => lt_of_le_of_lt a b) u0 v0).mpr hpath⟩,
               hv0M, hv0_not⟩⟩⟩
        obtain ⟨kMin, hkMin_mem, hkMin_min⟩ := globCands.exists_min_image (fun k : Fin ctx.globGrid.len => k.val) hglob_ne
        obtain ⟨_, hkMin_leM, ⟨uact, huact_in, hact⟩, ⟨v1, hv1_in, hv1M, hv1_not⟩⟩ := Finset.mem_filter.mp hkMin_mem
        have hkMin_pos := ctx.globGrid.base_pos kMin
        have hnot_lt : ¬ StateDirSCC DS (fun i => DS.len i < ctx.globGrid.base kMin) u0 v1 := by
          intro hscc_lt
          have hjoin_lt := (localStateGraph_scc_iff_join' G T hmst D (leW := (· < ctx.globGrid.base kMin))
            hkMin_pos (fun a b => lt_of_le_of_lt a b) u0 v1).mp hscc_lt
          rcases join_path_classify G T hmst hN D ctx hkMin_pos (fun a b => lt_of_le_of_lt a b) x0 (.inl (eqv.symm v1)) hjoin_lt with
            ⟨_, w', heqy, _, hy_eq | ⟨hw'_pos, hw'_lt, ⟨e', he'T, hwe'⟩, hpath'⟩⟩ | ⟨k', hk'_lt, hpath', z', hz'_path, hz'_act⟩
          · cases heqy; exact hv1_not ((eqv.symm.injective hy_eq) ▸ hu0_Kmax)
          · cases heqy
            have hw'_leM : leM w' := hleM_down (le_of_lt hw'_lt) hkMin_leM
            have hnot_loc : ¬ (w' < ctx.blkCutoff B0 ∨ isSepBlk B0) := by
              intro h; apply hloc_ne; refine ⟨e', Finset.mem_filter.mpr ⟨he'T, ?_, ?_, v1, hv1M, hv1_not, ?_⟩⟩
              · rw [hwe']; exact hw'_leM
              · rw [hwe']; exact h
              · rw [hwe']; exact hpath'
            push Not at hnot_loc
            have hns0 := hns_of_edge' e' he'T
            have hAl0 : ctx.blkAligned B0 := by by_contra hna; exact hnot_loc.2 ⟨hns0, hna⟩
            obtain ⟨k', hk'1, hk'2⟩ := ctx.glob_covers_aligned_edge ((localRadialParams G T D).blockOf x0) hAl0 e'
              (by rw [hwe']; exact hnot_loc.1)
            rw [hwe'] at hk'1 hk'2
            have hk'_in : k' ∈ globCands := Finset.mem_filter.mpr
              ⟨Finset.mem_univ k', hleM_down hk'1 hw'_leM,
               ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩,
                Or.inr ⟨hAl0, lt_of_le_of_lt hnot_loc.1 hk'2⟩⟩,
               ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1,
                 stateDirSCC_mono (fun _ hi => lt_of_le_of_lt hi hk'2)
                   ((localStateGraph_scc_iff_join' G T hmst D (leW := (· ≤ w')) (le_of_lt hw'_pos)
                     (fun a b => le_trans a b) u0 v1).mpr hpath')⟩,
                hv1M, hv1_not⟩⟩
            have hle_idx := hkMin_min k' hk'_in
            rcases eq_or_lt_of_le hle_idx with heq | hgt
            · rw [show kMin = k' from Fin.ext heq] at hw'_lt; linarith
            · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kMin]
          · have hk'_in : k' ∈ globCands := Finset.mem_filter.mpr
              ⟨Finset.mem_univ k', hleM_down (le_of_lt hk'_lt) hkMin_leM,
               ⟨eqv z', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                 (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k'))
                   (by linarith [ctx.globGrid.base_pos k']) (fun a b => lt_of_le_of_lt a b) u0 (eqv z')).mpr
                   (by rw [Equiv.symm_apply_apply]; exact hz'_path)⟩, by simpa [eqv] using hz'_act⟩,
               ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1,
                 (localStateGraph_scc_iff_join' G T hmst D (leW := (· < 2 * ctx.globGrid.base k'))
                   (by linarith [ctx.globGrid.base_pos k']) (fun a b => lt_of_le_of_lt a b) u0 v1).mpr hpath'⟩,
                hv1M, hv1_not⟩⟩
            have hle_idx := hkMin_min k' hk'_in
            rcases eq_or_lt_of_le hle_idx with heq | hgt
            · rw [show kMin = k' from Fin.ext heq] at hk'_lt; linarith
            · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kMin]
        have hK'_in : sccLt (2 * ctx.globGrid.base kMin) u0 ∈ type3Cl := by
          simp only [type3Cl, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image]
          exact ⟨kMin, ⟨u0, rfl⟩, ⟨uact, huact_in, hact⟩,
            u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩, v1, hv1_in, hnot_lt⟩
        have hK'_sub : sccLt (2 * ctx.globGrid.base kMin) u0 ⊆ M := fun v hv =>
          (hM_eq_scc v).mpr (stateDirSCC_mono
            (fun _ hi => hleM_glob kMin hkMin_leM ⟨uact, huact_in, hact⟩ _ hi) (Finset.mem_filter.mp hv).2)
        have hsub_Kmax := hno_bigger (sccLt (2 * ctx.globGrid.base kMin) u0)
          (Finset.mem_union_right _ hK'_in)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, stateDirSCC_refl DS _ u0⟩) hK'_sub
        exact hv1_not (hsub_Kmax hv1_in)
  -- Assemble `OrderedHierarchy DS` via `buildLaminarHierarchyWithRoot`!
  refine buildLaminarHierarchyWithRoot (D := localStateGraph G T D) (c0 := 2)
    { c0_ge_one := by norm_num
      clusters := allClusters
      nonempty_mem := ?_
      singleton_mem := fun u => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
      laminar := ?_
      height := heightFn
      height_pos := fun C hC h2 => (hcanon_lc C (hmem_nonLeaf_of_card2 C hC h2)).1
      height_mono := fun A hA B hB h2A hAB => by
        have hltAB : A.card < B.card := Finset.card_lt_card hAB
        exact le_of_lt (hssub_sep (hmem_nonLeaf_of_card2 A hA h2A)
          (hmem_nonLeaf_of_card2 B hB (by omega)) hAB).1
      subclusters_lt_scc := ?_
      cluster_conn_scc := ?_
      roots_global_scc := ?_ }
  · intro C hC
    rcases Finset.mem_union.mp hC with hl | hnl
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl; exact Finset.singleton_nonempty u
    · have := hnonLeaf_card2 C hnl; exact Finset.card_pos.mp (by omega)
  · intro A hA B hB
    by_cases hdisj : Disjoint A B
    · exact Or.inl hdisj
    · right
      by_cases hA2 : 2 ≤ A.card
      · by_cases hB2 : 2 ≤ B.card
        · exact hpair_compare (hmem_nonLeaf_of_card2 A hA hA2) (hmem_nonLeaf_of_card2 B hB hB2) hdisj
        · obtain ⟨u, huA, huB⟩ := Finset.not_disjoint_iff.mp hdisj
          have h1 : B.card = 1 := by have := Finset.card_pos.mpr ⟨u, huB⟩; omega
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
          have hzu : z = u := by rw [hz, Finset.mem_singleton] at huB; exact huB.symm
          rw [hz, hzu]; exact Or.inr (Finset.singleton_subset_iff.mpr huA)
      · obtain ⟨u, huA, huB⟩ := Finset.not_disjoint_iff.mp hdisj
        have h1 : A.card = 1 := by have := Finset.card_pos.mpr ⟨u, huA⟩; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        have hzu : z = u := by rw [hz, Finset.mem_singleton] at huA; exact huA.symm
        rw [hz, hzu]; exact Or.inl (Finset.singleton_subset_iff.mpr huB)
  · intro C hC h2 u hu v hv
    have hC_nl := hmem_nonLeaf_of_card2 C hC h2
    have hC_lc := hcanon_lc C hC_nl
    constructor
    · rintro ⟨M, hM, hMC, huM, hvM⟩
      by_cases hM2 : 2 ≤ M.card
      · have hM_nl := hmem_nonLeaf_of_card2 M hM hM2
        have hM_lc := hcanon_lc M hM_nl
        have ⟨_, hsep⟩ := hssub_sep hM_nl hC_nl hMC
        exact stateDirSCC_mono hsep ((hM_lc.2.2.2.1 u huM v).mp hvM)
      · have h1 : M.card = 1 := by have := Finset.card_pos.mpr ⟨u, huM⟩; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        rw [hz, Finset.mem_singleton] at huM hvM
        rw [huM, hvM]; exact stateDirSCC_refl DS _ z
    · intro hscc
      let M := sccLt (heightFn C) u
      have huM : u ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ u, stateDirSCC_refl DS _ u⟩
      have hvM : v ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hscc⟩
      have hM_mem : M ∈ allClusters := hcomplete M u huM (Or.inl ⟨C, hC_nl, rfl, hu⟩)
      have hM_ss : M ⊂ C := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw =>
          (hC_lc.2.2.2.1 u hu w).mpr (stateDirSCC_mono hC_lc.2.2.1 (Finset.mem_filter.mp hw).2), ?_⟩
        intro heq
        obtain ⟨a, ha, b, hb, hnot⟩ := hC_lc.2.2.2.2
        rw [← heq] at ha hb
        exact hnot (stateDirSCC_trans (stateDirSCC_symm (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2)
      exact ⟨M, hM_mem, hM_ss, huM, hvM⟩
  · intro C hC h2
    have hC_lc := hcanon_lc C (hmem_nonLeaf_of_card2 C hC h2)
    exact ⟨upperPred C, hC_lc.2.1, hC_lc.2.2.2.1⟩
  · intro u v
    constructor
    · rintro ⟨R, hR, huR, hvR⟩
      by_cases hR2 : 2 ≤ R.card
      · have hR_lc := hcanon_lc R (hmem_nonLeaf_of_card2 R hR hR2)
        exact stateDirSCC_mono (fun _ _ => trivial) ((hR_lc.2.2.2.1 u huR v).mp hvR)
      · have h1 : R.card = 1 := by have := Finset.card_pos.mpr ⟨u, huR⟩; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        rw [hz, Finset.mem_singleton] at huR hvR
        rw [huR, hvR]; exact stateDirSCC_refl DS _ z
    · intro hscc
      let R := sccAll u
      have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u, stateDirSCC_refl DS _ u⟩
      have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hscc⟩
      exact ⟨R, hcomplete R u huR (Or.inr rfl), huR, hvR⟩

end GeneralBranch

/-! ## Section 4: Algorithm 3 (`constructLocal`) and Lemma 5.10 (`lem:base`) -/

section Algorithm3

theorem one_add_loglog_ge_two (N : ℕ) :
    (2 : ℝ) ≤ 1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
  have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) + 4 := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  have hlog1 : (2 : ℝ) ≤ Real.logb 2 ((N : ℝ) + 4) := by
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 ((N : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlog1
  linarith

theorem tau_le_four_loglog (N : ℕ) :
    tau N ≤ 4 * (1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4))) := by
  have hsq : (N : ℝ) + 16 ≤ ((N : ℝ) + 4) ^ (2 : ℕ) := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; nlinarith
  have hlog1 : Real.logb 2 ((N : ℝ) + 16) ≤ 2 * Real.logb 2 ((N : ℝ) + 4) := by
    calc Real.logb 2 ((N : ℝ) + 16)
        ≤ Real.logb 2 (((N : ℝ) + 4) ^ (2 : ℕ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
      _ = 2 * Real.logb 2 ((N : ℝ) + 4) := by rw [Real.logb_pow]; norm_num
  have hpos1 : 0 < Real.logb 2 ((N : ℝ) + 16) := by linarith [logb_two_ge_four N]
  have hposN4 : 0 < Real.logb 2 ((N : ℝ) + 4) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) + 4 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    calc (0 : ℝ) < 2 := by norm_num
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 ((N : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hlog2 : Real.logb 2 (Real.logb 2 ((N : ℝ) + 16)) ≤ 1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
    calc Real.logb 2 (Real.logb 2 ((N : ℝ) + 16))
        ≤ Real.logb 2 (2 * Real.logb 2 ((N : ℝ) + 4)) := Real.logb_le_logb_of_le (by norm_num) hpos1 hlog1
      _ = 1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
          rw [Real.logb_mul (by norm_num) (ne_of_gt hposN4), Real.logb_self_eq_one (by norm_num)]
  -- Elementary bound `1 / 2 ≤ Real.log 2` via `1 - 1/2 ≤ exp(-1/2)`!
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (- (1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (- (1 / 2 : ℝ))]
    have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at hexp
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos] at hexp
      linarith
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp2
  set y := Real.logb 2 (Real.logb 2 ((N : ℝ) + 16))
  have hy2 : (2 : ℝ) ≤ y := logb_logb_two_ge_two N
  have hlog_y_le : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < y)]
  have hlogb_y_le : Real.logb 2 y ≤ 2 * y := by
    rw [Real.logb, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
    nlinarith
  have hge2 := one_add_loglog_ge_two N
  unfold tau
  change 1 + Real.logb 2 y ≤ _
  linarith

theorem clog_L_le_four_loglog (N : ℕ) :
    (Nat.clog 2 (L N + 2) : ℝ) ≤ 4 * (1 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4))) := by
  have h1 := clog_le_logb_two_add_one (L N + 2) (by omega)
  have hL := L_le_logb_add_one N
  have hsq : (N : ℝ) + 16 ≤ ((N : ℝ) + 4) ^ (2 : ℕ) := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; nlinarith
  have hlog1 : Real.logb 2 ((N : ℝ) + 16) ≤ 2 * Real.logb 2 ((N : ℝ) + 4) := by
    calc Real.logb 2 ((N : ℝ) + 16)
        ≤ Real.logb 2 (((N : ℝ) + 4) ^ (2 : ℕ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
      _ = 2 * Real.logb 2 ((N : ℝ) + 4) := by rw [Real.logb_pow]; norm_num
  have hlogN4_ge2 : (2 : ℝ) ≤ Real.logb 2 ((N : ℝ) + 4) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) + 4 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ ≤ Real.logb 2 ((N : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hL2_le : ((L N + 2 : ℕ) : ℝ) ≤ 4 * Real.logb 2 ((N : ℝ) + 4) := by push_cast; linarith
  have hlogN4_ne : Real.logb 2 ((N : ℝ) + 4) ≠ 0 := by linarith
  have hlog_L2 : Real.logb 2 ((L N + 2 : ℕ) : ℝ) ≤ 2 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
    calc Real.logb 2 ((L N + 2 : ℕ) : ℝ)
        ≤ Real.logb 2 (4 * Real.logb 2 ((N : ℝ) + 4)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hL2_le
      _ = Real.logb 2 4 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := Real.logb_mul (by norm_num) hlogN4_ne
      _ = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
      _ = 2 + Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have hge2 := one_add_loglog_ge_two N
  linarith

/-- General-branch construction (`N > 2 * (L N)^4`) in `Comp`. -/
noncomputable def constructLocalGeneral (G : PosGraph) (hN : 2 * (L G.n) ^ 4 < G.n) :
    Comp (LocalHierarchyResult G) :=
  (buildMST G.toMultigraph G.connected G.n_pos).bindWith fun T hT =>
    Comp.bind (buildOwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) (localB_pos G.n)) fun D =>
      Comp.bind (buildLocalStateGraph G T D) fun _P =>
        Comp.bind (computeThresholdData G T D) fun _TD =>
          Comp.bind (Comp.emitN .realCompare (8 * G.n + 8 * D.A.card * (1 + L G.n) ^ 2) ()) fun _ =>
            Comp.bind (Comp.emitN .realCompare (32 * G.n * (1 + Nat.clog 2 (L G.n + 2))) ()) fun _ =>
              Comp.bind (Comp.emitN .realCompare (16 * G.n * (1 + Nat.clog 2 (localB G.n + 2))) ()) fun _ =>
                let ufOps : List (UFOp (5 * G.n)) := List.replicate (10 * G.n) (.find ⟨0, by have := G.n_pos; omega⟩)
                Comp.bind (ufRunOps (5 * G.n) ufOps) fun _ =>
                  Comp.bind (Comp.emitN .arrayWrite (16 * G.m + 32 * G.n) ()) fun _ =>
                    have hmst : T.IsMST := hT ▸ buildMST_isMST G.toMultigraph G.connected G.n_pos
                    let hr := generalLocalHierarchyWithRoot G T hmst hN D
                    Comp.pure
                      { D := localStateGraph G T D
                        N_le := (localRadialParams G T D).card_stateVertex_le
                        copies_per_vertex_le := fun v => by
                          let kindIdx : CopyKind → Fin 4
                            | .inNative => 0
                            | .inLower => 1
                            | .outNative => 2
                            | .outUpper => 3
                          let f : Fin (localStateGraph G T D).N → Fin 4 :=
                            fun x => kindIdx ((localStateEquiv G T D).symm x).1.2
                          have hcard := Finset.card_le_card_of_injOn f
                            (s := Finset.univ.filter fun x : Fin (localStateGraph G T D).N => (localStateGraph G T D).proj x = v)
                            (t := (Finset.univ : Finset (Fin 4)))
                            (fun _ _ => Finset.mem_univ _)
                            (fun x hx y hy hxy => by
                              have hpx : ((localStateEquiv G T D).symm x).1.1 = v := (Finset.mem_filter.mp hx).2
                              have hpy : ((localStateEquiv G T D).symm y).1.1 = v := (Finset.mem_filter.mp hy).2
                              have hk : ((localStateEquiv G T D).symm x).1.2 = ((localStateEquiv G T D).symm y).1.2 := by
                                dsimp only [f] at hxy
                                cases h1 : ((localStateEquiv G T D).symm x).1.2 <;>
                                cases h2 : ((localStateEquiv G T D).symm y).1.2 <;>
                                simp [kindIdx, h1, h2] at hxy ⊢
                              apply (localStateEquiv G T D).symm.injective
                              exact Subtype.ext (Prod.ext (hpx.trans hpy.symm) hk))
                          simpa using hcard
                        M_le := localArcList_length_le G T D
                        H := hr.val
                        c0_eq := hr.property.1
                        isAnc_root := hr.property.2
                        nativeEntry := fun v => localStateEquiv G T D ((localRadialParams G T D).inNativeState v)
                        nativeEntry_proj := fun v => by
                          change (localRadialParams G T D).statePhys
                            ((localStateEquiv G T D).symm (localStateEquiv G T D ((localRadialParams G T D).inNativeState v))) = v
                          rw [Equiv.symm_apply_apply]; rfl
                        geodesic_realized := fun s t p hgeo => by
                          obtain ⟨p', hp'le⟩ := walkToReduced G T p
                          have hp'_ge : p.len ≤ p'.len := by
                            have h1 := hgeo (reducedWalkToOrig G T p')
                            have hl := reducedWalkToOrig_len G T p'
                            linarith
                          have hp'_eq : p'.len = p.len := le_antisymm hp'le hp'_ge
                          have hp'_geo : ∀ q' : (reducedGraph G T).toMultigraph.Walk s t, p'.len ≤ q'.len := fun q' => by
                            rw [hp'_eq]
                            have h1 := hgeo (reducedWalkToOrig G T q')
                            have hl := reducedWalkToOrig_len G T q'
                            linarith
                          obtain ⟨z, hzt, w, hwlen⟩ :=
                            (local_state_graph_lift G T hmst hN D).2.2.1 s t p' hp'_geo
                          obtain ⟨q, hqlen, _⟩ := radialWalkToStateGraph G T D w
                          refine ⟨localStateEquiv G T D z, ?_, q, hqlen.trans (hwlen.trans hp'_eq)⟩
                          change (localRadialParams G T D).statePhys
                            ((localStateEquiv G T D).symm (localStateEquiv G T D z)) = t
                          rw [Equiv.symm_apply_apply]; exact hzt }

/-- **Algorithm 3 (`constructLocal`)**: builds the local state graph and ordered hierarchy (`c0 = 2`)
for any connected positive-weight multigraph `G`, branching at `N ≤ 2 * (L N)^4`. -/
noncomputable def constructLocal (G : PosGraph) : Comp (LocalHierarchyResult G) :=
  if hN : 2 * (L G.n) ^ 4 < G.n then
    constructLocalGeneral G hN
  else
    constructLocalSmall G

/-- Explicit absolute constant for Lemma 5.10 (`lem:base`). -/
def C_loc : ℝ := 1500000

/-- **Lemma 5.10 (`lem:base`)**: `constructLocal G` runs in deterministic time
`O(m + N * (1 + log₂ log₂ (N + 4)))` with explicit constant `C_loc`. -/
theorem constructLocal_cost_le (G : PosGraph) :
    ((constructLocal G).cost : ℝ) ≤
      C_loc * ((G.m : ℝ) + (G.n : ℝ) * (1 + Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 4)))) := by
  have hge2 := one_add_loglog_ge_two G.n
  have hn0 : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  unfold constructLocal
  split_ifs with hN
  · unfold constructLocalGeneral
    simp only [Comp.bindWith_cost, Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
    set T := (buildMST G.toMultigraph G.connected G.n_pos).val
    set D := (buildOwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) (localB_pos G.n)).val
    have hc_mst := buildMST_cost G.toMultigraph G.connected G.n_pos
    have hc_own := buildOwnerDecomp_cost_le (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) (localB_pos G.n)
    have hc_sg := buildLocalStateGraph_cost_le G T hN D
    have hc_td := computeThresholdData_cost_le G T D
    have hc_uf := ufRunOps_cost_le (5 * G.n) (by have := G.n_pos; omega)
      (List.replicate (10 * G.n) (.find ⟨0, by have := G.n_pos; omega⟩))
    have hm_red : (reducedGraph G T).m ≤ G.m := by
      change (reducedEdgeList G T).length ≤ G.m
      calc (reducedEdgeList G T).length ≤ (List.finRange G.m).length := List.length_filter_le _ _
        _ = G.m := List.length_finRange
    have hA_sq : D.A.card * (1 + L G.n) ^ 2 ≤ 12 * G.n := by
      have hA := D.A_card_le
      have hL1 : 1 ≤ L G.n := L_ge_one G.n
      have h1L2 : (1 + L G.n) ^ 2 ≤ 4 * (L G.n) ^ 4 := by
        have h1 : 1 + L G.n ≤ 2 * L G.n := by omega
        have h2 : (1 + L G.n) ^ 2 ≤ (2 * L G.n) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (L G.n) ^ 2 ≤ (L G.n) ^ 4 := Nat.pow_le_pow_right hL1 (by norm_num)
        have h4 : (2 * L G.n) ^ 2 = 4 * (L G.n) ^ 2 := by ring
        omega
      have hdiv : (G.n / (L G.n) ^ 4) * (L G.n) ^ 4 ≤ G.n := Nat.div_mul_le_self G.n ((L G.n) ^ 4)
      have hA' : D.A.card ≤ 2 + 2 * (G.n / (L G.n) ^ 4) := by
        change D.A.card ≤ 2 * (1 + G.n / (L G.n) ^ 4) at hA; omega
      calc D.A.card * (1 + L G.n) ^ 2
          ≤ (2 + 2 * (G.n / (L G.n) ^ 4)) * (4 * (L G.n) ^ 4) := Nat.mul_le_mul hA' h1L2
        _ = 4 * (2 * (L G.n) ^ 4) + 8 * ((G.n / (L G.n) ^ 4) * (L G.n) ^ 4) := by ring
        _ ≤ 4 * G.n + 8 * G.n := by omega
        _ = 12 * G.n := by ring
    have hA_logA : D.A.card * (1 + Nat.clog 2 (D.A.card + 1)) ≤ 12 * G.n := by
      have hA_le_N : D.A.card ≤ G.n := by
        have h1 : D.A.card ≤ Fintype.card (Fin (reducedGraph G T).n) := D.A.card_le_univ
        rw [Fintype.card_fin] at h1; exact h1
      have hclog : Nat.clog 2 (D.A.card + 1) ≤ L G.n := Nat.clog_mono_right 2 (by omega)
      have h1 : 1 + Nat.clog 2 (D.A.card + 1) ≤ (1 + L G.n) ^ 2 := by
        have : 1 + L G.n ≤ (1 + L G.n) ^ 2 := Nat.le_self_pow (by norm_num) _
        omega
      exact (Nat.mul_le_mul_left _ h1).trans hA_sq
    have hclog_b : Nat.clog 2 (localB G.n + 2) ≤ 4 * Nat.clog 2 (L G.n + 2) + 1 := by
      unfold localB
      have h1 : (L G.n) ^ 4 + 2 ≤ 2 * (L G.n + 2) ^ 4 := by
        have : (L G.n) ^ 4 ≤ (L G.n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have : 2 ≤ (L G.n + 2) ^ 4 := by
          have : 2 ≤ L G.n + 2 := by omega
          calc 2 ≤ L G.n + 2 := this
            _ ≤ (L G.n + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
        omega
      have h2 : (L G.n + 2) ^ 4 ≤ (2 ^ Nat.clog 2 (L G.n + 2)) ^ 4 :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) 4
      have h3 : (L G.n) ^ 4 + 2 ≤ 2 ^ (4 * Nat.clog 2 (L G.n + 2) + 1) := by
        calc (L G.n) ^ 4 + 2 ≤ 2 * (L G.n + 2) ^ 4 := h1
          _ ≤ 2 * (2 ^ Nat.clog 2 (L G.n + 2)) ^ 4 := Nat.mul_le_mul_left 2 h2
          _ = 2 ^ (4 * Nat.clog 2 (L G.n + 2) + 1) := by rw [← pow_mul, mul_comm 4, pow_succ]; ring
      exact Nat.clog_le_of_le_pow h3
    have htau5 : tau (5 * G.n) ≤ 4 * tau G.n := by
      have h1 : tau (5 * G.n) ≤ tau (4 * (4 * G.n)) := tau_mono (by omega)
      have h2 := tau_four_mul_le (4 * G.n)
      have h3 := tau_four_mul_le G.n
      linarith
    have htau_ll := tau_le_four_loglog G.n
    have hclog_ll := clog_L_le_four_loglog G.n
    have hlogK_le := localLogK_le_clog_L G.n
    have hc_own_R : ((buildOwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) (localB_pos G.n)).cost : ℝ) ≤
        4 * (G.m : ℝ) + 848 * (G.n : ℝ) := by
      have hnat : (buildOwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) (localB_pos G.n)).cost ≤
          4 * G.m + 848 * G.n := by
        have hown' : (buildOwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) (localB_pos G.n)).cost ≤
            4 * (reducedGraph G T).m + 800 * (reducedGraph G T).n + 4 * (D.A.card * (1 + Nat.clog 2 (D.A.card + 1))) := by
          simpa [mul_assoc] using hc_own
        have hn_eq : (reducedGraph G T).n = G.n := rfl
        omega
      exact_mod_cast hnat
    have hc_sg_R : ((buildLocalStateGraph G T D).cost : ℝ) ≤
        20 * (G.m : ℝ) + 300 * (G.n : ℝ) + 200 * (G.n : ℝ) * (Nat.clog 2 (L G.n + 2) : ℝ) := by
      have hnat : (buildLocalStateGraph G T D).cost ≤ 20 * G.m + 50 * G.n * (6 + 4 * Nat.clog 2 (L G.n + 2)) :=
        hc_sg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlogK_le) _)
      have hnat2 : 20 * G.m + 50 * G.n * (6 + 4 * Nat.clog 2 (L G.n + 2)) =
          20 * G.m + 300 * G.n + 200 * G.n * Nat.clog 2 (L G.n + 2) := by ring
      rw [hnat2] at hnat
      exact_mod_cast hnat
    have hc_uf_R : ((ufRunOps (5 * G.n) (List.replicate (10 * G.n) (.find ⟨0, by have := G.n_pos; omega⟩))).cost : ℝ) ≤
        340 * (G.n : ℝ) + 680 * (G.n : ℝ) * tau G.n := by
      simp only [List.length_replicate, Nat.cast_mul, Nat.cast_ofNat] at hc_uf
      nlinarith only [hc_uf, htau5, hn0]
    have hA_sq_R : (D.A.card * (1 + L G.n) ^ 2 : ℝ) ≤ 12 * (G.n : ℝ) := by exact_mod_cast hA_sq
    have hclog_b_R : (Nat.clog 2 (localB G.n + 2) : ℝ) ≤ 4 * (Nat.clog 2 (L G.n + 2) : ℝ) + 1 := by
      exact_mod_cast hclog_b
    set ll := 1 + Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 4))
    unfold C_loc
    push_cast
    nlinarith only [hc_mst, hc_own_R, hc_sg_R, hc_td, hc_uf_R, hA_sq_R, hclog_b_R, htau_ll, hclog_ll, hge2, hn0, hm0]
  · push Not at hN
    have hsm := constructLocalSmall_cost_le G hN
    unfold C_loc
    nlinarith

end Algorithm3

end SSSP.Local
