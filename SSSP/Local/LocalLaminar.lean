import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Primitives.SearchSelect
import SSSP.Primitives.UnionFind
import SSSP.Evaluation.Hierarchy
import SSSP.Local.OwnerConstruction
import SSSP.Local.StateGraph
import SSSP.Local.LocalArcData
import SSSP.Local.GridDefinitions
import SSSP.Local.ThresholdConstruction
import SSSP.Local.LocalStateGraphTraced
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

end SSSP.Local
