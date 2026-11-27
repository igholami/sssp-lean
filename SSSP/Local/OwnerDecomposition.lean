import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Primitives.SearchSelect
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Owner Decomposition (Section 5.1: Definition 5.1, Lemmas 5.2 and 5.3)

Formalizes:
1. `PosGraph`: connected positive-weight undirected multigraphs (`1 ≤ n`, `0 < w e`, connected).
2. Tree path splitting, median vertex, and rooting of a `SpanningTree` as a `RootedForest`.
3. Reduced graph omitting strictly tree-dominated non-tree edges (`w e > D_T(u, v)`), proving
   exact preservation of all shortest-path distances `dist` and MST structure.
4. Definition 5.1 (`OwnerDecomp G T b`): postorder `b`-marking `A_0`, Steiner branch closure `A`
   with `|A| ≤ 2 * (1 + N / b)`, pivot-deleted components of `< b` vertices and `≤ 2` pivot
   neighbors, corridor maximum cuts, connected owner cells with unique pivot `owner v ∈ A`,
   tree distance `R_v = D_T(v, owner v)`, tree bottleneck `r_v = b_T(v, owner v)`, hop bound
   `h = b + 1`, `R_v ≤ h * r_v`, `r_v = 0 ↔ v ∈ A`, and induced pivot tree `T_A` with
   corridor bottleneck `sigma p q = b_T(p, q)`.
5. Lemma 5.3 (`lem:anypivot`): `r_v ≤ b_T T v q` for every vertex `v` and every pivot `q ∈ A`.
6. Lemma 5.2 (`lem:owners`): intercell lower bounds (`r_x, r_y, sigma ≤ w`), intracell
   radius-change lower bound (`r_x ≠ r_y → r_x, r_y ≤ w`), and reduced-graph upper bound
   `w ≤ h * (r_x + r_y) + N * sigma`.
7. Constructive `buildOwnerDecomp` in `Comp` running in `O(m + N + |A| * (1 + log(|A| + 1)))` ops.
-/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives

/-! ## Section 1: Positive Connected Multigraphs (`PosGraph`) -/

/-- A connected undirected multigraph on `n ≥ 1` vertices with strictly positive edge weights. -/
structure PosGraph extends Multigraph where
  n_pos : 1 ≤ n
  w_pos : ∀ e : Fin m, 0 < w e
  connected : ∀ x y : Fin n, toMultigraph.Reachable x y

namespace PosGraph

variable (G : PosGraph)

/-- Every `PosGraph` admits a canonical root vertex `⟨0, G.n_pos⟩`. -/
def defaultRoot : Fin G.n := ⟨0, G.n_pos⟩

end PosGraph

/-! ## Section 2: Walk and Tree-Path Lemmas -/

section TreePathLemmas

variable {G : Multigraph}

/-- Total length of a walk is at most `edges * maxEdge`. -/
theorem walk_len_le_edges_mul_maxEdge :
    ∀ {x y : Fin G.n} (p : G.Walk x y), p.len ≤ (p.edges : ℝ) * p.maxEdge
  | _, _, .nil _ => by simp [Multigraph.Walk.len, Multigraph.Walk.edges, Multigraph.Walk.maxEdge]
  | _, _, .cons e _ rest => by
    simp only [Multigraph.Walk.len, Multigraph.Walk.edges, Multigraph.Walk.maxEdge, Nat.cast_add,
      Nat.cast_one]
    have ih := walk_len_le_edges_mul_maxEdge rest
    have h1 : G.w e ≤ max (G.w e) rest.maxEdge := le_max_left _ _
    have h2 : rest.maxEdge ≤ max (G.w e) rest.maxEdge := le_max_right _ _
    have hnn : (0 : ℝ) ≤ (rest.edges : ℝ) := Nat.cast_nonneg _
    have hmul : (rest.edges : ℝ) * rest.maxEdge ≤ (rest.edges : ℝ) * max (G.w e) rest.maxEdge :=
      mul_le_mul_of_nonneg_left h2 hnn
    linarith

/-- Prefix of a walk up to the first occurrence of `z ∈ p.support`. -/
def walkPrefixTo : ∀ {x y : Fin G.n} (p : G.Walk x y) (z : Fin G.n),
    z ∈ p.support → G.Walk x z
  | x, _, .nil _, z, hz => by
    simp only [Multigraph.Walk.support, List.mem_singleton] at hz
    subst hz; exact .nil z
  | x, _, .cons e h rest, z, hz =>
    if hzx : z = x then hzx ▸ .nil x
    else
      have hz' : z ∈ rest.support := (List.mem_cons.mp hz).resolve_left hzx
      .cons e h (walkPrefixTo rest z hz')

theorem walkPrefixTo_append_suffixFrom :
    ∀ {x y : Fin G.n} (p : G.Walk x y) (z : Fin G.n) (hz : z ∈ p.support),
      (walkPrefixTo p z hz).append (p.suffixFrom z hz) = p
  | x, _, .nil _, z, hz => by
    simp only [Multigraph.Walk.support, List.mem_singleton] at hz
    subst hz; simp [walkPrefixTo, Multigraph.Walk.suffixFrom, Multigraph.Walk.append]
  | x, _, .cons e h rest, z, hz => by
    unfold walkPrefixTo Multigraph.Walk.suffixFrom
    split_ifs with hzx
    · subst hzx; rfl
    · simp only [Multigraph.Walk.append]
      congr 1
      exact walkPrefixTo_append_suffixFrom rest z _

theorem walk_append_nodup_left :
    ∀ {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z),
      (p.append q).support.Nodup → p.support.Nodup
  | _, _, _, .nil _, _, _ => List.nodup_singleton _
  | x, _, _, .cons e h rest, q, hnd => by
    simp only [Multigraph.Walk.append, Multigraph.Walk.support] at hnd
    have ⟨hx, hrest⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => hx ?_, walk_append_nodup_left rest q hrest⟩
    have hsub : ∀ {a b c : Fin G.n} (r : G.Walk a b) (s : G.Walk b c) {w : Fin G.n},
        w ∈ r.support → w ∈ (r.append s).support := by
      intro a b c r s w hw
      induction r with
      | nil _ =>
        simp only [Multigraph.Walk.support, List.mem_singleton] at hw
        subst hw; exact s.head_mem_support
      | cons _ _ r' ih =>
        simp only [Multigraph.Walk.support, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih s hw')
    exact hsub rest q hm

theorem walk_append_edges :
    ∀ {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z),
      (p.append q).edges = p.edges + q.edges
  | _, _, _, .nil _, q => by simp [Multigraph.Walk.append, Multigraph.Walk.edges]
  | _, _, _, .cons _ _ rest, q => by
    simp only [Multigraph.Walk.append, Multigraph.Walk.edges, walk_append_edges rest q]; omega

theorem walk_edgeList_append :
    ∀ {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z),
      (p.append q).edgeList = p.edgeList ++ q.edgeList
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons e _ rest, q => by
    simp [Multigraph.Walk.append, Multigraph.Walk.edgeList, walk_edgeList_append rest q]

theorem walk_support_append_mem {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z) (w : Fin G.n) :
    w ∈ (p.append q).support ↔ w ∈ p.support ∨ w ∈ q.support := by
  induction p with
  | nil _ =>
    simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.mem_singleton]
    constructor
    · exact Or.inr
    · rintro (rfl | hw); exact q.head_mem_support; exact hw
  | cons _ _ rest ih =>
    simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.mem_cons, ih]
    tauto

theorem walk_support_reverse_mem {x y : Fin G.n} (p : G.Walk x y) (w : Fin G.n) :
    w ∈ p.reverse.support ↔ w ∈ p.support := by
  induction p with
  | nil _ => rfl
  | cons e h rest ih =>
    simp only [Multigraph.Walk.reverse, walk_support_append_mem, ih,
      Multigraph.Walk.support, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | rfl | rfl)
      · exact Or.inr h1
      · exact Or.inr rest.head_mem_support
      · exact Or.inl rfl
    · rintro (rfl | h1)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl h1

theorem walk_edgeList_reverse_mem {x y : Fin G.n} (p : G.Walk x y) (e : Fin G.m) :
    e ∈ p.reverse.edgeList ↔ e ∈ p.edgeList := by
  induction p with
  | nil _ => rfl
  | cons e' h rest ih =>
    simp only [Multigraph.Walk.reverse, walk_edgeList_append, List.mem_append, ih,
      Multigraph.Walk.edgeList, List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- Splitting a unique tree path at any intermediate vertex `z ∈ (treePath T x y).support`. -/
theorem treePath_split (T : SpanningTree G) {x y z : Fin G.n}
    (hz : z ∈ (treePath T x y).support) :
    (treePath T x z).append (treePath T z y) = treePath T x y := by
  let p₁ := walkPrefixTo (treePath T x y) z hz
  let p₂ := (treePath T x y).suffixFrom z hz
  have happ : p₁.append p₂ = treePath T x y := walkPrefixTo_append_suffixFrom _ z hz
  have hnd : (p₁.append p₂).support.Nodup := happ ▸ treePath_nodup T x y
  have hu : WalkUsesOnly T.edges (p₁.append p₂) := happ ▸ treePath_usesOnly T x y
  have ⟨hu₁, hu₂⟩ := (walkUsesOnly_append p₁ p₂).mp hu
  have hp₁ : p₁ = treePath T x z := treePath_unique T p₁ (walk_append_nodup_left p₁ p₂ hnd) hu₁
  have hp₂ : p₂ = treePath T z y :=
    treePath_unique T p₂ ((treePath T x y).suffixFrom_nodup z hz (treePath_nodup T x y)) hu₂
  rw [← hp₁, ← hp₂, happ]

theorem b_T_le_of_mem_treePath (T : SpanningTree G) {x y z : Fin G.n}
    (hz : z ∈ (treePath T x y).support) :
    b_T T x z ≤ b_T T x y ∧ b_T T z y ≤ b_T T x y := by
  have hsp := treePath_split T hz
  have hmax : b_T T x y = max (b_T T x z) (b_T T z y) := by
    unfold b_T; rw [← hsp, walk_maxEdge_append]
  rw [hmax]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem D_T_eq_add_of_mem_treePath (T : SpanningTree G) {x y z : Fin G.n}
    (hz : z ∈ (treePath T x y).support) :
    D_T T x y = D_T T x z + D_T T z y := by
  have hsp := treePath_split T hz
  unfold D_T; rw [← hsp, Multigraph.Walk.len_append]

theorem D_T_triangle (T : SpanningTree G) (x y z : Fin G.n) :
    D_T T x z ≤ D_T T x y + D_T T y z := by
  let w := (treePath T x y).append (treePath T y z)
  have hwu : WalkUsesOnly T.edges w :=
    (walkUsesOnly_append _ _).mpr ⟨treePath_usesOnly T x y, treePath_usesOnly T y z⟩
  have hpath : w.toPath.1 = treePath T x z :=
    treePath_unique T w.toPath.1 w.toPath.2.1 (walkUsesOnly_toPath w hwu)
  calc D_T T x z = w.toPath.1.len := by rw [hpath]; rfl
    _ ≤ w.len := w.toPath.2.2.1
    _ = D_T T x y + D_T T y z := Multigraph.Walk.len_append _ _

theorem D_T_le_edges_mul_b_T (T : SpanningTree G) (x y : Fin G.n) :
    D_T T x y ≤ ((treePath T x y).edges : ℝ) * b_T T x y :=
  walk_len_le_edges_mul_maxEdge (treePath T x y)

theorem D_T_le_n_mul_b_T (T : SpanningTree G) (x y : Fin G.n) :
    D_T T x y ≤ (G.n : ℝ) * b_T T x y := by
  have h1 := D_T_le_edges_mul_b_T T x y
  have h2 : ((treePath T x y).edges : ℝ) ≤ (G.n : ℝ) := by
    exact_mod_cast ((treePath T x y).nodup_edges_lt (treePath_nodup T x y)).le
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (b_T_nonneg T x y))

theorem treePath_of_edge (T : SpanningTree G) {x y : Fin G.n} {e : Fin G.m}
    (he : e ∈ T.edges) (hstep : G.EdgeStep x y e) :
    treePath T x y = .cons e hstep (.nil y) := by
  have hne : x ≠ y := by
    intro hxy
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.no_loop he hxy
    · exact T.no_loop he hxy.symm
  symm
  refine treePath_unique T (.cons e hstep (.nil y)) ?_ ⟨he, trivial⟩
  simp [Multigraph.Walk.support, hne]

theorem D_T_of_edge (T : SpanningTree G) {x y : Fin G.n} {e : Fin G.m}
    (he : e ∈ T.edges) (hstep : G.EdgeStep x y e) :
    D_T T x y = G.w e := by
  unfold D_T; rw [treePath_of_edge T he hstep]; simp [Multigraph.Walk.len]

theorem b_T_of_edge (T : SpanningTree G) {x y : Fin G.n} {e : Fin G.m}
    (he : e ∈ T.edges) (hstep : G.EdgeStep x y e) :
    b_T T x y = G.w e := by
  unfold b_T; rw [treePath_of_edge T he hstep]
  simp [Multigraph.Walk.maxEdge, max_eq_left (G.w_nonneg e)]

/-- Any walk using only `T.edges` has `treePath T x y` visiting a subset of its vertices
and using a subset of its edges. -/
theorem walk_toPath_support_subset :
    ∀ {x y : Fin G.n} (p : G.Walk x y) {z : Fin G.n},
      z ∈ p.toPath.1.support → z ∈ p.support
  | _, _, .nil _, _, hz => hz
  | x, _, .cons e h rest, z, hz => by
    have hsf : ∀ {a b : Fin G.n} (q : G.Walk a b) (u : Fin G.n) (hu : u ∈ q.support) {w : Fin G.n},
        w ∈ (q.suffixFrom u hu).support → w ∈ q.support := by
      intro a b q u hu w hw
      induction q with
      | nil _ =>
        simp only [Multigraph.Walk.support, List.mem_singleton] at hu
        subst hu; exact hw
      | cons e' h' r' ih =>
        unfold Multigraph.Walk.suffixFrom at hw
        split_ifs at hw with hua
        · subst hua; exact hw
        · exact List.mem_cons_of_mem _ (ih _ hw)
    unfold Multigraph.Walk.toPath at hz
    rcases htp : rest.toPath with ⟨q, hnd, hlen, hedges⟩
    rw [htp] at hz
    dsimp only at hz
    split_ifs at hz with hx
    · have hq : z ∈ q.support := hsf q x hx hz
      have hrest : z ∈ rest.support := walk_toPath_support_subset rest (by rw [htp]; exact hq)
      exact List.mem_cons_of_mem _ hrest
    · simp only [Multigraph.Walk.support, List.mem_cons] at hz
      rcases hz with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (walk_toPath_support_subset rest (by rw [htp]; exact hq))

theorem walk_toPath_edgeList_subset :
    ∀ {x y : Fin G.n} (p : G.Walk x y) {e : Fin G.m},
      e ∈ p.toPath.1.edgeList → e ∈ p.edgeList
  | _, _, .nil _, _, he => he
  | x, _, .cons e' h rest, e, he => by
    have hsf : ∀ {a b : Fin G.n} (q : G.Walk a b) (u : Fin G.n) (hu : u ∈ q.support) {f : Fin G.m},
        f ∈ (q.suffixFrom u hu).edgeList → f ∈ q.edgeList := by
      intro a b q u hu f hf
      induction q with
      | nil _ =>
        simp only [Multigraph.Walk.support, List.mem_singleton] at hu
        subst hu; exact hf
      | cons _ _ r' ih =>
        unfold Multigraph.Walk.suffixFrom at hf
        split_ifs at hf with hua
        · subst hua; exact hf
        · exact List.mem_cons_of_mem _ (ih _ hf)
    unfold Multigraph.Walk.toPath at he
    rcases htp : rest.toPath with ⟨q, hnd, hlen, hedges⟩
    rw [htp] at he
    dsimp only at he
    split_ifs at he with hx
    · have hq : e ∈ q.edgeList := hsf q x hx he
      exact List.mem_cons_of_mem _ (walk_toPath_edgeList_subset rest (by rw [htp]; exact hq))
    · simp only [Multigraph.Walk.edgeList, List.mem_cons] at he
      rcases he with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (walk_toPath_edgeList_subset rest (by rw [htp]; exact hq))

theorem treePath_support_subset_of_walk (T : SpanningTree G) {x y : Fin G.n}
    (p : G.Walk x y) (hp : WalkUsesOnly T.edges p) {z : Fin G.n}
    (hz : z ∈ (treePath T x y).support) : z ∈ p.support := by
  have heq : p.toPath.1 = treePath T x y :=
    treePath_unique T p.toPath.1 p.toPath.2.1 (walkUsesOnly_toPath p hp)
  rw [← heq] at hz
  exact walk_toPath_support_subset p hz

theorem treePath_edgeList_subset_of_walk (T : SpanningTree G) {x y : Fin G.n}
    (p : G.Walk x y) (hp : WalkUsesOnly T.edges p) {e : Fin G.m}
    (he : e ∈ (treePath T x y).edgeList) : e ∈ p.edgeList := by
  have heq : p.toPath.1 = treePath T x y :=
    treePath_unique T p.toPath.1 p.toPath.2.1 (walkUsesOnly_toPath p hp)
  rw [← heq] at he
  exact walk_toPath_edgeList_subset p he

theorem treePath_mem_support_of_append (T : SpanningTree G) (x y z w : Fin G.n)
    (hw : w ∈ (treePath T x z).support) :
    w ∈ (treePath T x y).support ∨ w ∈ (treePath T y z).support := by
  have h1 := treePath_support_subset_of_walk T ((treePath T x y).append (treePath T y z))
    ((walkUsesOnly_append _ _).mpr ⟨treePath_usesOnly T x y, treePath_usesOnly T y z⟩) hw
  exact (walk_support_append_mem _ _ w).mp h1

/-- Every three vertices `a, b, c` in a spanning tree have a median vertex `m` lying on
all three pairwise tree paths `T[a, b]`, `T[b, c]`, and `T[c, a]`. -/
theorem treePath_median (T : SpanningTree G) (a b c : Fin G.n) :
    ∃ m : Fin G.n,
      m ∈ (treePath T a b).support ∧
      m ∈ (treePath T b c).support ∧
      m ∈ (treePath T c a).support := by
  -- Find a vertex `m` on `treePath T a b ∩ treePath T a c` maximizing `(treePath T a m).edges`.
  classical
  let common := Finset.univ.filter fun m : Fin G.n =>
    m ∈ (treePath T a b).support ∧ m ∈ (treePath T a c).support
  have ha_mem : a ∈ common := by
    simp [common, Multigraph.Walk.head_mem_support]
  obtain ⟨m, hm_mem, hm_max⟩ := common.exists_max_image (fun v => (treePath T a v).edges) ⟨a, ha_mem⟩
  have ⟨hm_ab, hm_ac⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨m, hm_ab, ?_, ?_⟩
  · -- Show `(treePath T m b).reverse.append (treePath T m c)` is simple, hence equals `treePath T b c`.
    have hdisj : ∀ w : Fin G.n, w ∈ (treePath T m b).support → w ∈ (treePath T m c).support → w = m := by
      intro w hwb hwc
      have hsp_ab := treePath_split T hm_ab
      have hsp_ac := treePath_split T hm_ac
      have hw_ab : w ∈ (treePath T a b).support := by
        rw [← hsp_ab, walk_support_append_mem]; exact Or.inr hwb
      have hw_ac : w ∈ (treePath T a c).support := by
        rw [← hsp_ac, walk_support_append_mem]; exact Or.inr hwc
      have hw_common : w ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ab, hw_ac⟩
      have hle := hm_max w hw_common
      -- Since `m` is on `treePath T a w`? Wait: `treePath T a m` + `treePath T m w` is a prefix of `treePath T a b`!
      have hsp_mb := treePath_split T hwb
      have hsp_ab2 : ((treePath T a m).append (treePath T m w)).append (treePath T w b) = treePath T a b := by
        have hassoc : ∀ {x₁ x₂ x₃ x₄ : Fin G.n} (p₁ : G.Walk x₁ x₂) (p₂ : G.Walk x₂ x₃) (p₃ : G.Walk x₃ x₄),
            (p₁.append p₂).append p₃ = p₁.append (p₂.append p₃) := by
          intro x₁ x₂ x₃ x₄ p₁ p₂ p₃
          induction p₁ with
          | nil _ => rfl
          | cons e h r ih => simp [Multigraph.Walk.append, ih]
        rw [hassoc, hsp_mb, hsp_ab]
      have hnd_amw : ((treePath T a m).append (treePath T m w)).support.Nodup :=
        walk_append_nodup_left _ _ (hsp_ab2 ▸ treePath_nodup T a b)
      have hu_amw : WalkUsesOnly T.edges ((treePath T a m).append (treePath T m w)) :=
        (walkUsesOnly_append _ _).mpr ⟨treePath_usesOnly T a m, treePath_usesOnly T m w⟩
      have heq_aw : (treePath T a m).append (treePath T m w) = treePath T a w :=
        treePath_unique T _ hnd_amw hu_amw
      have hedges : (treePath T a w).edges = (treePath T a m).edges + (treePath T m w).edges := by
        rw [← heq_aw, walk_append_edges]
      have hmw0 : (treePath T m w).edges = 0 := by omega
      cases hmw : treePath T m w with
      | nil _ => rfl
      | cons _ _ _ => rw [hmw] at hmw0; simp [Multigraph.Walk.edges] at hmw0
    -- Now prove `((treePath T m b).reverse.append (treePath T m c)).support.Nodup`:
    have happ_nodup : ∀ {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z),
        p.support.Nodup → q.support.Nodup →
        (∀ w, w ∈ p.support → w ∈ q.support → w = y) →
        (p.append q).support.Nodup := by
      intro x y z p q hnp hnq hmeet
      induction p with
      | nil _ => exact hnq
      | cons e h rest ih =>
        simp only [Multigraph.Walk.append, Multigraph.Walk.support]
        have ⟨hx₀, hnr⟩ := List.nodup_cons.mp hnp
        refine List.nodup_cons.mpr ⟨?_, ih q hnr hnq (fun w hwr hwq => hmeet w (List.mem_cons_of_mem _ hwr) hwq)⟩
        intro hm
        rw [walk_support_append_mem] at hm
        rcases hm with hmr | hmq
        · exact hx₀ hmr
        · have heq := hmeet _ (Multigraph.Walk.head_mem_support _) hmq
          subst heq
          exact hx₀ rest.last_mem_support
    have hbm_rev : (treePath T m b).reverse = treePath T b m := treePath_reverse T m b
    have hnd_bc : ((treePath T b m).append (treePath T m c)).support.Nodup := by
      refine happ_nodup (treePath T b m) (treePath T m c) (treePath_nodup T b m) (treePath_nodup T m c) ?_
      intro w hwb hwc
      rw [← hbm_rev, walk_support_reverse_mem] at hwb
      exact hdisj w hwb hwc
    have heq_bc : (treePath T b m).append (treePath T m c) = treePath T b c :=
      treePath_unique T _ hnd_bc ((walkUsesOnly_append _ _).mpr ⟨treePath_usesOnly T b m, treePath_usesOnly T m c⟩)
    rw [← heq_bc, walk_support_append_mem]
    exact Or.inr (treePath T m c).head_mem_support
  · rw [← treePath_reverse T a c, walk_support_reverse_mem]
    exact hm_ac

/-- Deleting an edge `e ∈ T.edges` leaves `x` and `y` in the same component iff `e ∉ (treePath T x y).edgeList`. -/
theorem reachableIn_erase_iff_notMem_treePath (T : SpanningTree G) {e : Fin G.m} (he : e ∈ T.edges)
    (x y : Fin G.n) :
    ReachableIn G (T.edges.erase e) x y ↔ e ∉ (treePath T x y).edgeList := by
  constructor
  · rintro ⟨p, hp⟩ hm
    have hpT : WalkUsesOnly T.edges p := walkUsesOnly_mono (Finset.erase_subset e T.edges) hp
    have hm' : e ∈ p.edgeList := treePath_edgeList_subset_of_walk T p hpT hm
    have he_er := (walkUsesOnly_iff_mem_edgeList _ p).mp hp e hm'
    exact (Finset.mem_erase.mp he_er).1 rfl
  · intro hnot
    refine ⟨treePath T x y, (walkUsesOnly_iff_mem_edgeList _ _).mpr fun f hf => ?_⟩
    refine Finset.mem_erase.mpr ⟨fun hfe => hnot (hfe ▸ hf), ?_⟩
    exact (walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T x y) f hf

/-- Any edge `e ∈ T.edges` lies on `treePath T x y` iff `e` separates `x` and `y` across `fundamentalCut T e`. -/
theorem mem_treePath_edgeList_iff_separates (T : SpanningTree G) {e : Fin G.m} (he : e ∈ T.edges)
    (x y : Fin G.n) :
    e ∈ (treePath T x y).edgeList ↔
      (x ∈ fundamentalCut T e ∧ y ∉ fundamentalCut T e) ∨
      (x ∉ fundamentalCut T e ∧ y ∈ fundamentalCut T e) := by
  constructor
  · exact treePath_edge_separates T
  · intro hsep
    by_contra hnot
    have hr : ReachableIn G (T.edges.erase e) x y :=
      (reachableIn_erase_iff_notMem_treePath T he x y).mpr hnot
    rcases hsep with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [mem_fundamentalCut_iff] at hx hy
      exact hy (reachableIn_trans hx hr)
    · rw [mem_fundamentalCut_iff] at hx hy
      exact hx (reachableIn_trans hy (reachableIn_symm hr))

/-! ### Self-Contained Rooted Tree & Postorder Marking -/

/-- A rooted tree on `n` vertices given by parent pointers and consistent depth. -/
structure RootedTree (n : ℕ) where
  parent : Fin n → Option (Fin n)
  depth : Fin n → ℕ
  depth_root : ∀ v, parent v = none → depth v = 0
  depth_parent : ∀ v p, parent v = some p → depth v = depth p + 1

namespace RootedTree

variable {n : ℕ} (F : RootedTree n)

def ancestorUp (v : Fin n) : ℕ → Fin n
  | 0 => v
  | t + 1 => match F.parent v with | none => v | some p => ancestorUp p t

theorem depth_ancestorUp (v : Fin n) (t : ℕ) : F.depth (F.ancestorUp v t) = F.depth v - t := by
  induction t generalizing v with
  | zero => simp [ancestorUp]
  | succ t ih =>
    cases hp : F.parent v with
    | none => simp [ancestorUp, hp, F.depth_root v hp]
    | some p => simp only [ancestorUp, hp, ih p, F.depth_parent v p hp]; omega

def ancestorAt (v : Fin n) (d : ℕ) : Fin n := F.ancestorUp v (F.depth v - d)

theorem depth_ancestorAt {v : Fin n} {d : ℕ} (hd : d ≤ F.depth v) :
    F.depth (F.ancestorAt v d) = d := by
  unfold ancestorAt; rw [F.depth_ancestorUp]; omega

theorem ancestorUp_add (v : Fin n) (t₁ t₂ : ℕ) :
    F.ancestorUp (F.ancestorUp v t₁) t₂ = F.ancestorUp v (t₁ + t₂) := by
  induction t₁ generalizing v with
  | zero => simp [ancestorUp]
  | succ t₁ ih =>
    cases hp : F.parent v with
    | none =>
      have hroot : ∀ k, F.ancestorUp v k = v := fun k => by cases k <;> simp [ancestorUp, hp]
      simp [hroot]
    | some p =>
      simp only [ancestorUp, hp, Nat.succ_add, ih p]

def IsAncestor (a v : Fin n) : Prop :=
  F.depth a ≤ F.depth v ∧ F.ancestorAt v (F.depth a) = a

theorem isAncestor_refl (v : Fin n) : F.IsAncestor v v :=
  ⟨le_refl _, by simp [ancestorAt, ancestorUp]⟩

theorem isAncestor_antisymm {a b : Fin n} (h1 : F.IsAncestor a b) (h2 : F.IsAncestor b a) : a = b := by
  have hd : F.depth a = F.depth b := le_antisymm h1.1 h2.1
  have := h1.2; rw [hd] at this; simpa [ancestorAt, ancestorUp] using this.symm

theorem isAncestor_trans {a b c : Fin n} (hab : F.IsAncestor a b) (hbc : F.IsAncestor b c) :
    F.IsAncestor a c := by
  have h1 := hab.1; have h2 := hbc.1
  refine ⟨le_trans h1 h2, ?_⟩
  unfold ancestorAt
  rw [show F.depth c - F.depth a = (F.depth c - F.depth b) + (F.depth b - F.depth a) by omega,
    ← F.ancestorUp_add, show F.ancestorUp c (F.depth c - F.depth b) = b from hbc.2]
  exact hab.2

theorem isAncestor_parent {v p : Fin n} (hp : F.parent v = some p) : F.IsAncestor p v := by
  have hd := F.depth_parent v p hp
  refine ⟨by omega, ?_⟩
  unfold ancestorAt
  rw [show F.depth v - F.depth p = 1 by omega]
  simp [ancestorUp, hp]

theorem isAncestor_ancestorAt {v : Fin n} {d : ℕ} (hd : d ≤ F.depth v) :
    F.IsAncestor (F.ancestorAt v d) v :=
  ⟨by rw [F.depth_ancestorAt hd]; exact hd, by rw [F.depth_ancestorAt hd]⟩

theorem isAncestor_of_eq_depth {a b v : Fin n} (ha : F.IsAncestor a v) (hb : F.IsAncestor b v)
    (hd : F.depth a = F.depth b) : a = b := by
  rw [← ha.2, ← hb.2, hd]

theorem isAncestor_of_parent_ne {a v p : Fin n} (hp : F.parent v = some p)
    (ha : F.IsAncestor a v) (hne : a ≠ v) : F.IsAncestor a p := by
  have hd := F.depth_parent v p hp
  have hlt : F.depth a < F.depth v := by
    rcases lt_or_eq_of_le ha.1 with h | h
    · exact h
    · exact absurd (F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) h) hne
  refine ⟨by omega, ?_⟩
  have h1 := ha.2
  unfold ancestorAt at h1 ⊢
  rw [show F.depth v - F.depth a = 1 + (F.depth p - F.depth a) by omega,
    ← F.ancestorUp_add] at h1
  simpa [ancestorUp, hp] using h1

theorem depth_lt (v : Fin n) : F.depth v < n := by
  by_contra hge
  push Not at hge
  have hinj : Function.Injective (fun i : Fin (n + 1) => F.ancestorUp v i.val) := by
    intro i j hij
    dsimp only at hij
    have hd1 := F.depth_ancestorUp v i.val
    have hd2 := F.depth_ancestorUp v j.val
    rw [hij] at hd1
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

def children (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun c => decide (F.parent c = some v)

theorem mem_children_iff (v c : Fin n) : c ∈ F.children v ↔ F.parent c = some v := by
  simp [children]

theorem children_nodup (v : Fin n) : (F.children v).Nodup :=
  (List.nodup_finRange n).filter _

theorem child_depth_lt {v c : Fin n} (hc : c ∈ F.children v) : n - F.depth c < n - F.depth v := by
  have hp := (F.mem_children_iff v c).mp hc
  have := F.depth_parent c v hp
  have := F.depth_lt c
  omega

private theorem map_attach_eq {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1

noncomputable def descSet (v : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun x => F.IsAncestor v x

def subtreeSize (v : Fin n) : ℕ :=
  1 + ((F.children v).attach.map fun x => subtreeSize x.1).sum
termination_by n - F.depth v
decreasing_by exact F.child_depth_lt x.2

theorem subtreeSize_eq (v : Fin n) :
    F.subtreeSize v = 1 + ((F.children v).map F.subtreeSize).sum := by
  rw [subtreeSize, map_attach_eq]

def resSum (B : ℕ) (v : Fin n) : ℕ :=
  1 + ((F.children v).attach.map fun x => if B ≤ resSum B x.1 then 0 else resSum B x.1).sum
termination_by n - F.depth v
decreasing_by exact F.child_depth_lt x.2

def resReturn (B : ℕ) (v : Fin n) : ℕ :=
  if B ≤ F.resSum B v then 0 else F.resSum B v

def isPostMark (B : ℕ) (v : Fin n) : Bool :=
  decide (B ≤ F.resSum B v)

theorem resSum_eq (B : ℕ) (v : Fin n) :
    F.resSum B v = 1 + ((F.children v).map (F.resReturn B)).sum := by
  rw [resSum]
  exact congrArg (fun l => 1 + l.sum) (map_attach_eq (F.children v) (F.resReturn B))

def postMarkCount (B : ℕ) (v : Fin n) : ℕ :=
  (if F.isPostMark B v then 1 else 0) + ((F.children v).attach.map fun x => postMarkCount B x.1).sum
termination_by n - F.depth v
decreasing_by exact F.child_depth_lt x.2

theorem postMarkCount_eq (B : ℕ) (v : Fin n) :
    F.postMarkCount B v = (if F.isPostMark B v then 1 else 0) + ((F.children v).map (F.postMarkCount B)).sum := by
  rw [postMarkCount, map_attach_eq]

private theorem sum_map_eq_toFinset_sum {α : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have hnot : a ∉ rest.toFinset := by simpa using hnd.1
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hnd.2]

theorem descSet_partition (v : Fin n) :
    F.descSet v = insert v ((F.children v).toFinset.biUnion F.descSet) := by
  classical
  ext x
  simp only [descSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_biUnion, List.mem_toFinset, mem_children_iff]
  constructor
  · intro hvx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      have hlt : F.depth v < F.depth x := by
        rcases lt_or_eq_of_le hvx.1 with h | h
        · exact h
        · exact absurd (F.isAncestor_of_eq_depth hvx (F.isAncestor_refl x) h).symm hxv
      let c := F.ancestorAt x (F.depth v + 1)
      have hcx : F.IsAncestor c x := F.isAncestor_ancestorAt (by omega)
      have hcd : F.depth c = F.depth v + 1 := F.depth_ancestorAt (by omega)
      refine ⟨c, ?_, hcx⟩
      cases hp : F.parent c with
      | none => have := F.depth_root c hp; omega
      | some p =>
        have hpd := F.depth_parent c p hp
        have hpx := F.isAncestor_trans (F.isAncestor_parent hp) hcx
        rw [F.isAncestor_of_eq_depth hpx hvx (by omega)]
  · rintro (rfl | ⟨c, hpc, hcx⟩)
    · exact F.isAncestor_refl x
    · exact F.isAncestor_trans (F.isAncestor_parent hpc) hcx

theorem subtreeSize_eq_card_descSet (v : Fin n) : F.subtreeSize v = (F.descSet v).card := by
  classical
  rw [F.subtreeSize_eq, F.descSet_partition]
  have hv_not : v ∉ (F.children v).toFinset.biUnion F.descSet := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, mem_children_iff, descSet,
      Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro c hpc hcv; have := F.depth_parent c v hpc; have := hcv.1; omega
  have hdisj : Set.PairwiseDisjoint ((F.children v).toFinset : Set (Fin n)) F.descSet := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_coe, List.mem_toFinset, mem_children_iff] at hc₁ hc₂
    simp only [descSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have := F.depth_parent c₁ v hc₁; have := F.depth_parent c₂ v hc₂
    exact hne (F.isAncestor_of_eq_depth hx₁ hx₂ (by omega))
  rw [Finset.card_insert_of_notMem hv_not, Finset.card_biUnion hdisj,
      sum_map_eq_toFinset_sum _ (F.children_nodup v)]
  have hcongr : ∑ c ∈ (F.children v).toFinset, F.subtreeSize c =
      ∑ c ∈ (F.children v).toFinset, (F.descSet c).card :=
    Finset.sum_congr rfl fun c hc => subtreeSize_eq_card_descSet c
  rw [hcongr]; omega
termination_by n - F.depth v
decreasing_by exact F.child_depth_lt (List.mem_toFinset.mp hc)

theorem postMarkCount_accounting (B : ℕ) (v : Fin n) :
    B * F.postMarkCount B v + F.resReturn B v ≤ F.subtreeSize v := by
  rw [F.postMarkCount_eq, F.subtreeSize_eq]
  have hsum : B * ((F.children v).map (F.postMarkCount B)).sum +
      ((F.children v).map (F.resReturn B)).sum ≤ ((F.children v).map F.subtreeSize).sum := by
    have haux : ∀ (l : List (Fin n)),
        (∀ c ∈ l, B * F.postMarkCount B c + F.resReturn B c ≤ F.subtreeSize c) →
        B * (l.map (F.postMarkCount B)).sum + (l.map (F.resReturn B)).sum ≤ (l.map F.subtreeSize).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hall
        have h1 := hall a List.mem_cons_self
        have h2 := ih (fun c hc => hall c (List.mem_cons_of_mem _ hc))
        simp only [List.map_cons, List.sum_cons, Nat.mul_add] at *; omega
    exact haux (F.children v) fun c hc => postMarkCount_accounting B c
  unfold resReturn isPostMark
  have hres := F.resSum_eq B v
  by_cases hB : B ≤ F.resSum B v
  · simp only [hB, ↓reduceIte, decide_true, add_zero, Nat.mul_add, mul_one]; omega
  · simp only [hB, ↓reduceIte, decide_false, Bool.false_eq_true, zero_add]; omega
termination_by n - F.depth v
decreasing_by exact F.child_depth_lt hc

theorem postMarkCount_eq_card_filter (B : ℕ) (v : Fin n) :
    F.postMarkCount B v = ((F.descSet v).filter fun x => F.isPostMark B x = true).card := by
  classical
  rw [F.postMarkCount_eq, F.descSet_partition, Finset.filter_insert]
  have hv_not : v ∉ ((F.children v).toFinset.biUnion F.descSet).filter fun x => F.isPostMark B x = true := by
    simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, mem_children_iff, descSet,
      Finset.mem_univ, true_and, not_and]
    rintro ⟨c, hpc, hcv⟩ _
    have := F.depth_parent c v hpc; have := hcv.1; omega
  have hfilt : ((F.children v).toFinset.biUnion F.descSet).filter (fun x => F.isPostMark B x = true) =
      (F.children v).toFinset.biUnion (fun c => (F.descSet c).filter fun x => F.isPostMark B x = true) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
  have hdisj : Set.PairwiseDisjoint ((F.children v).toFinset : Set (Fin n))
      (fun c => (F.descSet c).filter fun x => F.isPostMark B x = true) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_coe, List.mem_toFinset, mem_children_iff] at hc₁ hc₂
    simp only [Finset.mem_filter, descSet, Finset.mem_univ, true_and] at hx₁ hx₂
    have := F.depth_parent c₁ v hc₁; have := F.depth_parent c₂ v hc₂
    exact hne (F.isAncestor_of_eq_depth hx₁.1 hx₂.1 (by omega))
  have hsum : ((F.children v).map (F.postMarkCount B)).sum =
      (((F.children v).toFinset.biUnion F.descSet).filter fun x => F.isPostMark B x = true).card := by
    rw [hfilt, Finset.card_biUnion hdisj, sum_map_eq_toFinset_sum _ (F.children_nodup v)]
    exact Finset.sum_congr rfl fun c hc => postMarkCount_eq_card_filter B c
  by_cases hv : F.isPostMark B v = true
  · simp only [hv, ↓reduceIte, Finset.card_insert_of_notMem hv_not, hsum]; omega
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, hsum, zero_add]
termination_by n - F.depth v
decreasing_by exact F.child_depth_lt (List.mem_toFinset.mp hc)

end RootedTree

/-! ### Rooting a Spanning Tree as a `RootedTree` -/

/-- The parent vertex of `v` in `T` rooted at `root`: `none` for `v = root`, and the first
neighbor along `treePath T v root` otherwise. -/
noncomputable def treeParent (T : SpanningTree G) (root v : Fin G.n) : Option (Fin G.n) :=
  match treePath T v root with
  | .nil _ => none
  | @Multigraph.Walk.cons _ _ p _ _ _ _ => some p

/-- The parent edge of `v` in `T` rooted at `root`. -/
noncomputable def treeParentEdge (T : SpanningTree G) (root v : Fin G.n) : Option (Fin G.m) :=
  match treePath T v root with
  | .nil _ => none
  | .cons e _ _ => some e

theorem treeParent_eq_none_iff (T : SpanningTree G) (root v : Fin G.n) :
    treeParent T root v = none ↔ v = root := by
  unfold treeParent
  cases h : treePath T v root with
  | nil _ => simp
  | cons e hstep rest =>
    simp only [reduceCtorEq, false_iff]
    intro hvr
    subst hvr
    rw [treePath_self] at h
    cases h

theorem treeParent_some_spec (T : SpanningTree G) (root v p : Fin G.n)
    (hp : treeParent T root v = some p) :
    ∃ e ∈ T.edges, ∃ hstep : G.EdgeStep v p e,
      treeParentEdge T root v = some e ∧
      (treePath T v root).edges = (treePath T p root).edges + 1 ∧
      treePath T v root = .cons e hstep (treePath T p root) := by
  unfold treeParent at hp
  cases h : treePath T v root with
  | nil _ => rw [h] at hp; cases hp
  | cons e hstep rest =>
    rename_i p'
    rw [h] at hp
    cases hp
    have hu := treePath_usesOnly T v root
    have hnd := treePath_nodup T v root
    rw [h] at hu hnd
    have hrest_eq : rest = treePath T p root :=
      treePath_unique T rest (List.nodup_cons.mp hnd).2 hu.2
    refine ⟨e, hu.1, hstep, ?_, ?_, ?_⟩
    · unfold treeParentEdge; rw [h]
    · simp only [Multigraph.Walk.edges, hrest_eq]
    · rw [hrest_eq]

/-- Rooted tree obtained by rooting spanning tree `T` at `root`. -/
noncomputable def rootedOfTree (T : SpanningTree G) (root : Fin G.n) : RootedTree G.n where
  parent := treeParent T root
  depth := fun v => (treePath T v root).edges
  depth_root := fun v hv => by
    have hvr := (treeParent_eq_none_iff T root v).mp hv
    subst hvr; rw [treePath_self]; rfl
  depth_parent := fun v p hp => by
    obtain ⟨_, _, _, _, hdep, _⟩ := treeParent_some_spec T root v p hp
    exact hdep

theorem rootedOfTree_isAncestor_root (T : SpanningTree G) (root v : Fin G.n) :
    (rootedOfTree T root).IsAncestor root v := by
  have hgen : ∀ d (x : Fin G.n), (rootedOfTree T root).depth x = d →
      (rootedOfTree T root).IsAncestor root x := by
    intro d
    induction d with
    | zero =>
      intro x hx
      cases hp : (rootedOfTree T root).parent x with
      | none =>
        have hxr := (treeParent_eq_none_iff T root x).mp hp
        subst hxr; exact (rootedOfTree T x).isAncestor_refl x
      | some p =>
        have := (rootedOfTree T root).depth_parent x p hp
        omega
    | succ d ih =>
      intro x hx
      cases hp : (rootedOfTree T root).parent x with
      | none =>
        have := (rootedOfTree T root).depth_root x hp
        omega
      | some p =>
        have hdp := (rootedOfTree T root).depth_parent x p hp
        exact (rootedOfTree T root).isAncestor_trans (ih p (by omega))
          ((rootedOfTree T root).isAncestor_parent hp)
  exact hgen _ v rfl

theorem rootedOfTree_edge_orient (T : SpanningTree G) (root : Fin G.n) {x y : Fin G.n}
    {e : Fin G.m} (he : e ∈ T.edges) (hstep : G.EdgeStep x y e) :
    (rootedOfTree T root).parent x = some y ∨ (rootedOfTree T root).parent y = some x := by
  -- Either `y` is the first step of `treePath T x root`, or `x` is not on `treePath T y root`
  -- Wait: simply compare whether `y ∈ (treePath T x root).support`.
  by_cases hy : y ∈ (treePath T x root).support
  · left
    have hsp := treePath_split T hy
    rw [treePath_of_edge T he hstep] at hsp
    change treeParent T root x = some y
    unfold treeParent
    rw [← hsp]
    rfl
  · right
    -- Since `y ∉ (treePath T x root).support`, `.cons e (G.edgeStep_symm hstep) (treePath T x root)` is simple!
    have hnd : (Multigraph.Walk.cons e (G.edgeStep_symm hstep) (treePath T x root)).support.Nodup :=
      List.nodup_cons.mpr ⟨hy, treePath_nodup T x root⟩
    have heq := treePath_unique T (.cons e (G.edgeStep_symm hstep) (treePath T x root))
      hnd ⟨he, treePath_usesOnly T x root⟩
    change treeParent T root y = some x
    unfold treeParent
    rw [← heq]

theorem rootedOfTree_mem_treePath_of_isAncestor (T : SpanningTree G) (root a v : Fin G.n)
    (hanc : (rootedOfTree T root).IsAncestor a v) :
    ∀ x, (rootedOfTree T root).IsAncestor a x → (rootedOfTree T root).IsAncestor x v →
      x ∈ (treePath T a v).support := by
  -- First prove `treePath T v a` follows parent pointers upward!
  have hup : ∀ d (u w : Fin G.n), (rootedOfTree T root).IsAncestor u w →
      (rootedOfTree T root).depth w - (rootedOfTree T root).depth u = d →
      ∀ z, (rootedOfTree T root).IsAncestor u z → (rootedOfTree T root).IsAncestor z w →
        z ∈ (treePath T w u).support := by
    intro d
    induction d with
    | zero =>
      intro u w huw hd z huz hzw
      have hdeq : (rootedOfTree T root).depth u = (rootedOfTree T root).depth w := by
        have := huw.1; omega
      have huw_eq : u = w :=
        (rootedOfTree T root).isAncestor_of_eq_depth huw ((rootedOfTree T root).isAncestor_refl w) hdeq
      subst huw_eq
      have hzu : z = u := (rootedOfTree T root).isAncestor_antisymm hzw huz
      subst hzu; exact (treePath T z z).head_mem_support
    | succ d ih =>
      intro u w huw hd z huz hzw
      have hne : w ≠ u := by intro h; subst h; omega
      cases hp : (rootedOfTree T root).parent w with
      | none =>
        have hwr := (treeParent_eq_none_iff T root w).mp hp
        have hd0 := (rootedOfTree T root).depth_root w hp
        have := huw.1
        omega
      | some p =>
        obtain ⟨e, heT, hstep, _, hdep, htp⟩ := treeParent_some_spec T root w p hp
        have hup_anc : (rootedOfTree T root).IsAncestor u p :=
          (rootedOfTree T root).isAncestor_of_parent_ne hp huw hne.symm
        have hdp : (rootedOfTree T root).depth p - (rootedOfTree T root).depth u = d := by
          have := hup_anc.1; have := (rootedOfTree T root).depth_parent w p hp; omega
        have hwn : w ∉ (treePath T p u).support := by
          intro hwm
          have hdep_le : ∀ k (x₁ x₂ : Fin G.n), (rootedOfTree T root).IsAncestor x₂ x₁ →
              (rootedOfTree T root).depth x₁ - (rootedOfTree T root).depth x₂ = k →
              ∀ q ∈ (treePath T x₁ x₂).support,
                (rootedOfTree T root).depth q ≤ (rootedOfTree T root).depth x₁ := by
            intro k
            induction k with
            | zero =>
              intro x₁ x₂ h12 hk q hq
              have hde : (rootedOfTree T root).depth x₂ = (rootedOfTree T root).depth x₁ := by
                have := h12.1; omega
              have heq := (rootedOfTree T root).isAncestor_of_eq_depth h12
                ((rootedOfTree T root).isAncestor_refl x₁) hde
              subst heq; rw [treePath_self] at hq
              simp only [Multigraph.Walk.support, List.mem_singleton] at hq; subst hq; exact le_refl _
            | succ k ihk =>
              intro x₁ x₂ h12 hk q hq
              cases hp1 : (rootedOfTree T root).parent x₁ with
              | none =>
                have := h12.1; have := (rootedOfTree T root).depth_root x₁ hp1; omega
              | some p₁ =>
                obtain ⟨e₁, he₁, hst₁, _, hd₁, htp₁⟩ := treeParent_some_spec T root x₁ p₁ hp1
                have hne1 : x₂ ≠ x₁ := by intro h; subst h; omega
                have h2p1 := (rootedOfTree T root).isAncestor_of_parent_ne hp1 h12 hne1
                have hwalk : WalkUsesOnly T.edges (.cons e₁ hst₁ (treePath T p₁ x₂)) :=
                  ⟨he₁, treePath_usesOnly T p₁ x₂⟩
                have hq' := treePath_support_subset_of_walk T _ hwalk hq
                simp only [Multigraph.Walk.support, List.mem_cons] at hq'
                rcases hq' with rfl | hq''
                · exact le_refl _
                · have hle := ihk p₁ x₂ h2p1 (by have := h2p1.1; have := (rootedOfTree T root).depth_parent x₁ p₁ hp1; omega) q hq''
                  have := (rootedOfTree T root).depth_parent x₁ p₁ hp1
                  omega
          have := hdep_le _ p u hup_anc rfl w hwm
          have := (rootedOfTree T root).depth_parent w p hp
          omega
        have hwu_eq : treePath T w u = .cons e hstep (treePath T p u) :=
          (treePath_unique T (.cons e hstep (treePath T p u))
            (List.nodup_cons.mpr ⟨hwn, treePath_nodup T p u⟩) ⟨heT, treePath_usesOnly T p u⟩).symm
        by_cases hzw_eq : z = w
        · subst hzw_eq; exact (treePath T z u).head_mem_support
        · have hzp : (rootedOfTree T root).IsAncestor z p :=
            (rootedOfTree T root).isAncestor_of_parent_ne hp hzw hzw_eq
          rw [hwu_eq]; exact List.mem_cons_of_mem _ (ih u p hup_anc hdp z huz hzp)
  intro x hax hxv
  rw [← treePath_reverse T v a, walk_support_reverse_mem]
  exact hup _ a v hanc rfl x hax hxv

end TreePathLemmas

/-! ## Section 3: Reduced Graph (Omitting Strictly Tree-Dominated Edges) -/

section ReducedGraph

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

/-- Predicate selecting edges of `G` not strictly heavier than their MST path. -/
noncomputable def keepReducedEdge (e : Fin G.m) : Bool := by
  classical
  exact decide (G.w e ≤ D_T T (G.u e) (G.v e))

/-- List of edge indices retained in the reduced graph. -/
noncomputable def reducedEdgeList : List (Fin G.m) :=
  (List.finRange G.m).filter (keepReducedEdge G T)

theorem reducedEdgeList_nodup : (reducedEdgeList G T).Nodup :=
  (List.nodup_finRange G.m).filter _

theorem mem_reducedEdgeList_iff (e : Fin G.m) :
    e ∈ reducedEdgeList G T ↔ G.w e ≤ D_T T (G.u e) (G.v e) := by
  classical
  simp [reducedEdgeList, keepReducedEdge]

theorem tree_edge_mem_reducedEdgeList {e : Fin G.m} (he : e ∈ T.edges) :
    e ∈ reducedEdgeList G T := by
  rw [mem_reducedEdgeList_iff]
  rw [D_T_of_edge T he (Or.inl ⟨rfl, rfl⟩)]

/-- Map a reduced edge index back to the original graph edge index. -/
noncomputable def reducedOrigEdge (i : Fin (reducedEdgeList G T).length) : Fin G.m :=
  (reducedEdgeList G T)[i]

theorem reducedOrigEdge_inj : Function.Injective (reducedOrigEdge G T) := by
  intro i j hij
  have hnd := reducedEdgeList_nodup G T
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

/-- The underlying `Multigraph` of `reducedGraph G T`, keeping edges with `G.w e ≤ D_T T u v`. -/
noncomputable def reducedMultigraph : Multigraph where
  n := G.n
  m := (reducedEdgeList G T).length
  u := fun i => G.u (reducedOrigEdge G T i)
  v := fun i => G.v (reducedOrigEdge G T i)
  w := fun i => G.w (reducedOrigEdge G T i)
  w_nonneg := fun i => G.w_nonneg (reducedOrigEdge G T i)
  adj := fun x =>
    (List.finRange (reducedEdgeList G T).length).filter fun i =>
      decide (G.u (reducedOrigEdge G T i) = x ∨ G.v (reducedOrigEdge G T i) = x)
  adj_mem := fun x i => by simp
  adj_nodup := fun x => (List.nodup_finRange _).filter _
  adj_sum_len := by
    classical
    have hcount : ∀ x : Fin G.n,
        ((List.finRange (reducedEdgeList G T).length).filter fun i =>
          decide (G.u (reducedOrigEdge G T i) = x ∨ G.v (reducedOrigEdge G T i) = x)).length =
        ∑ i : Fin (reducedEdgeList G T).length,
          if G.u (reducedOrigEdge G T i) = x ∨ G.v (reducedOrigEdge G T i) = x then 1 else 0 := by
      intro x
      have hcard : ((List.finRange (reducedEdgeList G T).length).filter fun i =>
          decide (G.u (reducedOrigEdge G T i) = x ∨ G.v (reducedOrigEdge G T i) = x)).length =
          (Finset.univ.filter fun i : Fin (reducedEdgeList G T).length =>
            G.u (reducedOrigEdge G T i) = x ∨ G.v (reducedOrigEdge G T i) = x).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext i; simp
      rw [hcard, Finset.card_filter]
    simp_rw [hcount]
    rw [Finset.sum_comm]
    calc ∑ i : Fin (reducedEdgeList G T).length, ∑ x : Fin G.n,
            (if G.u (reducedOrigEdge G T i) = x ∨ G.v (reducedOrigEdge G T i) = x then 1 else 0)
        ≤ ∑ _i : Fin (reducedEdgeList G T).length, 2 := by
          apply Finset.sum_le_sum; intro i _
          calc ∑ x : Fin G.n,
                (if G.u (reducedOrigEdge G T i) = x ∨ G.v (reducedOrigEdge G T i) = x then 1 else 0)
              ≤ ∑ x : Fin G.n, ((if G.u (reducedOrigEdge G T i) = x then 1 else 0) +
                  (if G.v (reducedOrigEdge G T i) = x then 1 else 0)) := by
                apply Finset.sum_le_sum; intro x _; split_ifs <;> omega
            _ = 2 := by
                rw [Finset.sum_add_distrib]
                simp [Finset.sum_ite_eq, Finset.mem_univ]
      _ = 2 * (reducedEdgeList G T).length := by simp [mul_comm]

/-- The reduced positive connected graph omitting all edges with `G.w e > D_T T (u e) (v e)`. -/
noncomputable def reducedGraph : PosGraph where
  toMultigraph := reducedMultigraph G T
  n_pos := G.n_pos
  w_pos := fun i => G.w_pos (reducedOrigEdge G T i)
  connected := by
    intro x y
    have hlift : ∀ {a b : Fin G.n} (p : G.toMultigraph.Walk a b),
        WalkUsesOnly T.edges p → (reducedMultigraph G T).Reachable a b := by
      intro a b p hp
      induction p with
      | nil z => exact (reducedMultigraph G T).reachable_refl z
      | cons e hstep rest ih =>
        rename_i a₀ b₀ c₀
        obtain ⟨heT, hrest⟩ := hp
        obtain ⟨q⟩ := ih hrest
        have hmem := tree_edge_mem_reducedEdgeList G T heT
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
        have hst' : (reducedMultigraph G T).EdgeStep a₀ b₀ ⟨idx, hidx⟩ := by
          unfold Multigraph.EdgeStep at hstep ⊢
          change (G.u (reducedEdgeList G T)[idx] = a₀ ∧ G.v (reducedEdgeList G T)[idx] = b₀) ∨
            (G.u (reducedEdgeList G T)[idx] = b₀ ∧ G.v (reducedEdgeList G T)[idx] = a₀)
          rw [heq]; exact hstep
        exact ⟨Multigraph.Walk.cons ⟨idx, hidx⟩ hst' q⟩
    exact hlift (treePath T x y) (treePath_usesOnly T x y)

@[simp] theorem reducedGraph_n : (reducedGraph G T).n = G.n := rfl
@[simp] theorem reducedGraph_m : (reducedGraph G T).m = (reducedEdgeList G T).length := rfl

theorem reducedGraph_w_le_D_T (i : Fin (reducedGraph G T).m) :
    (reducedGraph G T).w i ≤ D_T T ((reducedGraph G T).u i) ((reducedGraph G T).v i) := by
  have hmem : reducedOrigEdge G T i ∈ reducedEdgeList G T := List.getElem_mem i.isLt
  exact (mem_reducedEdgeList_iff G T _).mp hmem

/-- Because all edge weights are strictly positive and `D_T T x x = 0`, the reduced graph
contains no self-loops. -/
theorem reducedGraph_no_selfLoop (i : Fin (reducedGraph G T).m) :
    (reducedGraph G T).u i ≠ (reducedGraph G T).v i := by
  intro heq
  have hle : G.w (reducedOrigEdge G T i) ≤
      D_T T (G.u (reducedOrigEdge G T i)) (G.v (reducedOrigEdge G T i)) :=
    reducedGraph_w_le_D_T G T i
  have hpos := G.w_pos (reducedOrigEdge G T i)
  have heq' : G.u (reducedOrigEdge G T i) = G.v (reducedOrigEdge G T i) := heq
  rw [heq', D_T_self] at hle
  linarith

/-- Embed a reduced-graph walk into the original graph `G` with the exact same length. -/
noncomputable def reducedWalkToOrig :
    ∀ {x y : Fin (reducedGraph G T).n}, (reducedGraph G T).toMultigraph.Walk x y →
      G.toMultigraph.Walk (x : Fin G.n) (y : Fin G.n)
  | _, _, .nil x => @Multigraph.Walk.nil G.toMultigraph x
  | _, _, .cons i hstep rest =>
    Multigraph.Walk.cons (reducedOrigEdge G T i) hstep (reducedWalkToOrig rest)

theorem reducedWalkToOrig_len :
    ∀ {x y : Fin (reducedGraph G T).n} (p : (reducedGraph G T).toMultigraph.Walk x y),
      (reducedWalkToOrig G T p).len = p.len
  | _, _, .nil _ => rfl
  | _, _, .cons i _ rest => by
    change G.w (reducedOrigEdge G T i) + (reducedWalkToOrig G T rest).len =
      (reducedGraph G T).w i + rest.len
    rw [reducedWalkToOrig_len rest]
    rfl

theorem reducedWalkToOrig_maxEdge :
    ∀ {x y : Fin (reducedGraph G T).n} (p : (reducedGraph G T).toMultigraph.Walk x y),
      (reducedWalkToOrig G T p).maxEdge = p.maxEdge
  | _, _, .nil _ => rfl
  | _, _, .cons i _ rest => by
    change max (G.w (reducedOrigEdge G T i)) (reducedWalkToOrig G T rest).maxEdge =
      max ((reducedGraph G T).w i) rest.maxEdge
    rw [reducedWalkToOrig_maxEdge rest]
    rfl

/-- Lift a `T`-walk in `G` to a walk of identical length and bottleneck in `reducedGraph G T`. -/
noncomputable def liftTreeWalk :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y),
      WalkUsesOnly T.edges p → (reducedGraph G T).toMultigraph.Walk x y
  | _, _, .nil x, _ => @Multigraph.Walk.nil (reducedGraph G T).toMultigraph x
  | _, _, .cons e hstep rest, hp =>
    let hmem := tree_edge_mem_reducedEdgeList G T hp.1
    let idx : Fin (reducedGraph G T).m :=
      ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩
    have heq : reducedOrigEdge G T idx = e := (List.getElem_of_mem hmem).choose_spec.choose_spec
    have hstep' : (reducedGraph G T).toMultigraph.EdgeStep _ _ idx := by
      change (G.u (reducedOrigEdge G T idx) = _ ∧ G.v (reducedOrigEdge G T idx) = _) ∨
        (G.u (reducedOrigEdge G T idx) = _ ∧ G.v (reducedOrigEdge G T idx) = _)
      rw [heq]; exact hstep
    @Multigraph.Walk.cons (reducedGraph G T).toMultigraph _ _ _ idx hstep'
      (liftTreeWalk rest hp.2)

theorem liftTreeWalk_len :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y) (hp : WalkUsesOnly T.edges p),
      (liftTreeWalk G T p hp).len = p.len
  | _, _, .nil _, _ => rfl
  | _, _, .cons e hstep rest, hp => by
    have hmem := tree_edge_mem_reducedEdgeList G T hp.1
    have heq : reducedOrigEdge G T
        ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩ = e :=
      (List.getElem_of_mem hmem).choose_spec.choose_spec
    change G.w (reducedOrigEdge G T
        ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩) +
        (liftTreeWalk G T rest hp.2).len = G.w e + rest.len
    rw [heq, liftTreeWalk_len rest hp.2]

/-- Replace every deleted edge of a walk in `G` with its tree path in `reducedGraph G T`,
never increasing total walk length. -/
noncomputable def walkToReduced :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y),
      { q : (reducedGraph G T).toMultigraph.Walk x y // q.len ≤ p.len }
  | _, _, .nil x => ⟨@Multigraph.Walk.nil (reducedGraph G T).toMultigraph x, le_refl 0⟩
  | x, z, @Multigraph.Walk.cons _ _ y _ e hstep rest => by
    classical
    obtain ⟨q, hq⟩ := walkToReduced rest
    by_cases hkeep : G.w e ≤ D_T T (G.u e) (G.v e)
    · have hmem : e ∈ reducedEdgeList G T := (mem_reducedEdgeList_iff G T e).mpr hkeep
      let idx : Fin (reducedGraph G T).m :=
        ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩
      have heq : reducedOrigEdge G T idx = e := (List.getElem_of_mem hmem).choose_spec.choose_spec
      have hstep' : (reducedGraph G T).toMultigraph.EdgeStep x y idx := by
        change (G.u (reducedOrigEdge G T idx) = x ∧ G.v (reducedOrigEdge G T idx) = y) ∨
          (G.u (reducedOrigEdge G T idx) = y ∧ G.v (reducedOrigEdge G T idx) = x)
        rw [heq]; exact hstep
      refine ⟨@Multigraph.Walk.cons (reducedGraph G T).toMultigraph x y z idx hstep' q, ?_⟩
      change (reducedGraph G T).w idx + q.len ≤ G.w e + rest.len
      have hwi : (reducedGraph G T).w idx = G.w e := by
        change G.w (reducedOrigEdge G T idx) = G.w e; rw [heq]
      linarith
    · push Not at hkeep
      let tp : (reducedGraph G T).toMultigraph.Walk x y :=
        liftTreeWalk G T (treePath T x y) (treePath_usesOnly T x y)
      refine ⟨@Multigraph.Walk.append (reducedGraph G T).toMultigraph x y z tp q, ?_⟩
      rw [@Multigraph.Walk.len_append (reducedGraph G T).toMultigraph x y z tp q]
      have htpl : tp.len = (treePath T x y).len := liftTreeWalk_len G T _ _
      rw [htpl]
      have hDT : (treePath T x y).len = D_T T (G.u e) (G.v e) := by
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact D_T_comm T (G.v e) (G.u e)
      simp only [Multigraph.Walk.len]
      linarith

/-- Deleting strictly tree-dominated non-tree edges preserves exact shortest-path distances. -/
theorem reducedGraph_dist_eq (x y : Fin G.n) :
    (reducedGraph G T).toMultigraph.dist x y = G.toMultigraph.dist x y := by
  obtain ⟨dR, hdR, _, ⟨pR, hpR⟩, hminR⟩ :=
    (reducedGraph G T).toMultigraph.dist_eq_coe_of_reachable ((reducedGraph G T).connected x y)
  obtain ⟨dG, hdG, _, ⟨pG, hpG⟩, hminG⟩ :=
    G.toMultigraph.dist_eq_coe_of_reachable (G.connected x y)
  rw [hdR, hdG]; congr 1
  have h1 : dG ≤ dR := by
    calc dG ≤ (reducedWalkToOrig G T pR).len := hminG _
      _ = pR.len := reducedWalkToOrig_len G T pR
      _ = dR := hpR
  have h2 : dR ≤ dG := by
    obtain ⟨qR, hqR⟩ := walkToReduced G T pG
    calc dR ≤ qR.len := hminR qR
      _ ≤ pG.len := hqR
      _ = dG := hpG
  linarith

/-- Lift `T` to a `SpanningTree` of `reducedGraph G T`. -/
noncomputable def reducedSpanningTree : SpanningTree (reducedGraph G T).toMultigraph := by
  classical
  let E' : Finset (Fin (reducedGraph G T).m) :=
    Finset.univ.filter fun i => reducedOrigEdge G T i ∈ T.edges
  have hconn : ∀ x y : Fin G.n, ReachableIn (reducedGraph G T).toMultigraph E' x y := by
    intro x y
    refine ⟨liftTreeWalk G T (treePath T x y) (treePath_usesOnly T x y), ?_⟩
    have haux : ∀ {a b : Fin G.n} (p : G.toMultigraph.Walk a b) (hp : WalkUsesOnly T.edges p),
        WalkUsesOnly E' (liftTreeWalk G T p hp) := by
      intro a b p hp
      induction p with
      | nil _ => exact trivial
      | cons e hstep rest ih =>
        have hmem := tree_edge_mem_reducedEdgeList G T hp.1
        have heq : reducedOrigEdge G T
            ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩ = e :=
          (List.getElem_of_mem hmem).choose_spec.choose_spec
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hp.1⟩, ih hp.2⟩
    exact haux (treePath T x y) (treePath_usesOnly T x y)
  have hcard : E'.card = T.edges.card := by
    let f : Fin (reducedGraph G T).m → Fin G.m := reducedOrigEdge G T
    have hfinj : Function.Injective f := reducedOrigEdge_inj G T
    have himg : E'.image f = T.edges := by
      ext e
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · intro he
        have hmem := tree_edge_mem_reducedEdgeList G T he
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
        have heq' : reducedOrigEdge G T ⟨idx, hidx⟩ = e := heq
        exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq'.symm ▸ he⟩, heq'⟩
    rw [← himg, Finset.card_image_of_injective _ hfinj]
  exact SpanningTree.ofConnectedCard E' G.n_pos hconn (by rw [hcard]; exact T.card_edges G.n_pos)

theorem reducedSpanningTree_isMST (hmst : T.IsMST) :
    (reducedSpanningTree G T).IsMST := by
  classical
  intro T'
  let f : Fin (reducedGraph G T).m → Fin G.m := reducedOrigEdge G T
  have hfinj : Function.Injective f := reducedOrigEdge_inj G T
  let E_G : Finset (Fin G.m) := T'.edges.image f
  have hconnG : ∀ x y : Fin G.n, ReachableIn G.toMultigraph E_G x y := by
    intro x y
    obtain ⟨p, hp⟩ := T'.connected x y
    refine ⟨reducedWalkToOrig G T p, ?_⟩
    have haux : ∀ {a b : Fin (reducedGraph G T).n} (q : (reducedGraph G T).toMultigraph.Walk a b),
        WalkUsesOnly T'.edges q → WalkUsesOnly E_G (reducedWalkToOrig G T q) := by
      intro a b q hq
      induction q with
      | nil _ => exact trivial
      | cons i hstep rest ih =>
        exact ⟨Finset.mem_image_of_mem f hq.1, ih hq.2⟩
    exact haux p hp
  have hcardG : E_G.card + 1 = G.n := by
    dsimp only [E_G]
    rw [Finset.card_image_of_injective _ hfinj]
    exact T'.card_edges G.n_pos
  let TG : SpanningTree G.toMultigraph := SpanningTree.ofConnectedCard E_G G.n_pos hconnG hcardG
  have hle := hmst TG
  have hw1 : (reducedSpanningTree G T).totalWeight = T.totalWeight := by
    unfold SpanningTree.totalWeight
    have himg : (reducedSpanningTree G T).edges.image f = T.edges := by
      ext e
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        change i ∈ Finset.univ.filter (fun j : Fin (reducedGraph G T).m => reducedOrigEdge G T j ∈ T.edges) at hi
        exact (Finset.mem_filter.mp hi).2
      · intro he
        have hmem := tree_edge_mem_reducedEdgeList G T he
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
        have heq' : reducedOrigEdge G T ⟨idx, hidx⟩ = e := heq
        refine ⟨⟨idx, hidx⟩, ?_, heq'⟩
        change (⟨idx, hidx⟩ : Fin (reducedGraph G T).m) ∈
          Finset.univ.filter (fun j : Fin (reducedGraph G T).m => reducedOrigEdge G T j ∈ T.edges)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq'.symm ▸ he⟩
    rw [← himg, Finset.sum_image (fun a _ b _ h => hfinj h)]
    rfl
  have hw2 : TG.totalWeight = T'.totalWeight := by
    unfold SpanningTree.totalWeight
    change (∑ e ∈ T'.edges.image f, G.w e) = ∑ i ∈ T'.edges, (reducedGraph G T).w i
    rw [Finset.sum_image (fun a _ b _ h => hfinj h)]
    rfl
  linarith

private theorem reducedWalkToOrig_treePath (x y : Fin (reducedGraph G T).n) :
    reducedWalkToOrig G T (treePath (reducedSpanningTree G T) x y) = treePath T x y := by
  classical
  apply treePath_unique T
  · have hsup : ∀ {a b : Fin (reducedGraph G T).n} (p : (reducedGraph G T).toMultigraph.Walk a b),
        (reducedWalkToOrig G T p).support = p.support := by
      intro a b p; induction p with
      | nil _ => rfl
      | cons _ _ r ih => simp [reducedWalkToOrig, Multigraph.Walk.support, ih]
    rw [hsup (treePath (reducedSpanningTree G T) x y)]
    exact treePath_nodup (reducedSpanningTree G T) x y
  · have hu : ∀ {a b : Fin (reducedGraph G T).n} (p : (reducedGraph G T).toMultigraph.Walk a b),
        WalkUsesOnly (reducedSpanningTree G T).edges p →
        WalkUsesOnly T.edges (reducedWalkToOrig G T p) := by
      intro a b p hp
      induction p with
      | nil _ => exact trivial
      | cons i hstep rest ih =>
        have hi : reducedOrigEdge G T i ∈ T.edges := by
          have h1 := hp.1
          change i ∈ Finset.univ.filter (fun j : Fin (reducedGraph G T).m => reducedOrigEdge G T j ∈ T.edges) at h1
          exact (Finset.mem_filter.mp h1).2
        exact ⟨hi, ih hp.2⟩
    exact hu (treePath (reducedSpanningTree G T) x y) (treePath_usesOnly (reducedSpanningTree G T) x y)

theorem reducedSpanningTree_D_T (x y : Fin G.n) :
    D_T (reducedSpanningTree G T) x y = D_T T x y := by
  unfold D_T
  have hp := reducedWalkToOrig_treePath G T x y
  rw [← hp]
  exact (reducedWalkToOrig_len G T (treePath (reducedSpanningTree G T) x y)).symm

theorem reducedSpanningTree_b_T (x y : Fin G.n) :
    b_T (reducedSpanningTree G T) x y = b_T T x y := by
  unfold b_T
  have hp := reducedWalkToOrig_treePath G T x y
  rw [← hp]
  exact (reducedWalkToOrig_maxEdge G T (treePath (reducedSpanningTree G T) x y)).symm

end ReducedGraph

/-! ## Section 4: Postorder `b`-Marking and Steiner Branch Closure -/

section MarkingAndSteiner

variable (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)

/-- Raw postorder `b`-marks in `T` rooted at `G.defaultRoot`. -/
noncomputable def rawMarks : Finset (Fin G.n) := by
  classical
  exact Finset.univ.filter fun v => (rootedOfTree T G.defaultRoot).isPostMark b v = true

/-- Initial nonempty separator set `A₀`: `rawMarks` if nonempty, otherwise `{G.defaultRoot}`. -/
noncomputable def markSetA0 : Finset (Fin G.n) := by
  classical
  exact if (rawMarks G T b).Nonempty then rawMarks G T b else {G.defaultRoot}

theorem markSetA0_nonempty : (markSetA0 G T b).Nonempty := by
  classical
  unfold markSetA0
  split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty _

theorem rawMarks_card_le (hb : 1 ≤ b) : (rawMarks G T b).card ≤ G.n / b := by
  classical
  let F := rootedOfTree T G.defaultRoot
  have hacc := F.postMarkCount_accounting b G.defaultRoot
  have hall : F.descSet G.defaultRoot = Finset.univ := by
    ext x
    simp only [RootedTree.descSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact rootedOfTree_isAncestor_root T G.defaultRoot x
  have hsub : F.subtreeSize G.defaultRoot = G.n := by
    rw [F.subtreeSize_eq_card_descSet, hall, Finset.card_univ, Fintype.card_fin]
  rw [hsub] at hacc
  have hcard := F.postMarkCount_eq_card_filter b G.defaultRoot
  rw [hall] at hcard
  have hmul : (rawMarks G T b).card * b ≤ G.n := by
    change (Finset.univ.filter fun v => F.isPostMark b v = true).card * b ≤ G.n
    rw [← hcard, mul_comm]; omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul

theorem markSetA0_card_le (hb : 1 ≤ b) : (markSetA0 G T b).card ≤ 1 + G.n / b := by
  classical
  unfold markSetA0
  split_ifs with h
  · have := rawMarks_card_le G T b hb; omega
  · simp

/-- Unmarked descendants of `u` in `F = rootedOfTree T root`: all descendants `x` of `u`
such that no vertex on the ancestor chain from `u` to `x` (inclusive) is in `rawMarks`. -/
noncomputable def unmarkedDesc (u : Fin G.n) : Finset (Fin G.n) := by
  classical
  let F := rootedOfTree T G.defaultRoot
  exact Finset.univ.filter fun x =>
    F.IsAncestor u x ∧ ∀ z, F.IsAncestor u z → F.IsAncestor z x → F.isPostMark b z = false

theorem card_unmarkedDesc_eq_resReturn (u : Fin G.n) :
    (unmarkedDesc G T b u).card = (rootedOfTree T G.defaultRoot).resReturn b u := by
  classical
  let F := rootedOfTree T G.defaultRoot
  have hrec : ∀ k (v : Fin G.n), G.n - F.depth v = k →
      (unmarkedDesc G T b v).card = F.resReturn b v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hkv
      by_cases hm : F.isPostMark b v = true
      · have hemp : unmarkedDesc G T b v = ∅ := by
          ext x
          simp only [unmarkedDesc, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro hvx hall
          have hv := hall v (F.isAncestor_refl v) hvx
          rw [hm] at hv; exact Bool.noConfusion hv
        rw [hemp, Finset.card_empty]
        unfold RootedTree.resReturn
        have hge : b ≤ F.resSum b v := by
          unfold RootedTree.isPostMark at hm; exact of_decide_eq_true hm
        simp [hge]
      · have hmF : F.isPostMark b v = false := Bool.eq_false_iff.mpr hm
        have hlt : ¬ b ≤ F.resSum b v := by
          intro hge
          have : F.isPostMark b v = true := decide_eq_true hge
          rw [hmF] at this; exact Bool.noConfusion this
        have hpart : unmarkedDesc G T b v =
            insert v ((F.children v).toFinset.biUnion (unmarkedDesc G T b)) := by
          ext x
          simp only [unmarkedDesc, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, RootedTree.mem_children_iff]
          constructor
          · rintro ⟨hvx, hall⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · right
              have hlt_d : F.depth v < F.depth x := by
                rcases lt_or_eq_of_le hvx.1 with h | h
                · exact h
                · exfalso; apply hxv
                  exact (F.isAncestor_of_eq_depth hvx (F.isAncestor_refl x) h).symm
              let c := F.ancestorAt x (F.depth v + 1)
              have hcx : F.IsAncestor c x := F.isAncestor_ancestorAt (by omega)
              have hcd : F.depth c = F.depth v + 1 := F.depth_ancestorAt (by omega)
              have hpc : F.parent c = some v := by
                cases hp : F.parent c with
                | none => have := F.depth_root c hp; omega
                | some p =>
                  have hpd := F.depth_parent c p hp
                  have hpx := F.isAncestor_trans (F.isAncestor_parent hp) hcx
                  have hpeq := F.isAncestor_of_eq_depth hpx hvx (by omega)
                  rw [hpeq]
              refine ⟨c, hpc, hcx, fun z hcz hzx => hall z (F.isAncestor_trans (F.isAncestor_parent hpc) hcz) hzx⟩
          · rintro (rfl | ⟨c, hpc, hcx, hall⟩)
            · refine ⟨F.isAncestor_refl x, fun z hvz hzv => ?_⟩
              rw [F.isAncestor_antisymm hzv hvz]; exact hmF
            · refine ⟨F.isAncestor_trans (F.isAncestor_parent hpc) hcx, fun z hvz hzx => ?_⟩
              by_cases hzv : z = v
              · rw [hzv]; exact hmF
              · have hlt_d : F.depth v < F.depth z := by
                  rcases lt_or_eq_of_le hvz.1 with h | h
                  · exact h
                  · exfalso; apply hzv
                    exact (F.isAncestor_of_eq_depth hvz (F.isAncestor_refl z) h).symm
                have hcd : F.depth c = F.depth v + 1 := F.depth_parent c v hpc
                have hcz : F.IsAncestor c z := by
                  have h1 := F.isAncestor_ancestorAt (v := z) (d := F.depth c) (by omega)
                  have h2 := F.isAncestor_trans h1 hzx
                  have h3 := F.depth_ancestorAt (v := z) (d := F.depth c) (by omega)
                  have heq := F.isAncestor_of_eq_depth h2 hcx h3
                  rwa [heq] at h1
                exact hall z hcz hzx
        have hv_not : v ∉ (F.children v).toFinset.biUnion (unmarkedDesc G T b) := by
          simp only [Finset.mem_biUnion, List.mem_toFinset, RootedTree.mem_children_iff, unmarkedDesc,
            Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
          intro c hpc hcv _
          have := F.depth_parent c v hpc; have := hcv.1
          change F.depth c ≤ F.depth v at this; omega
        have hdisj : Set.PairwiseDisjoint ((F.children v).toFinset : Set (Fin G.n))
            (unmarkedDesc G T b) := by
          intro c₁ hc₁ c₂ hc₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_coe, List.mem_toFinset, RootedTree.mem_children_iff] at hc₁ hc₂
          simp only [unmarkedDesc, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          have hd1 := F.depth_parent c₁ v hc₁
          have hd2 := F.depth_parent c₂ v hc₂
          exact hne (F.isAncestor_of_eq_depth hx₁.1 hx₂.1 (by omega))
        rw [hpart, Finset.card_insert_of_notMem hv_not, Finset.card_biUnion hdisj]
        unfold RootedTree.resReturn
        rw [if_neg hlt, RootedTree.resSum_eq]
        have hsum : (∑ c ∈ (F.children v).toFinset, (unmarkedDesc G T b c).card) =
            ((F.children v).map (F.resReturn b)).sum := by
          have hnodup := F.children_nodup v
          have hmap_sum : ∀ (l : List (Fin G.n)), l.Nodup →
              (∀ c ∈ l, (unmarkedDesc G T b c).card = F.resReturn b c) →
              ∑ c ∈ l.toFinset, (unmarkedDesc G T b c).card = (l.map (F.resReturn b)).sum := by
            intro l
            induction l with
            | nil => intro _ _; simp
            | cons a rest ihl =>
              intro hnd heq
              rw [List.nodup_cons] at hnd
              have hnot : a ∉ rest.toFinset := by simpa using hnd.1
              simp only [List.toFinset_cons, Finset.sum_insert hnot, List.map_cons, List.sum_cons]
              rw [heq a List.mem_cons_self, ihl hnd.2 (fun c hc => heq c (List.mem_cons_of_mem _ hc))]
          exact hmap_sum (F.children v) hnodup fun c hc =>
            ih (G.n - F.depth c) (hkv ▸ F.child_depth_lt hc) c rfl
        rw [hsum]; omega
  exact hrec _ u rfl

theorem card_unmarkedDesc_lt (hb : 1 ≤ b) (u : Fin G.n) : (unmarkedDesc G T b u).card < b := by
  rw [card_unmarkedDesc_eq_resReturn]
  unfold RootedTree.resReturn
  split_ifs with h <;> omega

/-- Minimal Steiner subtree spanning `A₀`: vertices lying on `treePath T a₁ a₂` for some `a₁, a₂ ∈ A₀`. -/
noncomputable def steinerSet : Finset (Fin G.n) := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ a₁ ∈ markSetA0 G T b, ∃ a₂ ∈ markSetA0 G T b, v ∈ (treePath T a₁ a₂).support

theorem markSetA0_subset_steinerSet : markSetA0 G T b ⊆ steinerSet G T b := by
  classical
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, a, ha, a, ha, (treePath T a a).head_mem_support⟩

/-- Tree neighbors of `v` that lie in `steinerSet G T b`. -/
noncomputable def steinerNeighbors (v : Fin G.n) : Finset (Fin G.n) := by
  classical
  exact Finset.univ.filter fun u =>
    u ∈ steinerSet G T b ∧ ∃ e ∈ T.edges, G.toMultigraph.EdgeStep v u e

/-- Steiner branch closure `A`: `A₀` together with all vertices of degree `≥ 3` in the
minimal Steiner subtree spanning `A₀`. -/
noncomputable def pivotSetA : Finset (Fin G.n) := by
  classical
  exact markSetA0 G T b ∪
    (Finset.univ.filter fun v => v ∈ steinerSet G T b ∧ 3 ≤ (steinerNeighbors G T b v).card)

theorem markSetA0_subset_pivotSetA : markSetA0 G T b ⊆ pivotSetA G T b := by
  classical
  exact Finset.subset_union_left

theorem pivotSetA_subset_steinerSet : pivotSetA G T b ⊆ steinerSet G T b := by
  classical
  intro v hv
  rcases Finset.mem_union.mp hv with h0 | hb'
  · exact markSetA0_subset_steinerSet G T b h0
  · exact (Finset.mem_filter.mp hb').2.1

theorem pivotSetA_nonempty : (pivotSetA G T b).Nonempty :=
  (markSetA0_nonempty G T b).mono (markSetA0_subset_pivotSetA G T b)

/-- `steinerSet` is tree-convex: any tree path between two vertices of `steinerSet` stays inside `steinerSet`. -/
theorem steinerSet_convex {x y : Fin G.n}
    (hx : x ∈ steinerSet G T b) (hy : y ∈ steinerSet G T b) :
    ∀ z ∈ (treePath T x y).support, z ∈ steinerSet G T b := by
  classical
  obtain ⟨a₁, ha₁, a₂, ha₂, hx12⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨b₁, hb₁, b₂, hb₂, hy12⟩ := (Finset.mem_filter.mp hy).2
  intro z hz
  -- `z` lies on `treePath T x y`; by routing `x → a₁ → b₁ → y`, etc., `z` lies on one of
  -- `treePath T a₁ a₂`, `treePath T b₁ b₂`, `treePath T a₁ b₁`.
  have h1 := treePath_mem_support_of_append T x a₁ y z hz
  rcases h1 with hxa₁ | ha₁y
  · -- `z ∈ treePath T x a₁ ⊆ treePath T a₁ a₂`!
    have hsp := treePath_split T hx12
    have hzx : z ∈ (treePath T a₁ x).support := by
      rw [← treePath_reverse T x a₁, walk_support_reverse_mem]; exact hxa₁
    have hz12 : z ∈ (treePath T a₁ a₂).support := by
      rw [← hsp, walk_support_append_mem]; exact Or.inl hzx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, a₁, ha₁, a₂, ha₂, hz12⟩
  · have h2 := treePath_mem_support_of_append T a₁ b₁ y z ha₁y
    rcases h2 with ha₁b₁ | hb₁y
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, a₁, ha₁, b₁, hb₁, ha₁b₁⟩
    · have hsp := treePath_split T hy12
      have hz12 : z ∈ (treePath T b₁ b₂).support := by
        rw [← hsp, walk_support_append_mem]; exact Or.inl hb₁y
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, b₁, hb₁, b₂, hb₂, hz12⟩

/-- Every vertex in `steinerSet \ A₀` has Steiner degree at least `2`. -/
theorem steinerNeighbors_card_ge_two {v : Fin G.n}
    (hvS : v ∈ steinerSet G T b) (hv0 : v ∉ markSetA0 G T b) :
    2 ≤ (steinerNeighbors G T b v).card := by
  classical
  obtain ⟨a₁, ha₁, a₂, ha₂, hv12⟩ := (Finset.mem_filter.mp hvS).2
  have hv_ne1 : v ≠ a₁ := fun h => hv0 (h ▸ ha₁)
  have hv_ne2 : v ≠ a₂ := fun h => hv0 (h ▸ ha₂)
  have hsp := treePath_split T hv12
  -- First edge from `v` toward `a₁` and first edge from `v` toward `a₂`:
  cases hp1 : treePath T v a₁ with
  | nil _ => exact absurd rfl hv_ne1
  | cons e₁ hstep₁ r₁ =>
    rename_i u₁
    cases hp2 : treePath T v a₂ with
    | nil _ => exact absurd rfl hv_ne2
    | cons e₂ hstep₂ r₂ =>
      rename_i u₂
      have hu₁S : u₁ ∈ steinerSet G T b := by
        have hm1 : u₁ ∈ (treePath T v a₁).support := by
          rw [hp1]; exact List.mem_cons_of_mem _ r₁.head_mem_support
        have hm2 : u₁ ∈ (treePath T a₁ v).support := by
          rw [← treePath_reverse T v a₁, walk_support_reverse_mem]; exact hm1
        have hm3 : u₁ ∈ (treePath T a₁ a₂).support := by
          rw [← hsp, walk_support_append_mem]; exact Or.inl hm2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁, ha₁, a₂, ha₂, hm3⟩
      have hu₂S : u₂ ∈ steinerSet G T b := by
        have hm1 : u₂ ∈ (treePath T v a₂).support := by
          rw [hp2]; exact List.mem_cons_of_mem _ r₂.head_mem_support
        have hm3 : u₂ ∈ (treePath T a₁ a₂).support := by
          rw [← hsp, walk_support_append_mem]; exact Or.inr hm1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁, ha₁, a₂, ha₂, hm3⟩
      have he₁T : e₁ ∈ T.edges := by
        have := treePath_usesOnly T v a₁; rw [hp1] at this; exact this.1
      have he₂T : e₂ ∈ T.edges := by
        have := treePath_usesOnly T v a₂; rw [hp2] at this; exact this.1
      have hu_ne : u₁ ≠ u₂ := by
        intro heq
        subst heq
        -- `u₁` lies on both `treePath T a₁ v` (before `v`) and `treePath T v a₂` (after `v`),
        -- contradicting `(treePath T a₁ a₂).support.Nodup`!
        have hnd := treePath_nodup T a₁ a₂
        rw [← hsp] at hnd
        have hu1_in : u₁ ∈ (treePath T a₁ v).support := by
          rw [← treePath_reverse T v a₁, walk_support_reverse_mem, hp1]
          exact List.mem_cons_of_mem _ r₁.head_mem_support
        have hu1_ne_v : u₁ ≠ v := by
          have := treePath_nodup T v a₁; rw [hp1] at this
          exact fun h => (List.nodup_cons.mp this).1 (h ▸ r₁.head_mem_support)
        -- Split `treePath T a₁ v` at `u₁`? Even simpler: `u₁` is in `r₂` tail of `treePath T v a₂`,
        -- while `u₁` is in the prefix `treePath T a₁ v` before `v`, so `u₁` appears twice in `((treePath T a₁ v).append (treePath T v a₂)).support`!
        have hdup : ∀ {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z) (w : Fin G.n),
            (p.append q).support.Nodup → w ∈ p.support → w ∈ q.support → w = y := by
          intro x y z p q w hnpq hwp hwq
          induction p with
          | nil _ =>
            simp only [Multigraph.Walk.support, List.mem_singleton] at hwp; exact hwp
          | cons _ _ rest ih =>
            simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnpq
            simp only [Multigraph.Walk.support, List.mem_cons] at hwp
            rcases hwp with rfl | hwr
            · exfalso; exact hnpq.1 ((walk_support_append_mem rest q w).mpr (Or.inr hwq))
            · exact ih q hnpq.2 hwr hwq
        have h2in : u₁ ∈ (treePath T v a₂).support := by
          rw [hp2]; exact List.mem_cons_of_mem _ r₂.head_mem_support
        exact hu1_ne_v (hdup (treePath T a₁ v) (treePath T v a₂) u₁ hnd hu1_in h2in)
      have hsub : ({u₁, u₂} : Finset (Fin G.n)) ⊆ steinerNeighbors G T b v := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁S, e₁, he₁T, hstep₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂S, e₂, he₂T, hstep₂⟩
      calc 2 = ({u₁, u₂} : Finset (Fin G.n)).card := (Finset.card_pair hu_ne).symm
        _ ≤ (steinerNeighbors G T b v).card := Finset.card_le_card hsub

/-- Size bound for the Steiner branch closure: `|A| ≤ 2 * |A₀| ≤ 2 * (1 + N / b)`. -/
theorem pivotSetA_card_le_double_A0 :
    (pivotSetA G T b).card ≤ 2 * (markSetA0 G T b).card := by
  classical
  let S := steinerSet G T b
  let B := Finset.univ.filter fun v => v ∈ S ∧ 3 ≤ (steinerNeighbors G T b v).card
  -- Handshaking on the subtree `S` of `T`:
  -- Let `E_S` be the edges of `T` with both endpoints in `S`.
  let E_S := T.edges.filter fun e => G.u e ∈ S ∧ G.v e ∈ S
  -- First, `E_S.card + 1 ≤ S.card` (since `E_S ⊆ T.edges` is acyclic, every edge has distinct endpoints in `S`).
  -- Specifically, every `v ∈ S` has `(steinerNeighbors v).card = (E_S incident to v).card`,
  -- and `∑_{v ∈ S} (steinerNeighbors v).card = 2 * E_S.card`!
  have hsum_deg : ∑ v ∈ S, (steinerNeighbors G T b v).card = 2 * E_S.card := by
    -- Count ordered pairs `(v, e)` with `v ∈ S`, `e ∈ E_S`, and `v` an endpoint of `e`.
    have hbij : ∀ v ∈ S, (steinerNeighbors G T b v).card =
        (E_S.filter fun e => G.u e = v ∨ G.v e = v).card := by
      intro v hvS
      -- Every neighbor `u ∈ steinerNeighbors v` is joined to `v` by a UNIQUE edge `e ∈ T.edges`!
      refine Finset.card_bij (fun u hu => by
          have h := (Finset.mem_filter.mp hu).2.2
          exact h.choose) ?_ ?_ ?_
      · intro u hu
        have huS : u ∈ S := (Finset.mem_filter.mp hu).2.1
        have ⟨heT, hstep⟩ := (Finset.mem_filter.mp hu).2.2.choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heT, ?_⟩, ?_⟩
        · rcases hstep with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
          · exact ⟨hu_eq.symm ▸ hvS, hv_eq.symm ▸ huS⟩
          · exact ⟨hu_eq.symm ▸ huS, hv_eq.symm ▸ hvS⟩
        · rcases hstep with ⟨hu_eq, _⟩ | ⟨_, hv_eq⟩
          · exact Or.inl hu_eq
          · exact Or.inr hv_eq
      · intro u₁ hu₁ u₂ hu₂ heq
        have ⟨he1T, hstep1⟩ := (Finset.mem_filter.mp hu₁).2.2.choose_spec
        have ⟨he2T, hstep2⟩ := (Finset.mem_filter.mp hu₂).2.2.choose_spec
        dsimp only at heq
        rw [← heq] at hstep2
        have hnl := T.no_loop he1T
        rcases hstep1 with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩ <;> rcases hstep2 with ⟨h2u, h2v⟩ | ⟨h2u, h2v⟩
        · rw [← h1v, h2v]
        · exact absurd (h1u.trans h2v.symm) hnl
        · exact absurd (h2u.trans h1v.symm) hnl
        · rw [← h1u, h2u]
      · intro e he
        have ⟨heES, hinc⟩ := Finset.mem_filter.mp he
        have ⟨heT, huS, hvS'⟩ := Finset.mem_filter.mp heES
        have hoth_S : G.toMultigraph.otherEnd v e ∈ S := by
          unfold Multigraph.otherEnd; split_ifs <;> assumption
        have hstep_oth : G.toMultigraph.EdgeStep v (G.toMultigraph.otherEnd v e) e :=
          G.toMultigraph.edgeStep_otherEnd hinc
        have hu_mem : G.toMultigraph.otherEnd v e ∈ steinerNeighbors G T b v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoth_S, e, heT, hstep_oth⟩
        refine ⟨G.toMultigraph.otherEnd v e, hu_mem, ?_⟩
        have ⟨he'T, hstep'⟩ := (Finset.mem_filter.mp hu_mem).2.2.choose_spec
        -- Both `e` and `e'` are edges in `T.edges` connecting `v` and `otherEnd v e`!
        have htp1 := treePath_of_edge T heT hstep_oth
        have htp2 := treePath_of_edge T he'T hstep'
        have hel : (treePath T v (G.toMultigraph.otherEnd v e)).edgeList =
            (treePath T v (G.toMultigraph.otherEnd v e)).edgeList := rfl
        conv_lhs at hel => rw [htp2]
        conv_rhs at hel => rw [htp1]
        simp only [Multigraph.Walk.edgeList, List.cons.injEq, and_true] at hel
        exact hel
    calc ∑ v ∈ S, (steinerNeighbors G T b v).card
        = ∑ v ∈ S, (E_S.filter fun e => G.u e = v ∨ G.v e = v).card := Finset.sum_congr rfl hbij
      _ = ∑ v ∈ S, ∑ e ∈ E_S, if G.u e = v ∨ G.v e = v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ = ∑ e ∈ E_S, ∑ v ∈ S, if G.u e = v ∨ G.v e = v then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E_S, 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have ⟨heT, huS, hvS⟩ := Finset.mem_filter.mp he
          have hnl := T.no_loop heT
          have hsplit : ∀ v ∈ S, (if G.u e = v ∨ G.v e = v then (1 : ℕ) else 0) =
              (if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0) := by
            intro v _
            by_cases h1 : G.u e = v <;> by_cases h2 : G.v e = v
            · exact absurd (h1.trans h2.symm) hnl
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq, huS, hvS]
      _ = 2 * E_S.card := by simp [mul_comm]
  -- Also `E_S.card < S.card` (actually `E_S.card + 1 ≤ S.card`):
  -- Because `E_S` is a forest on `G.n` vertices, every vertex outside `S` is isolated in `E_S`,
  -- so `numComponents G E_S ≥ (G.n - S.card) + 1`, and `numComponents G E_S + E_S.card = G.n`!
  have hES_lt : E_S.card + 1 ≤ S.card := by
    have hf : IsForest G.toMultigraph E_S := fun e he hr =>
      T.acyclic e (Finset.mem_filter.mp he).1
        (reachableIn_mono (Finset.erase_subset_erase e (Finset.filter_subset _ _)) hr)
    have hfor := (isForest_iff_numComponents_add_card G.toMultigraph E_S).mp hf
    have hSne : S.Nonempty := (markSetA0_nonempty G T b).mono (markSetA0_subset_steinerSet G T b)
    obtain ⟨s₀, hs₀⟩ := hSne
    -- Map `insert s₀ (Finset.univ \ S)` injectively into `Quotient (reachableSetoid G E_S)`!
    let Q := Quotient (reachableSetoid G.toMultigraph E_S)
    let U := insert s₀ (Finset.univ \ S)
    have hinj : Set.InjOn (Quotient.mk (reachableSetoid G.toMultigraph E_S)) (U : Set (Fin G.n)) := by
      intro x hx y hy heq
      have hr : ReachableIn G.toMultigraph E_S x y := Quotient.exact heq
      by_contra hxy
      obtain ⟨p, hp⟩ := hr
      -- If `x ≠ y`, `p` has at least one edge `e ∈ E_S` incident to `x` AND an edge incident to `y`!
      have hxS : x ∈ S := by
        cases p with
        | nil _ => exact absurd rfl hxy
        | cons e hstep _ =>
          have ⟨_, huS, hvS⟩ := Finset.mem_filter.mp hp.1
          rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
      have hyS : y ∈ S := by
        have hr' : ReachableIn G.toMultigraph E_S y x := reachableIn_symm ⟨p, hp⟩
        obtain ⟨q, hq⟩ := hr'
        cases q with
        | nil _ => exact absurd rfl hxy
        | cons e hstep _ =>
          have ⟨_, huS, hvS⟩ := Finset.mem_filter.mp hq.1
          rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
      simp only [Finset.mem_coe, U, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx hy
      rcases hx with rfl | hxn
      · rcases hy with rfl | hyn
        · exact hxy rfl
        · exact hyn hyS
      · exact hxn hxS
    have hcard_le : U.card ≤ numComponents G.toMultigraph E_S := by
      unfold numComponents
      calc U.card = (U.image (Quotient.mk (reachableSetoid G.toMultigraph E_S))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card Q := Finset.card_le_univ _
    have hs₀_not : s₀ ∉ Finset.univ \ S := by simp [hs₀]
    have hUcard : U.card = 1 + (G.n - S.card) := by
      rw [Finset.card_insert_of_notMem hs₀_not, Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_fin]
      omega
    have hSle : S.card ≤ G.n := by
      calc S.card ≤ (Finset.univ : Finset (Fin G.n)).card := Finset.card_le_univ S
        _ = G.n := Fintype.card_fin G.n
    omega
  -- Now compare `∑_{v ∈ S} deg(v) = 2 * E_S.card ≤ 2 * S.card - 2` with lower bound!
  by_cases hS1 : S.card ≤ 1
  · -- Then `B = ∅` (no vertex can have 3 neighbors in `S`!)
    have hB0 : B = ∅ := by
      ext v; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro _ h3
      have hsub : steinerNeighbors G T b v ⊆ S := fun u hu => (Finset.mem_filter.mp hu).2.1
      have := Finset.card_le_card hsub
      omega
    have hAeq : pivotSetA G T b = markSetA0 G T b := by
      unfold pivotSetA; change markSetA0 G T b ∪ B = markSetA0 G T b; rw [hB0, Finset.union_empty]
    rw [hAeq]; omega
  · -- `2 ≤ S.card`: every vertex `v ∈ S` has `1 ≤ deg(v)`!
    have hdeg_ge1 : ∀ v ∈ S, 1 ≤ (steinerNeighbors G T b v).card := by
      intro v hv
      have hex : ∃ u ∈ S, u ≠ v := by
        by_contra hno; push Not at hno
        have hsub : S ⊆ {v} := fun u hu => Finset.mem_singleton.mpr (hno u hu)
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨u, huS, huv⟩ := hex
      cases hp : treePath T v u with
      | nil _ => exact absurd rfl huv.symm
      | cons e hstep rest =>
        rename_i w
        have heT : e ∈ T.edges := by have := treePath_usesOnly T v u; rw [hp] at this; exact this.1
        have hwS : w ∈ S := steinerSet_convex G T b hv huS w (by rw [hp]; exact List.mem_cons_of_mem _ rest.head_mem_support)
        exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, e, heT, hstep⟩⟩
    -- Lower bound `∑_{v ∈ S} deg(v) ≥ ∑_{v ∈ S} (2 - (if v ∈ A₀ then 1 else 0) + (if v ∈ B then 1 else 0))`:
    have hpt : ∀ v ∈ S,
        2 + (if v ∈ B then 1 else 0) ≤ (steinerNeighbors G T b v).card + (if v ∈ markSetA0 G T b then 1 else 0) := by
      intro v hv
      by_cases hvB : v ∈ B
      · have h3 : 3 ≤ (steinerNeighbors G T b v).card := (Finset.mem_filter.mp hvB).2.2
        simp only [hvB, ↓reduceIte]; omega
      · simp only [hvB, ↓reduceIte]
        by_cases hv0 : v ∈ markSetA0 G T b
        · simp only [hv0, ↓reduceIte]; have := hdeg_ge1 v hv; omega
        · simp only [hv0, ↓reduceIte]; have := steinerNeighbors_card_ge_two G T b hv hv0; omega
    have hsum_le := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_two] at hsum_le
    have hBS : B ⊆ S := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hA0S : markSetA0 G T b ⊆ S := markSetA0_subset_steinerSet G T b
    have hsumB : (∑ v ∈ S, if v ∈ B then 1 else 0) = B.card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBS]
    have hsumA0 : (∑ v ∈ S, if v ∈ markSetA0 G T b then 1 else 0) = (markSetA0 G T b).card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA0S]
    rw [hsumB, hsumA0, hsum_deg] at hsum_le
    have hB_le : B.card ≤ (markSetA0 G T b).card := by omega
    calc (pivotSetA G T b).card
        = (markSetA0 G T b ∪ B).card := rfl
      _ ≤ (markSetA0 G T b).card + B.card := Finset.card_union_le _ _
      _ ≤ 2 * (markSetA0 G T b).card := by omega

theorem pivotSetA_card_le (hb : 1 ≤ b) :
    (pivotSetA G T b).card ≤ 2 * (1 + G.n / b) := by
  have h1 := pivotSetA_card_le_double_A0 G T b
  have h2 := markSetA0_card_le G T b hb
  omega

/-! ### Pivot-Deleted Components of `T - A` -/

/-- Two non-pivot vertices lie in the same pivot-deleted component of `T - A` iff the unique
tree path between them avoids `A`. -/
def SamePivotDeletedComp (A : Finset (Fin G.n)) (x y : Fin G.n) : Prop :=
  ∀ z ∈ (treePath T x y).support, z ∉ A

/-- The pivot-deleted component containing `x ∉ A`. -/
noncomputable def pivotDeletedComp (A : Finset (Fin G.n)) (x : Fin G.n) : Finset (Fin G.n) := by
  classical
  exact Finset.univ.filter fun y => SamePivotDeletedComp G T A x y

/-- Distinct pivot neighbors of the pivot-deleted component of `x ∉ A`. -/
noncomputable def compPivotNeighbors (A : Finset (Fin G.n)) (x : Fin G.n) : Finset (Fin G.n) := by
  classical
  exact A.filter fun p =>
    ∃ y ∈ pivotDeletedComp G T A x, ∃ e ∈ T.edges, G.toMultigraph.EdgeStep y p e

theorem samePivotDeletedComp_symm {A : Finset (Fin G.n)} {x y : Fin G.n}
    (h : SamePivotDeletedComp G T A x y) : SamePivotDeletedComp G T A y x := by
  intro z hz
  rw [← treePath_reverse T x y, walk_support_reverse_mem] at hz
  exact h z hz

theorem samePivotDeletedComp_trans {A : Finset (Fin G.n)} {x y z : Fin G.n}
    (h1 : SamePivotDeletedComp G T A x y) (h2 : SamePivotDeletedComp G T A y z) :
    SamePivotDeletedComp G T A x z := by
  intro w hw
  rcases treePath_mem_support_of_append T x y z w hw with hxy | hyz
  · exact h1 w hxy
  · exact h2 w hyz

/-- Every pivot-deleted component of `T - A` has strictly fewer than `b` vertices. -/
theorem pivotDeletedComp_card_lt (hb : 1 ≤ b) {x : Fin G.n} (hx : x ∉ pivotSetA G T b) :
    (pivotDeletedComp G T (pivotSetA G T b) x).card < b := by
  classical
  let A := pivotSetA G T b
  let C := pivotDeletedComp G T A x
  let F := rootedOfTree T G.defaultRoot
  have hxC : x ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun z hz => ?_⟩
    rw [treePath_self] at hz; simp only [Multigraph.Walk.support, List.mem_singleton] at hz
    subst hz; exact hx
  -- Choose `top ∈ C` minimizing `F.depth`!
  obtain ⟨top, htopC, htop_min⟩ := C.exists_min_image F.depth ⟨x, hxC⟩
  -- Every `y ∈ C` lies in `unmarkedDesc G T b top`!
  have hsub : C ⊆ unmarkedDesc G T b top := by
    intro y hyC
    have hty : SamePivotDeletedComp G T A top y :=
      samePivotDeletedComp_trans G T (samePivotDeletedComp_symm G T (Finset.mem_filter.mp htopC).2)
        (Finset.mem_filter.mp hyC).2
    -- First show `F.IsAncestor top y`:
    -- Let `l = F.lca top y`? Even simpler: let `m` be the minimum-depth vertex on `treePath T top y`!
    -- Actually, if `¬ F.IsAncestor top y`, then `top ≠ G.defaultRoot`, and the parent `p` of `top`
    -- lies on `treePath T top y`! Wait: check that!
    have hanc : F.IsAncestor top y := by
      by_contra hnot
      -- Consider `m` = median of `top, y, root`!
      obtain ⟨m, hm_ty, hm_yr, hm_rt⟩ := treePath_median T top y G.defaultRoot
      -- Wait: `m` is on `treePath T top root`, so `F.depth m ≤ F.depth top`!
      have hsp_tr := treePath_split T (by rw [← treePath_reverse T G.defaultRoot top, walk_support_reverse_mem]; exact hm_rt)
      have hdep_m : F.depth m ≤ F.depth top := by
        change (treePath T m G.defaultRoot).edges ≤ (treePath T top G.defaultRoot).edges
        rw [← hsp_tr, walk_append_edges]; omega
      -- Also `m ∈ C` because `m ∈ (treePath T top y).support`!
      have hm_top : SamePivotDeletedComp G T A top m := fun z hz => by
        have hsp := treePath_split T hm_ty
        exact hty z (by rw [← hsp, walk_support_append_mem]; exact Or.inl hz)
      have hmC' : m ∈ C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m,
          samePivotDeletedComp_trans G T (Finset.mem_filter.mp htopC).2 hm_top⟩
      have hmin_m := htop_min m hmC'
      have hdeq : F.depth m = F.depth top := le_antisymm hdep_m hmin_m
      have hmt : m = top := by
        have h0 : (treePath T top m).edges = 0 := by
          change (treePath T m G.defaultRoot).edges = (treePath T top G.defaultRoot).edges at hdeq
          rw [← hsp_tr, walk_append_edges] at hdeq; omega
        cases hpm : treePath T top m with
        | nil _ => rfl
        | cons _ _ _ => rw [hpm] at h0; simp [Multigraph.Walk.edges] at h0
      subst hmt
      -- Now `m` (= `top`) lies on `treePath T y G.defaultRoot` (`hm_yr`), which means `F.IsAncestor m y`!
      have hanc_of_mem : ∀ k (u : Fin G.n), F.depth u = k →
          ∀ a ∈ (treePath T u G.defaultRoot).support, F.IsAncestor a u := by
        intro k
        induction k with
        | zero =>
          intro u hu a ha
          cases hp : F.parent u with
          | none =>
            have hur := (treeParent_eq_none_iff T G.defaultRoot u).mp hp
            subst hur; rw [treePath_self] at ha
            simp only [Multigraph.Walk.support, List.mem_singleton] at ha; subst ha
            exact F.isAncestor_refl _
          | some p => have := F.depth_parent u p hp; omega
        | succ k ih =>
          intro u hu a ha
          cases hp : F.parent u with
          | none => have := F.depth_root u hp; omega
          | some p =>
            obtain ⟨e, heT, hstep, _, hdep, htp⟩ := treeParent_some_spec T G.defaultRoot u p hp
            rw [htp] at ha
            simp only [Multigraph.Walk.support, List.mem_cons] at ha
            rcases ha with rfl | ha'
            · exact F.isAncestor_refl _
            · exact F.isAncestor_trans (ih p (by have := F.depth_parent u p hp; omega) a ha')
                (F.isAncestor_parent hp)
      exact hnot (hanc_of_mem _ y rfl m hm_yr)
    -- Now every `z` between `top` and `y` lies on `treePath T top y`, so `z ∉ A`, hence `z ∉ rawMarks`!
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, hanc, fun z htz hzy => ?_⟩
    have hz_tp : z ∈ (treePath T top y).support :=
      rootedOfTree_mem_treePath_of_isAncestor T G.defaultRoot top y hanc z htz hzy
    have hz_notA : z ∉ A := hty z hz_tp
    by_contra hm
    have hmT : F.isPostMark b z = true := Bool.eq_true_of_not_eq_false hm
    have hz_raw : z ∈ rawMarks G T b := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hmT⟩
    have hz_A0 : z ∈ markSetA0 G T b := by
      unfold markSetA0; rw [if_pos ⟨z, hz_raw⟩]; exact hz_raw
    exact hz_notA (markSetA0_subset_pivotSetA G T b hz_A0)
  calc C.card ≤ (unmarkedDesc G T b top).card := Finset.card_le_card hsub
    _ < b := card_unmarkedDesc_lt G T b hb top

/-- Every pivot-deleted component of `T - A` has at most 2 distinct pivot neighbors. -/
theorem compPivotNeighbors_card_le_two {x : Fin G.n} (hx : x ∉ pivotSetA G T b) :
    (compPivotNeighbors G T (pivotSetA G T b) x).card ≤ 2 := by
  classical
  set A := pivotSetA G T b
  set C := pivotDeletedComp G T A x
  by_contra hgt
  push Not at hgt
  -- Extract 3 pairwise distinct pivot neighbors `p₁, p₂, p₃` of `C`!
  have hge3 : 3 ≤ (compPivotNeighbors G T A x).card := by omega
  obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, hS3_eq⟩ := Finset.card_eq_three.mp hS3_card
  have hp₁ : p₁ ∈ compPivotNeighbors G T A x := hS3_sub (hS3_eq ▸ by simp)
  have hp₂ : p₂ ∈ compPivotNeighbors G T A x := hS3_sub (hS3_eq ▸ by simp)
  have hp₃ : p₃ ∈ compPivotNeighbors G T A x := hS3_sub (hS3_eq ▸ by simp)
  -- Helper: for any two distinct pivot neighbors `p, q` of `C`, every internal vertex of `treePath T p q`
  -- lies in `C` (and hence is not in `A`)!
  have hintern : ∀ {p q : Fin G.n}, p ∈ compPivotNeighbors G T A x → q ∈ compPivotNeighbors G T A x →
      p ≠ q → ∀ z ∈ (treePath T p q).support, z ≠ p → z ≠ q → z ∈ C := by
    intro p q hp hq hpq z hz hzp hzq
    obtain ⟨_, yp, hypC, ep, hepT, hstep_p⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, yq, hyqC, eq, heqT, hstep_q⟩ := Finset.mem_filter.mp hq
    -- Walk `p → yp →(in C)→ yq → q` uses only `T.edges`!
    let w₁ : G.toMultigraph.Walk p yq :=
      Multigraph.Walk.cons ep (G.toMultigraph.edgeStep_symm hstep_p) (treePath T yp yq)
    let w₂ : G.toMultigraph.Walk yq q :=
      Multigraph.Walk.cons eq hstep_q (Multigraph.Walk.nil q)
    let w : G.toMultigraph.Walk p q := w₁.append w₂
    have hwu : WalkUsesOnly T.edges w :=
      (walkUsesOnly_append w₁ w₂).mpr ⟨⟨hepT, treePath_usesOnly T yp yq⟩, ⟨heqT, trivial⟩⟩
    have hz_w := treePath_support_subset_of_walk T w hwu hz
    rw [walk_support_append_mem] at hz_w
    have hz_yy : z ∈ (treePath T yp yq).support := by
      rcases hz_w with h1 | h2
      · simp only [w₁, Multigraph.Walk.support, List.mem_cons] at h1
        exact h1.resolve_left hzp
      · simp only [w₂, Multigraph.Walk.support, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with hzyq | hzq'
        · rw [hzyq]; exact (treePath T yp yq).last_mem_support
        · exact absurd hzq' hzq
    -- Since `yp, yq ∈ C`, every vertex on `treePath T yp yq` is in `C`!
    have hyy : SamePivotDeletedComp G T A yp yq :=
      samePivotDeletedComp_trans G T (samePivotDeletedComp_symm G T (Finset.mem_filter.mp hypC).2)
        (Finset.mem_filter.mp hyqC).2
    have hsp := treePath_split T hz_yy
    have hyp_z : SamePivotDeletedComp G T A yp z := fun w hw =>
      hyy w (by rw [← hsp, walk_support_append_mem]; exact Or.inl hw)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      samePivotDeletedComp_trans G T (Finset.mem_filter.mp hypC).2 hyp_z⟩
  -- Take the median `m` of `p₁, p₂, p₃`!
  obtain ⟨m, hm12, hm23, hm31⟩ := treePath_median T p₁ p₂ p₃
  have hp₁A : p₁ ∈ A := (Finset.mem_filter.mp hp₁).1
  have hp₂A : p₂ ∈ A := (Finset.mem_filter.mp hp₂).1
  have hp₃A : p₃ ∈ A := (Finset.mem_filter.mp hp₃).1
  have hm_ne1 : m ≠ p₁ := by
    intro h; subst h
    have hC := hintern hp₂ hp₃ h23 m hm23 h12 h13
    exact (Finset.mem_filter.mp hC).2 m (treePath T x m).last_mem_support hp₁A
  have hm_ne2 : m ≠ p₂ := by
    intro h; subst h
    have hC := hintern hp₃ hp₁ h13.symm m hm31 h23 h12.symm
    exact (Finset.mem_filter.mp hC).2 m (treePath T x m).last_mem_support hp₂A
  have hm_ne3 : m ≠ p₃ := by
    intro h; subst h
    have hC := hintern hp₁ hp₂ h12 m hm12 h13.symm h23.symm
    exact (Finset.mem_filter.mp hC).2 m (treePath T x m).last_mem_support hp₃A
  -- So `m ∈ C` (hence `m ∉ A`), AND we will show `m ∈ steinerSet` with `3 ≤ (steinerNeighbors m).card`,
  -- forcing `m ∈ A` — contradiction!
  have hmC : m ∈ C := hintern hp₁ hp₂ h12 m hm12 hm_ne1 hm_ne2
  have hm_notA : m ∉ A := (Finset.mem_filter.mp hmC).2 m (treePath T x m).last_mem_support
  have hp₁S : p₁ ∈ steinerSet G T b := pivotSetA_subset_steinerSet G T b hp₁A
  have hp₂S : p₂ ∈ steinerSet G T b := pivotSetA_subset_steinerSet G T b hp₂A
  have hp₃S : p₃ ∈ steinerSet G T b := pivotSetA_subset_steinerSet G T b hp₃A
  have hmS : m ∈ steinerSet G T b := steinerSet_convex G T b hp₁S hp₂S m hm12
  -- First neighbors `u₁, u₂, u₃` of `m` toward `p₁, p₂, p₃`:
  cases hmp1 : treePath T m p₁ with
  | nil _ => exact absurd rfl hm_ne1
  | cons e₁ hst₁ r₁ =>
    rename_i u₁
    cases hmp2 : treePath T m p₂ with
    | nil _ => exact absurd rfl hm_ne2
    | cons e₂ hst₂ r₂ =>
      rename_i u₂
      cases hmp3 : treePath T m p₃ with
      | nil _ => exact absurd rfl hm_ne3
      | cons e₃ hst₃ r₃ =>
        rename_i u₃
        have he1T : e₁ ∈ T.edges := by have := treePath_usesOnly T m p₁; rw [hmp1] at this; exact this.1
        have he2T : e₂ ∈ T.edges := by have := treePath_usesOnly T m p₂; rw [hmp2] at this; exact this.1
        have he3T : e₃ ∈ T.edges := by have := treePath_usesOnly T m p₃; rw [hmp3] at this; exact this.1
        have hu1S : u₁ ∈ steinerSet G T b :=
          steinerSet_convex G T b hmS hp₁S u₁ (by rw [hmp1]; exact List.mem_cons_of_mem _ r₁.head_mem_support)
        have hu2S : u₂ ∈ steinerSet G T b :=
          steinerSet_convex G T b hmS hp₂S u₂ (by rw [hmp2]; exact List.mem_cons_of_mem _ r₂.head_mem_support)
        have hu3S : u₃ ∈ steinerSet G T b :=
          steinerSet_convex G T b hmS hp₃S u₃ (by rw [hmp3]; exact List.mem_cons_of_mem _ r₃.head_mem_support)
        -- Helper to show `uᵢ ≠ uⱼ` since `m ∈ (treePath T pᵢ pⱼ).support`:
        have hne_u : ∀ {pi pj ui uj : Fin G.n} {ei ej : Fin G.m}
            {hi : G.toMultigraph.EdgeStep m ui ei} {hj : G.toMultigraph.EdgeStep m uj ej}
            {ri : G.toMultigraph.Walk ui pi} {rj : G.toMultigraph.Walk uj pj},
            m ∈ (treePath T pi pj).support →
            treePath T m pi = .cons ei hi ri →
            treePath T m pj = .cons ej hj rj → ui ≠ uj := by
          intro pi pj ui uj ei ej hi hj ri rj hmij hti htj heq
          subst heq
          have hsp := treePath_split T hmij
          have hnd := treePath_nodup T pi pj
          rw [← hsp] at hnd
          have h1in : ui ∈ (treePath T pi m).support := by
            rw [← treePath_reverse T m pi, walk_support_reverse_mem, hti]
            exact List.mem_cons_of_mem _ ri.head_mem_support
          have h2in : ui ∈ (treePath T m pj).support := by
            rw [htj]; exact List.mem_cons_of_mem _ rj.head_mem_support
          have hui_ne_m : ui ≠ m := by
            have := treePath_nodup T m pi; rw [hti] at this
            exact fun h => (List.nodup_cons.mp this).1 (h ▸ ri.head_mem_support)
          have hdup : ∀ {a₁ a₂ a₃ : Fin G.n} (p : G.toMultigraph.Walk a₁ a₂)
              (q : G.toMultigraph.Walk a₂ a₃) (w : Fin G.n),
              (p.append q).support.Nodup → w ∈ p.support → w ∈ q.support → w = a₂ := by
            intro a₁ a₂ a₃ p q w hnpq hwp hwq
            induction p with
            | nil _ => simp only [Multigraph.Walk.support, List.mem_singleton] at hwp; exact hwp
            | cons _ _ r ih =>
              simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnpq
              simp only [Multigraph.Walk.support, List.mem_cons] at hwp
              rcases hwp with rfl | hwr
              · exfalso; exact hnpq.1 ((walk_support_append_mem r q w).mpr (Or.inr hwq))
              · exact ih q hnpq.2 hwr hwq
          exact hui_ne_m (hdup (treePath T pi m) (treePath T m pj) ui hnd h1in h2in)
        have hu12 : u₁ ≠ u₂ := hne_u hm12 hmp1 hmp2
        have hu23 : u₂ ≠ u₃ := hne_u hm23 hmp2 hmp3
        have hu31 : u₃ ≠ u₁ := hne_u hm31 hmp3 hmp1
        have hsub : ({u₁, u₂, u₃} : Finset (Fin G.n)) ⊆ steinerNeighbors G T b m := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1S, e₁, he1T, hst₁⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2S, e₂, he2T, hst₂⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3S, e₃, he3T, hst₃⟩
        have hcard3 : 3 ≤ (steinerNeighbors G T b m).card := by
          have h3 : ({u₁, u₂, u₃} : Finset (Fin G.n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hu12, hu31.symm]),
                Finset.card_pair hu23]
          rw [← h3]; exact Finset.card_le_card hsub
        have hm_inA : m ∈ A :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmS, hcard3⟩)
        exact hm_notA hm_inA

end MarkingAndSteiner

/-! ## Section 5: Corridor Cuts, Owner Cells, and Definition 5.1 -/

section CorridorCuts

variable (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)

/-- A corridor is a pair of distinct pivots `(p, q)` in `A` whose tree path contains no
internal pivot from `A`. -/
def IsCorridor (A : Finset (Fin G.n)) (p q : Fin G.n) : Prop :=
  p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ ∀ z ∈ (treePath T p q).support, z ∈ A → z = p ∨ z = q

theorem isCorridor_symm {A : Finset (Fin G.n)} {p q : Fin G.n}
    (h : IsCorridor G T A p q) : IsCorridor G T A q p := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, fun z hz hzA => ?_⟩
  rw [← treePath_reverse T p q, walk_support_reverse_mem] at hz
  exact (h.2.2.2 z hz hzA).symm

/-- Canonical maximum-weight edge on `treePath T p q` (breaking ties by smallest edge index),
symmetric in `p` and `q`. -/
noncomputable def corridorCutEdge (p q : Fin G.n) (hne : p ≠ q) : Fin G.m := by
  classical
  let E := (treePath T p q).edgeList.toFinset.filter fun e => G.w e = b_T T p q
  have hEne : E.Nonempty := by
    have hne_list : (treePath T p q).edgeList ≠ [] := by
      cases h : treePath T p q with
      | nil _ => exact absurd rfl hne
      | cons _ _ _ => simp [Multigraph.Walk.edgeList]
    obtain ⟨e, he, hmax⟩ := walk_exists_edge_eq_maxEdge (treePath T p q) hne_list
    exact ⟨e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hmax.symm⟩⟩
  exact (E.exists_min_image (fun e : Fin G.m => e.val) hEne).choose

theorem corridorCutEdge_spec (p q : Fin G.n) (hne : p ≠ q) :
    let e := corridorCutEdge G T p q hne
    e ∈ (treePath T p q).edgeList ∧ e ∈ T.edges ∧ G.w e = b_T T p q ∧
    ∀ f ∈ (treePath T p q).edgeList, G.w f = b_T T p q → e.val ≤ f.val := by
  classical
  unfold corridorCutEdge
  set E := (treePath T p q).edgeList.toFinset.filter fun e => G.w e = b_T T p q
  have hne_list : (treePath T p q).edgeList ≠ [] := by
    cases h : treePath T p q with
    | nil _ => exact absurd rfl hne
    | cons _ _ _ => simp [Multigraph.Walk.edgeList]
  have hEne : E.Nonempty := by
    obtain ⟨e, he, hmax⟩ := walk_exists_edge_eq_maxEdge (treePath T p q) hne_list
    exact ⟨e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hmax.symm⟩⟩
  have hspec := (E.exists_min_image (fun e : Fin G.m => e.val) hEne).choose_spec
  set e := (E.exists_min_image (fun e : Fin G.m => e.val) hEne).choose
  have ⟨he_mem, he_w⟩ := Finset.mem_filter.mp hspec.1
  have he_el : e ∈ (treePath T p q).edgeList := List.mem_toFinset.mp he_mem
  have heT : e ∈ T.edges := (walkUsesOnly_iff_mem_edgeList T.edges _).mp (treePath_usesOnly T p q) e he_el
  refine ⟨he_el, heT, he_w, fun f hf hfw => hspec.2 f (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf, hfw⟩)⟩

theorem corridorCutEdge_symm (p q : Fin G.n) (hne : p ≠ q) :
    corridorCutEdge G T p q hne = corridorCutEdge G T q p hne.symm := by
  have h1 := corridorCutEdge_spec G T p q hne
  have h2 := corridorCutEdge_spec G T q p hne.symm
  have he1_qp : corridorCutEdge G T p q hne ∈ (treePath T q p).edgeList := by
    rw [← treePath_reverse T p q, walk_edgeList_reverse_mem]; exact h1.1
  have he2_pq : corridorCutEdge G T q p hne.symm ∈ (treePath T p q).edgeList := by
    rw [← treePath_reverse T q p, walk_edgeList_reverse_mem]; exact h2.1
  have hle1 : (corridorCutEdge G T p q hne).val ≤ (corridorCutEdge G T q p hne.symm).val :=
    h1.2.2.2 _ he2_pq (h2.2.2.1.trans (b_T_comm T q p))
  have hle2 : (corridorCutEdge G T q p hne.symm).val ≤ (corridorCutEdge G T p q hne).val :=
    h2.2.2.2 _ he1_qp (h1.2.2.1.trans (b_T_comm T p q))
  exact Fin.ext (le_antisymm hle1 hle2)

/-- The set of deleted corridor cut edges for pivot set `A`. -/
noncomputable def cutEdgeSet (A : Finset (Fin G.n)) : Finset (Fin G.m) := by
  classical
  exact T.edges.filter fun e =>
    ∃ p q : Fin G.n, ∃ hne : p ≠ q, IsCorridor G T A p q ∧ e = corridorCutEdge G T p q hne

theorem cutEdgeSet_subset (A : Finset (Fin G.n)) : cutEdgeSet G T A ⊆ T.edges := by
  classical
  exact Finset.filter_subset _ _

/-- Remaining tree edges after deleting all corridor cut edges. -/
noncomputable def ownerEdgeSet (A : Finset (Fin G.n)) : Finset (Fin G.m) :=
  T.edges \ cutEdgeSet G T A

/-- Every pair of distinct vertices in `A` is separated by at least one cut edge on their tree path. -/
theorem exists_corridor_prefix {A : Finset (Fin G.n)} {p q : Fin G.n}
    (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) :
    ∃ q' ∈ (treePath T p q).support, IsCorridor G T A p q' := by
  classical
  -- Choose `q' ∈ A \ {p}` on `(treePath T p q).support` minimizing `(treePath T p q').edges`.
  let S := Finset.univ.filter fun z : Fin G.n => z ∈ (treePath T p q).support ∧ z ∈ A ∧ z ≠ p
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, (treePath T p q).last_mem_support, hq, hne.symm⟩
  obtain ⟨q', hq'S, hmin⟩ := S.exists_min_image (fun z => (treePath T p z).edges) ⟨q, hqS⟩
  have ⟨hq'_sup, hq'A, hq'_ne⟩ := (Finset.mem_filter.mp hq'S).2
  refine ⟨q', hq'_sup, hp, hq'A, hq'_ne.symm, fun z hz hzA => ?_⟩
  by_cases hzp : z = p
  · exact Or.inl hzp
  · right
    have hsp1 := treePath_split T hq'_sup
    have hz_pq : z ∈ (treePath T p q).support := by
      rw [← hsp1, walk_support_append_mem]; exact Or.inl hz
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_pq, hzA, hzp⟩
    have hle := hmin z hzS
    have hsp2 := treePath_split T hz
    have heq_ed : (treePath T p q').edges = (treePath T p z).edges + (treePath T z q').edges := by
      rw [← hsp2, walk_append_edges]
    have h0 : (treePath T z q').edges = 0 := by omega
    cases hzq' : treePath T z q' with
    | nil _ => rfl
    | cons _ _ _ => rw [hzq'] at h0; simp [Multigraph.Walk.edges] at h0

/-- No two distinct pivots in `A` are reachable in `ownerEdgeSet`. -/
theorem not_reachableIn_ownerEdgeSet_of_ne {A : Finset (Fin G.n)} {p q : Fin G.n}
    (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) :
    ¬ ReachableIn G.toMultigraph (ownerEdgeSet G T A) p q := by
  classical
  intro hr
  obtain ⟨q', hq'_sup, hcorr⟩ := exists_corridor_prefix G T hp hq hne
  let e := corridorCutEdge G T p q' hcorr.2.2.1
  have he_spec := corridorCutEdge_spec G T p q' hcorr.2.2.1
  have he_cut : e ∈ cutEdgeSet G T A :=
    Finset.mem_filter.mpr ⟨he_spec.2.1, p, q', hcorr.2.2.1, hcorr, rfl⟩
  have he_pq : e ∈ (treePath T p q).edgeList := by
    have hsp := treePath_split T hq'_sup
    rw [← hsp, walk_edgeList_append]
    exact List.mem_append_left _ he_spec.1
  obtain ⟨w, hw⟩ := hr
  have hwT : WalkUsesOnly T.edges w := walkUsesOnly_mono Finset.sdiff_subset hw
  have he_w : e ∈ w.edgeList := treePath_edgeList_subset_of_walk T w hwT he_pq
  have he_own := (walkUsesOnly_iff_mem_edgeList _ w).mp hw e he_w
  exact (Finset.mem_sdiff.mp he_own).2 he_cut

/-- Helper: if a cut edge `e = corridorCutEdge p₁ p₂` lies on `treePath T x p`, then
`p₁` and `p₂` are separated by `e`; moreover, if `x ∉ A` and `e` has an endpoint in `C(x)`,
then `{p₁, p₂}` are both pivot neighbors of `C(x)`! -/
theorem corridor_endpoints_in_compPivotNeighbors {A : Finset (Fin G.n)} {x p₁ p₂ : Fin G.n}
    (hx : x ∉ A) (hcorr : IsCorridor G T A p₁ p₂) {e : Fin G.m}
    (he : e ∈ (treePath T p₁ p₂).edgeList)
    (hinc : G.u e ∈ pivotDeletedComp G T A x ∨ G.v e ∈ pivotDeletedComp G T A x) :
    p₁ ∈ compPivotNeighbors G T A x ∧ p₂ ∈ compPivotNeighbors G T A x := by
  classical
  -- Every vertex on `treePath T p₁ p₂` other than `p₁` and `p₂` is not in `A`, hence lies in the
  -- same pivot-deleted component as the endpoint of `e` in `C(x)`!
  have hC_mem : ∀ z ∈ (treePath T p₁ p₂).support, z ≠ p₁ → z ≠ p₂ → z ∈ pivotDeletedComp G T A x := by
    -- Pick an endpoint `y` of `e` in `pivotDeletedComp G T A x` (hence `y ∈ (treePath T p₁ p₂).support` and `y ∉ A`)
    have hmem_e : G.u e ∈ (treePath T p₁ p₂).support ∧ G.v e ∈ (treePath T p₁ p₂).support := by
      have haux : ∀ {a c : Fin G.n} (p : G.toMultigraph.Walk a c) {f : Fin G.m},
          f ∈ p.edgeList → G.u f ∈ p.support ∧ G.v f ∈ p.support := by
        intro a c p f hf
        induction p with
        | nil _ => simp [Multigraph.Walk.edgeList] at hf
        | cons e' hst rest ih =>
          simp only [Multigraph.Walk.edgeList, List.mem_cons] at hf
          rcases hf with rfl | hf'
          · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ rest.head_mem_support⟩
            · exact ⟨List.mem_cons_of_mem _ rest.head_mem_support, List.mem_cons_self⟩
          · obtain ⟨hu, hv⟩ := ih hf'
            exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
      exact haux (treePath T p₁ p₂) he
    obtain ⟨y, hyC, hy_sup⟩ : ∃ y, y ∈ pivotDeletedComp G T A x ∧ y ∈ (treePath T p₁ p₂).support := by
      rcases hinc with hu | hv
      · exact ⟨G.u e, hu, hmem_e.1⟩
      · exact ⟨G.v e, hv, hmem_e.2⟩
    have hy_notA : y ∉ A := (Finset.mem_filter.mp hyC).2 y (treePath T x y).last_mem_support
    intro z hz hzp1 hzp2
    -- `treePath T y z` is a subpath of `treePath T p₁ p₂`, avoiding `p₁` and `p₂` (because `z ≠ p₁, p₂` and `y ≠ p₁, p₂`
    -- and `p₁, p₂` are the endpoints of the simple path `treePath T p₁ p₂`!).
    have hsub_yz : ∀ w ∈ (treePath T y z).support, w ∈ (treePath T p₁ p₂).support ∧ w ≠ p₁ ∧ w ≠ p₂ := by
      -- Split `treePath T p₁ p₂` at `y`: either `z` is in `treePath T p₁ y` or `z` is in `treePath T y p₂`.
      have hsp := treePath_split T hy_sup
      have hdisj : ∀ w ∈ (treePath T p₁ y).support, w ∈ (treePath T y p₂).support → w = y := by
        intro w hw1 hw2
        have hnd := treePath_nodup T p₁ p₂; rw [← hsp] at hnd
        have hdup : ∀ {a₁ a₂ a₃ : Fin G.n} (p : G.toMultigraph.Walk a₁ a₂)
            (q : G.toMultigraph.Walk a₂ a₃) (u : Fin G.n),
            (p.append q).support.Nodup → u ∈ p.support → u ∈ q.support → u = a₂ := by
          intro a₁ a₂ a₃ p q u hnpq hup huq
          induction p with
          | nil _ => simp only [Multigraph.Walk.support, List.mem_singleton] at hup; exact hup
          | cons _ _ r ih =>
            simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnpq
            simp only [Multigraph.Walk.support, List.mem_cons] at hup
            rcases hup with rfl | hur
            · exfalso; exact hnpq.1 ((walk_support_append_mem r q u).mpr (Or.inr huq))
            · exact ih q hnpq.2 hur huq
        exact hdup (treePath T p₁ y) (treePath T y p₂) w hnd hw1 hw2
      rw [← hsp, walk_support_append_mem] at hz
      rcases hz with hz1 | hz2
      · have hsp2 := treePath_split T hz1
        have hnd1 := treePath_nodup T p₁ y; rw [← hsp2] at hnd1
        intro w hw
        have hw' : w ∈ (treePath T z y).support := by
          rw [← treePath_reverse T y z, walk_support_reverse_mem]; exact hw
        have hw1 : w ∈ (treePath T p₁ y).support := by
          rw [← hsp2, walk_support_append_mem]; exact Or.inr hw'
        refine ⟨by rw [← hsp, walk_support_append_mem]; exact Or.inl hw1, ?_, ?_⟩
        · intro hwp1; subst hwp1
          have hdup : ∀ {a₁ a₂ a₃ : Fin G.n} (p : G.toMultigraph.Walk a₁ a₂)
              (q : G.toMultigraph.Walk a₂ a₃),
              (p.append q).support.Nodup → a₁ ∈ q.support → a₁ = a₂ := by
            intro a₁ a₂ a₃ p q hnpq ha1q
            cases p with
            | nil _ => rfl
            | cons _ _ r =>
              simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnpq
              exact absurd ((walk_support_append_mem r q a₁).mpr (Or.inr ha1q)) hnpq.1
          exact hzp1 (hdup (treePath T w z) (treePath T z y) hnd1 hw').symm
        · intro hwp2; subst hwp2
          have := hdisj w hw1 (treePath T y w).last_mem_support
          exact hy_notA (this ▸ hcorr.2.1)
      · have hsp2 := treePath_split T hz2
        have hnd2 := treePath_nodup T y p₂; rw [← hsp2] at hnd2
        intro w hw
        have hw2 : w ∈ (treePath T y p₂).support := by
          rw [← hsp2, walk_support_append_mem]; exact Or.inl hw
        refine ⟨by rw [← hsp, walk_support_append_mem]; exact Or.inr hw2, ?_, ?_⟩
        · intro hwp1; subst hwp1
          have := hdisj w (treePath T w y).head_mem_support hw2
          exact hy_notA (this ▸ hcorr.1)
        · intro hwp2; subst hwp2
          have hdup : ∀ {a₁ a₂ a₃ : Fin G.n} (p : G.toMultigraph.Walk a₁ a₂)
              (q : G.toMultigraph.Walk a₂ a₃),
              (p.append q).support.Nodup → a₃ ∈ p.support → a₂ = a₃ := by
            intro a₁ a₂ a₃ p q hnpq ha3p
            induction p with
            | nil _ => simp only [Multigraph.Walk.support, List.mem_singleton] at ha3p; exact ha3p.symm
            | cons _ _ r ih =>
              simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnpq
              simp only [Multigraph.Walk.support, List.mem_cons] at ha3p
              rcases ha3p with rfl | ha3r
              · exfalso; exact hnpq.1 ((walk_support_append_mem r q a₃).mpr (Or.inr q.last_mem_support))
              · exact ih q hnpq.2 ha3r
          exact hzp2 (hdup (treePath T y z) (treePath T z w) hnd2 hw)
    have hyz : SamePivotDeletedComp G T A y z := fun w hw hwA => by
      obtain ⟨hw_sup, hw1, hw2⟩ := hsub_yz w hw
      rcases hcorr.2.2.2 w hw_sup hwA with rfl | rfl
      · exact hw1 rfl
      · exact hw2 rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      samePivotDeletedComp_trans G T (Finset.mem_filter.mp hyC).2 hyz⟩
  -- Look at the first edge of `treePath T p₁ p₂` and the first edge of `treePath T p₂ p₁`:
  cases hp1 : treePath T p₁ p₂ with
  | nil _ => exact absurd rfl hcorr.2.2.1
  | cons e₁ hst₁ r₁ =>
    rename_i y₁
    have hy₁_ne1 : y₁ ≠ p₁ := by
      have := treePath_nodup T p₁ p₂; rw [hp1] at this
      exact fun h => (List.nodup_cons.mp this).1 (h ▸ r₁.head_mem_support)
    have hy₁_ne2 : y₁ ≠ p₂ := by
      intro h; subst h
      -- Then `treePath T p₁ p₂` has only 1 edge `e₁`, so `e = e₁`, and its endpoints are `p₁, p₂ ∈ A`,
      -- contradicting `hinc` (which has an endpoint in `C(x)` hence `∉ A`)!
      have hr1_nil : r₁ = .nil y₁ := by
        cases r₁ with
        | nil _ => rfl
        | cons _ _ r' =>
          have hnd := treePath_nodup T p₁ y₁; rw [hp1] at hnd
          have := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
          exact absurd r'.last_mem_support this
      rw [hr1_nil] at hp1
      rw [hp1] at he
      simp only [Multigraph.Walk.edgeList, List.mem_singleton] at he
      subst he
      rcases hst₁ with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rcases hinc with h1 | h2
        · exact (Finset.mem_filter.mp h1).2 (G.u e) (treePath T x _).last_mem_support (hu ▸ hcorr.1)
        · exact (Finset.mem_filter.mp h2).2 (G.v e) (treePath T x _).last_mem_support (hv ▸ hcorr.2.1)
      · rcases hinc with h1 | h2
        · exact (Finset.mem_filter.mp h1).2 (G.u e) (treePath T x _).last_mem_support (hu ▸ hcorr.2.1)
        · exact (Finset.mem_filter.mp h2).2 (G.v e) (treePath T x _).last_mem_support (hv ▸ hcorr.1)
    have hy₁C : y₁ ∈ pivotDeletedComp G T A x :=
      hC_mem y₁ (by rw [hp1]; exact List.mem_cons_of_mem _ r₁.head_mem_support) hy₁_ne1 hy₁_ne2
    have he1T : e₁ ∈ T.edges := by have := treePath_usesOnly T p₁ p₂; rw [hp1] at this; exact this.1
    cases hp2 : treePath T p₂ p₁ with
    | nil _ => exact absurd rfl hcorr.2.2.1.symm
    | cons e₂ hst₂ r₂ =>
      rename_i y₂
      have hy₂_ne2 : y₂ ≠ p₂ := by
        have := treePath_nodup T p₂ p₁; rw [hp2] at this
        exact fun h => (List.nodup_cons.mp this).1 (h ▸ r₂.head_mem_support)
      have hy₂_ne1 : y₂ ≠ p₁ := by
        intro h; subst h
        have hr2_nil : r₂ = .nil y₂ := by
          cases r₂ with
          | nil _ => rfl
          | cons _ _ r' =>
            have hnd := treePath_nodup T p₂ y₂; rw [hp2] at hnd
            exact absurd r'.last_mem_support (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        rw [hr2_nil] at hp2
        have he2 : e ∈ (treePath T p₂ y₂).edgeList := by
          rw [← treePath_reverse T y₂ p₂, walk_edgeList_reverse_mem]; exact he
        rw [hp2] at he2; simp only [Multigraph.Walk.edgeList, List.mem_singleton] at he2
        subst he2
        rcases hst₂ with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rcases hinc with h1 | h2
          · exact (Finset.mem_filter.mp h1).2 (G.u e) (treePath T x _).last_mem_support (hu ▸ hcorr.2.1)
          · exact (Finset.mem_filter.mp h2).2 (G.v e) (treePath T x _).last_mem_support (hv ▸ hcorr.1)
        · rcases hinc with h1 | h2
          · exact (Finset.mem_filter.mp h1).2 (G.u e) (treePath T x _).last_mem_support (hu ▸ hcorr.1)
          · exact (Finset.mem_filter.mp h2).2 (G.v e) (treePath T x _).last_mem_support (hv ▸ hcorr.2.1)
      have hy₂_sup : y₂ ∈ (treePath T p₁ p₂).support := by
        rw [← treePath_reverse T p₂ p₁, walk_support_reverse_mem, hp2]
        exact List.mem_cons_of_mem _ r₂.head_mem_support
      have hy₂C : y₂ ∈ pivotDeletedComp G T A x := hC_mem y₂ hy₂_sup hy₂_ne1 hy₂_ne2
      have he2T : e₂ ∈ T.edges := by have := treePath_usesOnly T p₂ p₁; rw [hp2] at this; exact this.1
      exact ⟨Finset.mem_filter.mpr ⟨hcorr.1, y₁, hy₁C, e₁, he1T, G.toMultigraph.edgeStep_symm hst₁⟩,
             Finset.mem_filter.mpr ⟨hcorr.2.1, y₂, hy₂C, e₂, he2T, G.toMultigraph.edgeStep_symm hst₂⟩⟩

/-- For any vertex `v ∉ A`, the first pivot encountered on `treePath T v q` (for any `q ∈ A`)
belongs to `compPivotNeighbors G T A v`, and all preceding vertices lie in `pivotDeletedComp G T A v`. -/
theorem exists_first_pivot_on_treePath {A : Finset (Fin G.n)} {v q : Fin G.n}
    (hv : v ∉ A) (hq : q ∈ A) :
    ∃ p ∈ (treePath T v q).support,
      p ∈ compPivotNeighbors G T A v ∧
      ∀ z ∈ (treePath T v p).support, z ≠ p → z ∈ pivotDeletedComp G T A v := by
  classical
  let S := Finset.univ.filter fun z : Fin G.n => z ∈ (treePath T v q).support ∧ z ∈ A
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, (treePath T v q).last_mem_support, hq⟩
  obtain ⟨p, hpS, hmin⟩ := S.exists_min_image (fun z => (treePath T v z).edges) ⟨q, hqS⟩
  have ⟨hp_sup, hpA⟩ := (Finset.mem_filter.mp hpS).2
  have hvp_ne : v ≠ p := fun h => hv (h ▸ hpA)
  have hintern : ∀ z ∈ (treePath T v p).support, z ≠ p → z ∈ pivotDeletedComp G T A v := by
    intro z hz hzp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun w hw hwA => ?_⟩
    have hsp1 := treePath_split T hp_sup
    have hsp2 := treePath_split T hz
    have hw_vp : w ∈ (treePath T v p).support := by
      rw [← hsp2, walk_support_append_mem]; exact Or.inl hw
    have hw_vq : w ∈ (treePath T v q).support := by
      rw [← hsp1, walk_support_append_mem]; exact Or.inl hw_vp
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_vq, hwA⟩
    have hle := hmin w hwS
    have hsp3 := treePath_split T hw
    have he1 : (treePath T v p).edges = (treePath T v z).edges + (treePath T z p).edges := by
      rw [← hsp2, walk_append_edges]
    have he2 : (treePath T v z).edges = (treePath T v w).edges + (treePath T w z).edges := by
      rw [← hsp3, walk_append_edges]
    have hzp0 : (treePath T z p).edges = 0 := by omega
    cases h : treePath T z p with
    | nil _ => exact hzp rfl
    | cons _ _ _ => rw [h] at hzp0; simp [Multigraph.Walk.edges] at hzp0
  -- Last edge of `treePath T v p` (i.e. first edge of `treePath T p v`) joins `y ∈ C(v)` to `p`!
  cases hpv : treePath T p v with
  | nil _ => exact absurd rfl hvp_ne.symm
  | cons e hstep rest =>
    rename_i y
    have hy_ne_p : y ≠ p := by
      have := treePath_nodup T p v; rw [hpv] at this
      exact fun h => (List.nodup_cons.mp this).1 (h ▸ rest.head_mem_support)
    have hy_sup : y ∈ (treePath T v p).support := by
      rw [← treePath_reverse T p v, walk_support_reverse_mem, hpv]
      exact List.mem_cons_of_mem _ rest.head_mem_support
    have hyC : y ∈ pivotDeletedComp G T A v := hintern y hy_sup hy_ne_p
    have heT : e ∈ T.edges := by have := treePath_usesOnly T p v; rw [hpv] at this; exact this.1
    exact ⟨p, hp_sup, Finset.mem_filter.mpr ⟨hpA, y, hyC, e, heT, G.toMultigraph.edgeStep_symm hstep⟩, hintern⟩

/-- Every vertex `v : Fin G.n` is connected in `ownerEdgeSet` to a unique pivot `p ∈ pivotSetA`. -/
theorem exists_unique_owner (v : Fin G.n) :
    ∃! p : Fin G.n, p ∈ pivotSetA G T b ∧ ReachableIn G.toMultigraph (ownerEdgeSet G T (pivotSetA G T b)) v p := by
  classical
  let A := pivotSetA G T b
  suffices hex : ∃ p ∈ A, ReachableIn G.toMultigraph (ownerEdgeSet G T A) v p by
    obtain ⟨p, hpA, hpr⟩ := hex
    refine ⟨p, ⟨hpA, hpr⟩, fun q ⟨hqA, hqr⟩ => ?_⟩
    by_contra hne
    exact not_reachableIn_ownerEdgeSet_of_ne G T hqA hpA hne (reachableIn_trans (reachableIn_symm hqr) hpr)
  by_cases hvA : v ∈ A
  · exact ⟨v, hvA, reachableIn_refl _ v⟩
  · -- `v ∉ A`: find pivot neighbors of `C(v)`. Since `A` is nonempty, `compPivotNeighbors` is nonempty!
    obtain ⟨q₀, hq₀A⟩ := pivotSetA_nonempty G T b
    obtain ⟨p₁, _, hp₁_nbr, hp₁_int⟩ := exists_first_pivot_on_treePath G T hvA hq₀A
    have hp₁A : p₁ ∈ A := (Finset.mem_filter.mp hp₁_nbr).1
    have hcard_le2 : (compPivotNeighbors G T A v).card ≤ 2 :=
      compPivotNeighbors_card_le_two G T b hvA
    -- Helper: for any `p ∈ compPivotNeighbors v`, every edge `e` on `treePath T v p` has an endpoint in `C(v)`!
    have hvp_endpoints : ∀ {p : Fin G.n}, p ∈ compPivotNeighbors G T A v →
        (∀ z ∈ (treePath T v p).support, z ≠ p → z ∈ pivotDeletedComp G T A v) →
        ∀ e ∈ (treePath T v p).edgeList, G.u e ∈ pivotDeletedComp G T A v ∨ G.v e ∈ pivotDeletedComp G T A v := by
      intro p _ hint e he
      have haux : ∀ {a c : Fin G.n} (w : G.toMultigraph.Walk a c) {f : Fin G.m},
          w.support.Nodup → f ∈ w.edgeList →
          (∀ z ∈ w.support, z ≠ c → z ∈ pivotDeletedComp G T A v) →
          G.u f ∈ pivotDeletedComp G T A v ∨ G.v f ∈ pivotDeletedComp G T A v := by
        intro a c w f hnd hf hdom
        induction w with
        | nil _ => simp [Multigraph.Walk.edgeList] at hf
        | cons e' hst rest ih =>
          rename_i a₀ b₀ c₀
          simp only [Multigraph.Walk.edgeList, List.mem_cons] at hf
          rcases hf with rfl | hf'
          · have ha_ne_c : a₀ ≠ c₀ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ rest.last_mem_support)
            have haC := hdom a₀ (Multigraph.Walk.head_mem_support _) ha_ne_c
            rcases hst with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact Or.inl haC
            · exact Or.inr haC
          · exact ih (List.nodup_cons.mp hnd).2 hf' (fun z hz => hdom z (List.mem_cons_of_mem _ hz))
      exact haux (treePath T v p) (treePath_nodup T v p) he hint
    -- Case split: does `treePath T v p₁` avoid `cutEdgeSet G T A`?
    by_cases hcut : ∀ e ∈ (treePath T v p₁).edgeList, e ∉ cutEdgeSet G T A
    · refine ⟨p₁, hp₁A, treePath T v p₁, (walkUsesOnly_iff_mem_edgeList _ _).mpr fun e he => ?_⟩
      exact Finset.mem_sdiff.mpr ⟨(walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T v p₁) e he, hcut e he⟩
    · push Not at hcut
      obtain ⟨eStar, heStar_vp1, heStar_cut⟩ := hcut
      obtain ⟨heStarT, r₁, r₂, hrne, hcorr, rfl⟩ := Finset.mem_filter.mp heStar_cut
      have heStar_inc := hvp_endpoints hp₁_nbr hp₁_int _ heStar_vp1
      have ⟨hr1_nbr, hr2_nbr⟩ :=
        corridor_endpoints_in_compPivotNeighbors G T hvA hcorr (corridorCutEdge_spec G T r₁ r₂ hrne).1 heStar_inc
      -- Since `compPivotNeighbors` has `≤ 2` elements and contains `r₁ ≠ r₂`, it equals `{r₁, r₂}`!
      have hnbr_eq : compPivotNeighbors G T A v = {r₁, r₂} := by
        have hsub : ({r₁, r₂} : Finset (Fin G.n)) ⊆ compPivotNeighbors G T A v := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hr1_nbr; exact hr2_nbr
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hrne]; exact hcard_le2)).symm
      -- `eStar` separates `r₁` and `r₂` across `fundamentalCut T eStar`, so `v` is on the same side as one of `r₁, r₂`!
      have hsep := treePath_edge_separates T (corridorCutEdge_spec G T r₁ r₂ hrne).1
      -- Pick `p_own ∈ {r₁, r₂}` on the SAME side of `eStar` as `v`!
      obtain ⟨p_own, hp_own_eq, hp_own_same⟩ :
          ∃ p_own : Fin G.n, (p_own = r₁ ∨ p_own = r₂) ∧
            corridorCutEdge G T r₁ r₂ hrne ∉ (treePath T v p_own).edgeList := by
        by_cases hvF : v ∈ fundamentalCut T (corridorCutEdge G T r₁ r₂ hrne)
        · rcases hsep with ⟨hr1F, hr2F⟩ | ⟨hr1F, hr2F⟩
          · refine ⟨r₁, Or.inl rfl, ?_⟩
            rw [mem_treePath_edgeList_iff_separates T heStarT v r₁]
            rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact h2 hr1F; exact h1 hvF
          · refine ⟨r₂, Or.inr rfl, ?_⟩
            rw [mem_treePath_edgeList_iff_separates T heStarT v r₂]
            rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact h2 hr2F; exact h1 hvF
        · rcases hsep with ⟨hr1F, hr2F⟩ | ⟨hr1F, hr2F⟩
          · refine ⟨r₂, Or.inr rfl, ?_⟩
            rw [mem_treePath_edgeList_iff_separates T heStarT v r₂]
            rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hvF h1; exact hr2F h2
          · refine ⟨r₁, Or.inl rfl, ?_⟩
            rw [mem_treePath_edgeList_iff_separates T heStarT v r₁]
            rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hvF h1; exact hr1F h2
      have hp_own_A : p_own ∈ A := by rcases hp_own_eq with rfl | rfl; exact hcorr.1; exact hcorr.2.1
      obtain ⟨p', hp'_sup, hp'_nbr, hp'_int⟩ := exists_first_pivot_on_treePath G T hvA hp_own_A
      have hp'_eq : p' = p_own := by
        by_contra hne'
        rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hp'_nbr
        have hsp := treePath_split T hp'_sup
        have he_in : corridorCutEdge G T r₁ r₂ hrne ∈ (treePath T p' p_own).edgeList := by
          rcases hp_own_eq with h1 | h1 <;> rcases hp'_nbr with h2 | h2
          · exact absurd (h2.trans h1.symm) hne'
          · rw [h1, h2, ← treePath_reverse T r₁ r₂, walk_edgeList_reverse_mem]
            exact (corridorCutEdge_spec G T r₁ r₂ hrne).1
          · rw [h1, h2]; exact (corridorCutEdge_spec G T r₁ r₂ hrne).1
          · exact absurd (h2.trans h1.symm) hne'
        exact hp_own_same (by rw [← hsp, walk_edgeList_append]; exact List.mem_append_right _ he_in)
      subst hp'_eq
      refine ⟨p', hp_own_A, treePath T v p', (walkUsesOnly_iff_mem_edgeList _ _).mpr fun f hf => ?_⟩
      refine Finset.mem_sdiff.mpr ⟨(walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T v p') f hf, ?_⟩
      intro hf_cut
      obtain ⟨hfT, s₁, s₂, hsne, hscorr, rfl⟩ := Finset.mem_filter.mp hf_cut
      have hf_inc := hvp_endpoints hp'_nbr hp'_int _ hf
      have ⟨hs1_nbr, hs2_nbr⟩ :=
        corridor_endpoints_in_compPivotNeighbors G T hvA hscorr (corridorCutEdge_spec G T s₁ s₂ hsne).1 hf_inc
      rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hs1_nbr hs2_nbr
      have hfeq : corridorCutEdge G T s₁ s₂ hsne = corridorCutEdge G T r₁ r₂ hrne := by
        rcases hs1_nbr with h1 | h1 <;> rcases hs2_nbr with h2 | h2
        · exact absurd (h1.trans h2.symm) hsne
        · subst h1; subst h2; rfl
        · subst h1; subst h2; exact corridorCutEdge_symm G T s₁ s₂ hsne
        · exact absurd (h1.trans h2.symm) hsne
      exact hp_own_same (hfeq ▸ hf)

/-- The unique owner pivot `p(v) ∈ pivotSetA` of vertex `v`. -/
noncomputable def ownerOf (v : Fin G.n) : Fin G.n :=
  (exists_unique_owner G T b v).choose

theorem ownerOf_mem_A (v : Fin G.n) : ownerOf G T b v ∈ pivotSetA G T b :=
  (exists_unique_owner G T b v).choose_spec.1.1

theorem ownerOf_reachable (v : Fin G.n) :
    ReachableIn G.toMultigraph (ownerEdgeSet G T (pivotSetA G T b)) v (ownerOf G T b v) :=
  (exists_unique_owner G T b v).choose_spec.1.2

theorem ownerOf_eq_of_reachable {v p : Fin G.n} (hp : p ∈ pivotSetA G T b)
    (hr : ReachableIn G.toMultigraph (ownerEdgeSet G T (pivotSetA G T b)) v p) :
    ownerOf G T b v = p :=
  ((exists_unique_owner G T b v).choose_spec.2 p ⟨hp, hr⟩).symm

theorem ownerOf_self_of_mem_A {p : Fin G.n} (hp : p ∈ pivotSetA G T b) :
    ownerOf G T b p = p :=
  ownerOf_eq_of_reachable G T b hp (reachableIn_refl _ p)

theorem ownerOf_eq_iff_reachable (x y : Fin G.n) :
    ownerOf G T b x = ownerOf G T b y ↔
      ReachableIn G.toMultigraph (ownerEdgeSet G T (pivotSetA G T b)) x y := by
  constructor
  · intro heq
    have h1 := ownerOf_reachable G T b x
    have h2 := ownerOf_reachable G T b y
    rw [heq] at h1
    exact reachableIn_trans h1 (reachableIn_symm h2)
  · intro hr
    exact ownerOf_eq_of_reachable G T b (ownerOf_mem_A G T b y)
      (reachableIn_trans hr (ownerOf_reachable G T b y))

/-- Every vertex on `treePath T v (ownerOf v)` except `ownerOf v` lies in `pivotDeletedComp v`. -/
theorem owner_treePath_internal_in_comp {v : Fin G.n} (hv : v ∉ pivotSetA G T b) :
    ∀ z ∈ (treePath T v (ownerOf G T b v)).support,
      z ≠ ownerOf G T b v → z ∈ pivotDeletedComp G T (pivotSetA G T b) v := by
  classical
  let A := pivotSetA G T b
  let p := ownerOf G T b v
  have hpA : p ∈ A := ownerOf_mem_A G T b v
  have hr : ReachableIn G.toMultigraph (ownerEdgeSet G T A) v p := ownerOf_reachable G T b v
  -- No other pivot `q ∈ A` can lie on `treePath T v p`, otherwise `q` and `p` would be connected in `ownerEdgeSet`!
  intro z hz hzp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun w hw hwA => ?_⟩
  have hsp1 := treePath_split T hz
  have hw_vp : w ∈ (treePath T v p).support := by
    rw [← hsp1, walk_support_append_mem]; exact Or.inl hw
  -- Since `ReachableIn ownerEdgeSet v p`, `treePath T v p` uses only `ownerEdgeSet`!
  obtain ⟨wk, hwk⟩ := hr
  have htp_own : WalkUsesOnly (ownerEdgeSet G T A) (treePath T v p) := by
    rw [walkUsesOnly_iff_mem_edgeList]
    intro e he
    have he_wk := treePath_edgeList_subset_of_walk T wk (walkUsesOnly_mono Finset.sdiff_subset hwk) he
    exact (walkUsesOnly_iff_mem_edgeList _ wk).mp hwk e he_wk
  have hsp_w := treePath_split T hw_vp
  have hwp_own : WalkUsesOnly (ownerEdgeSet G T A) (treePath T w p) :=
    ((walkUsesOnly_append _ _).mp (hsp_w ▸ htp_own)).2
  have hwp_eq : w = p := by
    by_contra hne
    exact not_reachableIn_ownerEdgeSet_of_ne G T hwA hpA hne ⟨treePath T w p, hwp_own⟩
  subst hwp_eq
  -- Now `w` (= `p`) lies on `treePath T v z`, while `z` lies on `treePath T v p` with `z ≠ p`: contradicts `Nodup`!
  have hnd := treePath_nodup T v p
  rw [← hsp1] at hnd
  have hdup : ∀ {a₁ a₂ a₃ : Fin G.n} (p₁ : G.toMultigraph.Walk a₁ a₂)
      (p₂ : G.toMultigraph.Walk a₂ a₃),
      (p₁.append p₂).support.Nodup → a₃ ∈ p₁.support → a₂ = a₃ := by
    intro a₁ a₂ a₃ p₁ p₂ hnp ha3
    induction p₁ with
    | nil _ => simp only [Multigraph.Walk.support, List.mem_singleton] at ha3; exact ha3.symm
    | cons _ _ r ih =>
      simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnp
      simp only [Multigraph.Walk.support, List.mem_cons] at ha3
      rcases ha3 with rfl | har
      · exfalso; exact hnp.1 ((walk_support_append_mem r p₂ a₃).mpr (Or.inr p₂.last_mem_support))
      · exact ih p₂ hnp.2 har
  exact hzp (hdup (treePath T v z) (treePath T z p) hnd hw)

/-- Hop bound: `(treePath T v (ownerOf v)).edges ≤ b` (hence `≤ b + 1 = h`). -/
theorem owner_treePath_edges_le (hb : 1 ≤ b) (v : Fin G.n) :
    (treePath T v (ownerOf G T b v)).edges ≤ b := by
  classical
  set A := pivotSetA G T b
  by_cases hvA : v ∈ A
  · rw [ownerOf_self_of_mem_A G T b hvA, treePath_self]; simp [Multigraph.Walk.edges]
  · set p := ownerOf G T b v
    have hsub : (treePath T v p).support.toFinset ⊆ insert p (pivotDeletedComp G T A v) := by
      intro z hz
      have hz' := List.mem_toFinset.mp hz
      by_cases hzp : z = p
      · exact Finset.mem_insert.mpr (Or.inl hzp)
      · exact Finset.mem_insert_of_mem (owner_treePath_internal_in_comp G T b hvA z hz' hzp)
    have hcard : (treePath T v p).support.length ≤ (pivotDeletedComp G T A v).card + 1 := by
      rw [← List.toFinset_card_of_nodup (treePath_nodup T v p)]
      calc (treePath T v p).support.toFinset.card
          ≤ (insert p (pivotDeletedComp G T A v)).card := Finset.card_le_card hsub
        _ ≤ (pivotDeletedComp G T A v).card + 1 := Finset.card_insert_le _ _
    have hlen := (treePath T v p).support_length
    have hlt : (pivotDeletedComp G T A v).card < b := pivotDeletedComp_card_lt G T b hb hvA
    omega

/-- **Lemma 5.3 (`lem:anypivot`)**: For every vertex `v` and every pivot `q ∈ A`,
the owner bottleneck `r_v = b_T T v (owner v)` is at most `b_T T v q`. -/
theorem anypivot_bottleneck_le (v : Fin G.n) {q : Fin G.n} (hq : q ∈ pivotSetA G T b) :
    b_T T v (ownerOf G T b v) ≤ b_T T v q := by
  classical
  set A := pivotSetA G T b
  set p := ownerOf G T b v
  by_cases hvA : v ∈ A
  · have hp_eq : p = v := ownerOf_self_of_mem_A G T b hvA
    rw [hp_eq, b_T_self]; exact b_T_nonneg T v q
  · by_cases hp_in : p ∈ (treePath T v q).support
    · exact (b_T_le_of_mem_treePath T hp_in).1
    · obtain ⟨q', hq'_sup, hq'_nbr, hq'_int⟩ := exists_first_pivot_on_treePath G T hvA hq
      have hq'A : q' ∈ A := (Finset.mem_filter.mp hq'_nbr).1
      have hq'_ne_p : q' ≠ p := fun h => hp_in (h ▸ hq'_sup)
      have hvp_ne : p ≠ v := fun h => hvA (h ▸ ownerOf_mem_A G T b v)
      have hcorr : IsCorridor G T A p q' := by
        refine ⟨ownerOf_mem_A G T b v, hq'A, hq'_ne_p.symm, fun z hz hzA => ?_⟩
        rcases treePath_mem_support_of_append T p v q' z hz with h1 | h2
        · by_cases hzp : z = p
          · exact Or.inl hzp
          · rw [← treePath_reverse T v p, walk_support_reverse_mem] at h1
            have hzC := owner_treePath_internal_in_comp G T b hvA z h1 hzp
            exact absurd hzA ((Finset.mem_filter.mp hzC).2 z (treePath T v z).last_mem_support)
        · by_cases hzq' : z = q'
          · exact Or.inr hzq'
          · have hzC := hq'_int z h2 hzq'
            exact absurd hzA ((Finset.mem_filter.mp hzC).2 z (treePath T v z).last_mem_support)
      let eStar := corridorCutEdge G T p q' hcorr.2.2.1
      have heStar_spec := corridorCutEdge_spec G T p q' hcorr.2.2.1
      have heStar_cut : eStar ∈ cutEdgeSet G T A :=
        Finset.mem_filter.mpr ⟨heStar_spec.2.1, p, q', hcorr.2.2.1, hcorr, rfl⟩
      have heStar_not_vp : eStar ∉ (treePath T v p).edgeList := by
        obtain ⟨wk, hwk⟩ := ownerOf_reachable G T b v
        intro hm
        have hm' := treePath_edgeList_subset_of_walk T wk (walkUsesOnly_mono Finset.sdiff_subset hwk) hm
        exact (Finset.mem_sdiff.mp ((walkUsesOnly_iff_mem_edgeList _ wk).mp hwk eStar hm')).2 heStar_cut
      have heStar_vq' : eStar ∈ (treePath T v q').edgeList := by
        have hsep_pq := treePath_edge_separates T heStar_spec.1
        rw [mem_treePath_edgeList_iff_separates T heStar_spec.2.1 v p] at heStar_not_vp
        rw [mem_treePath_edgeList_iff_separates T heStar_spec.2.1 v q']
        rcases hsep_pq with ⟨hpF, hqF⟩ | ⟨hpF, hqF⟩
        · have hvF : v ∈ fundamentalCut T eStar := by
            by_contra hvnot; exact heStar_not_vp (Or.inr ⟨hvnot, hpF⟩)
          exact Or.inl ⟨hvF, hqF⟩
        · have hvF : v ∉ fundamentalCut T eStar := fun hvmem => heStar_not_vp (Or.inl ⟨hvmem, hpF⟩)
          exact Or.inr ⟨hvF, hqF⟩
      obtain ⟨a, ha_end⟩ : ∃ a : Fin G.n, a = G.u eStar ∨ a = G.v eStar :=
        ⟨G.u eStar, Or.inl rfl⟩
      have hmem_end : ∀ {x₁ x₂ : Fin G.n}, eStar ∈ (treePath T x₁ x₂).edgeList →
          a ∈ (treePath T x₁ x₂).support := by
        intro x₁ x₂ hm
        have haux : ∀ {c₁ c₂ : Fin G.n} (w : G.toMultigraph.Walk c₁ c₂),
            eStar ∈ w.edgeList → G.u eStar ∈ w.support ∧ G.v eStar ∈ w.support := by
          intro c₁ c₂ w hw
          induction w with
          | nil _ => simp [Multigraph.Walk.edgeList] at hw
          | cons e' hst r ih =>
            simp only [Multigraph.Walk.edgeList, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ r.head_mem_support⟩
              · exact ⟨List.mem_cons_of_mem _ r.head_mem_support, List.mem_cons_self⟩
            · obtain ⟨hu, hv⟩ := ih hw'
              exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
        obtain ⟨hu, hv⟩ := haux (treePath T x₁ x₂) hm
        rcases ha_end with rfl | rfl; exact hu; exact hv
      have ha_vq' : a ∈ (treePath T v q').support := hmem_end heStar_vq'
      have ha_pq' : a ∈ (treePath T p q').support := hmem_end heStar_spec.1
      have h1 : b_T T v a ≤ b_T T v q' := (b_T_le_of_mem_treePath T ha_vq').1
      have h2 : b_T T v q' ≤ b_T T v q := (b_T_le_of_mem_treePath T hq'_sup).1
      have h3 : b_T T a p ≤ b_T T p q' := by
        rw [b_T_comm T a p]; exact (b_T_le_of_mem_treePath T ha_pq').1
      have h4 : b_T T p q' ≤ b_T T v q' := by
        rw [← heStar_spec.2.2.1]
        exact walk_w_le_maxEdge_of_mem_edgeList (treePath T v q') heStar_vq'
      calc b_T T v p ≤ max (b_T T v a) (b_T T a p) := b_T_triangle T v a p
        _ ≤ b_T T v q := max_le (h1.trans h2) ((h3.trans h4).trans h2)

/-- For any two distinct pivots `p, q ∈ A`, `b_T T p q` equals the maximum of `G.w e` over
all `e ∈ cutEdgeSet G T A ∩ (treePath T p q).edgeList`. -/
theorem b_T_pivots_eq_max_cutEdge {p q : Fin G.n}
    (hp : p ∈ pivotSetA G T b) (hq : q ∈ pivotSetA G T b) (hne : p ≠ q) :
    ∃ e ∈ cutEdgeSet G T (pivotSetA G T b),
      e ∈ (treePath T p q).edgeList ∧ G.w e = b_T T p q := by
  classical
  let A := pivotSetA G T b
  have hgen : ∀ k (x y : Fin G.n), x ∈ A → y ∈ A → x ≠ y → (treePath T x y).edges ≤ k →
      ∃ e ∈ cutEdgeSet G T A, e ∈ (treePath T x y).edgeList ∧ G.w e = b_T T x y := by
    intro k
    induction k with
    | zero =>
      intro x y _ _ hxy h0
      cases h : treePath T x y with
      | nil _ => exact absurd rfl hxy
      | cons _ _ _ => rw [h] at h0; simp [Multigraph.Walk.edges] at h0
    | succ k ih =>
      intro x y hx hy hxy hle
      obtain ⟨z, hz_sup, hcorr⟩ := exists_corridor_prefix G T hx hy hxy
      let e₁ := corridorCutEdge G T x z hcorr.2.2.1
      have he₁_spec := corridorCutEdge_spec G T x z hcorr.2.2.1
      have he₁_cut : e₁ ∈ cutEdgeSet G T A :=
        Finset.mem_filter.mpr ⟨he₁_spec.2.1, x, z, hcorr.2.2.1, hcorr, rfl⟩
      have hsp := treePath_split T hz_sup
      by_cases hzy : z = y
      · subst hzy
        exact ⟨e₁, he₁_cut, he₁_spec.1, he₁_spec.2.2.1⟩
      · have hpos : 1 ≤ (treePath T x z).edges := by
          cases h : treePath T x z with
          | nil _ => exact absurd rfl hcorr.2.2.1
          | cons _ _ _ => simp [Multigraph.Walk.edges]
        have hed : (treePath T x y).edges = (treePath T x z).edges + (treePath T z y).edges := by
          rw [← hsp, walk_append_edges]
        obtain ⟨e₂, he₂_cut, he₂_zy, he₂_w⟩ := ih z y hcorr.2.1 hy hzy (by omega)
        have hmax : b_T T x y = max (b_T T x z) (b_T T z y) := by
          unfold b_T; rw [← hsp, walk_maxEdge_append]
        by_cases hcmp : b_T T x z ≤ b_T T z y
        · refine ⟨e₂, he₂_cut, by rw [← hsp, walk_edgeList_append]; exact List.mem_append_right _ he₂_zy, ?_⟩
          rw [hmax, max_eq_right hcmp, he₂_w]
        · refine ⟨e₁, he₁_cut, by rw [← hsp, walk_edgeList_append]; exact List.mem_append_left _ he₁_spec.1, ?_⟩
          rw [hmax, max_eq_left (le_of_not_ge hcmp), he₁_spec.2.2.1]
  exact hgen _ p q hp hq hne (le_refl _)

/-- **Definition 5.1 (`OwnerDecomp`)**: Bundled owner decomposition of a positive connected
graph `G` with MST `T` and separator size `b ≥ 1`, together with its induced pivot tree `T_A`
and reduced graph. Works uniformly for both the local (`b = (L N)^4`) and outer
(`b = min N ((L N)^64)`) scales. -/
structure OwnerDecomp (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) where
  hb : 1 ≤ b
  A : Finset (Fin G.n)
  A_nonempty : A.Nonempty
  A_card_le : A.card ≤ 2 * (1 + G.n / b)
  cutEdges : Finset (Fin G.m)
  cutEdges_sub : cutEdges ⊆ T.edges
  owner : Fin G.n → Fin G.n
  radiusDist : Fin G.n → ℝ
  radiusDist_spec : ∀ v, radiusDist v = D_T T v (owner v)
  radiusMax : Fin G.n → ℝ
  radiusMax_spec : ∀ v, radiusMax v = b_T T v (owner v)
  owner_mem_A : ∀ v, owner v ∈ A
  owner_self_of_mem_A : ∀ p ∈ A, owner p = p
  owner_reachable : ∀ v, ReachableIn G.toMultigraph (T.edges \ cutEdges) v (owner v)
  owner_eq_iff : ∀ x y, owner x = owner y ↔ ReachableIn G.toMultigraph (T.edges \ cutEdges) x y
  comp_card_lt : ∀ x, x ∉ A → (pivotDeletedComp G T A x).card < b
  comp_pivot_neighbors_le : ∀ x, x ∉ A → (compPivotNeighbors G T A x).card ≤ 2
  owner_hops_le : ∀ v, (treePath T v (owner v)).edges ≤ b
  anypivot_le : ∀ v, ∀ q ∈ A, b_T T v (owner v) ≤ b_T T v q
  pivot_bottleneck_cutEdge : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    ∃ e ∈ cutEdges, e ∈ (treePath T p q).edgeList ∧ G.w e = b_T T p q
  corridor_cut_spec : ∀ e ∈ cutEdges, ∃ p ∈ A, ∃ q ∈ A,
    p ≠ q ∧ e ∈ (treePath T p q).edgeList ∧ G.w e = b_T T p q ∧
    ((owner (G.u e) = p ∧ owner (G.v e) = q) ∨ (owner (G.u e) = q ∧ owner (G.v e) = p))
  /-- The already computed word used to construct the decomposition. It survives
  proof-only changes of the mathematical index `b`. -/
  blockSizeWord : ℕ := b
  blockSizeWord_eq : blockSizeWord=b :=by rfl

namespace OwnerDecomp

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ} (D : OwnerDecomp G T b)

/-- Owner-path hop bound `h = b + 1`. -/
def h (_D : OwnerDecomp G T b) : ℕ := b + 1

/-- Owner tree distance `R_v = D_T(v, p(v))`. -/
def R (v : Fin G.n) : ℝ := D.radiusDist v

/-- Owner tree bottleneck `r_v = b_T(v, p(v))`. -/
def r (v : Fin G.n) : ℝ := D.radiusMax v

@[simp] theorem R_eq (v : Fin G.n) : D.R v = D_T T v (D.owner v) := D.radiusDist_spec v

@[simp] theorem r_eq (v : Fin G.n) : D.r v = b_T T v (D.owner v) := D.radiusMax_spec v

/-- Corridor bottleneck `σ(p, q) = b_T(p, q)` between pivots. -/
noncomputable def sigma (_D : OwnerDecomp G T b) (p q : Fin G.n) : ℝ := b_T T p q

theorem r_nonneg (v : Fin G.n) : 0 ≤ D.r v := by rw [r_eq]; exact b_T_nonneg T v (D.owner v)

theorem R_nonneg (v : Fin G.n) : 0 ≤ D.R v := by rw [R_eq]; exact D_T_nonneg T v (D.owner v)

theorem sigma_nonneg (p q : Fin G.n) : 0 ≤ D.sigma p q := b_T_nonneg T p q

theorem sigma_self (p : Fin G.n) : D.sigma p p = 0 := b_T_self T p

theorem sigma_comm (p q : Fin G.n) : D.sigma p q = D.sigma q p := b_T_comm T p q

theorem sigma_triangle (p q s : Fin G.n) : D.sigma p s ≤ max (D.sigma p q) (D.sigma q s) :=
  b_T_triangle T p q s

theorem R_le_h_mul_r (v : Fin G.n) : D.R v ≤ (D.h : ℝ) * D.r v := by
  rw [R_eq,r_eq]
  have h1 := D_T_le_edges_mul_b_T T v (D.owner v)
  have h2 : ((treePath T v (D.owner v)).edges : ℝ) ≤ (D.h : ℝ) := by
    have := D.owner_hops_le v
    unfold h; exact_mod_cast (by omega : (treePath T v (D.owner v)).edges ≤ b + 1)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (b_T_nonneg T v (D.owner v)))

theorem r_eq_zero_iff (v : Fin G.n) : D.r v = 0 ↔ v ∈ D.A := by
  rw [r_eq]
  constructor
  · intro hr0
    by_cases hvp : v = D.owner v
    · rw [hvp]; exact D.owner_mem_A v
    · exfalso
      have hne_list : (treePath T v (D.owner v)).edgeList ≠ [] := by
        have haux : ∀ {a c : Fin G.n} (w : G.toMultigraph.Walk a c), a ≠ c → w.edgeList ≠ [] := by
          intro a c w hac; cases w with | nil _ => exact absurd rfl hac | cons _ _ _ => simp [Multigraph.Walk.edgeList]
        exact haux (treePath T v (D.owner v)) hvp
      obtain ⟨e, _, hmax⟩ := walk_exists_edge_eq_maxEdge (treePath T v (D.owner v)) hne_list
      have hpos : 0 < G.w e := G.w_pos e
      change (treePath T v (D.owner v)).maxEdge = 0 at hr0
      linarith
  · intro hvA
    rw [D.owner_self_of_mem_A v hvA, b_T_self]

theorem r_pos_iff (v : Fin G.n) : 0 < D.r v ↔ v ∉ D.A := by
  constructor
  · intro hpos hvA; rw [(D.r_eq_zero_iff v).mpr hvA] at hpos; linarith
  · intro hnot
    have hnn := D.r_nonneg v
    rcases lt_or_eq_of_le hnn with h | h
    · exact h
    · exact absurd ((D.r_eq_zero_iff v).mp h.symm) hnot

/-- **Lemma 5.3 (`lem:anypivot`)** on `OwnerDecomp`. -/
theorem anypivot (v : Fin G.n) {q : Fin G.n} (hq : q ∈ D.A) :
    D.r v ≤ b_T T v q := by rw [r_eq]; exact D.anypivot_le v q hq

/-- **Lemma 5.2 (`lem:owners`), part 1 (Intercell edges)**:
For any intercell edge `e` (`owner x ≠ owner y`) in an MST `T`,
`r_x ≤ w e`, `r_y ≤ w e`, and `sigma (owner x) (owner y) ≤ w e`. -/
theorem intercell_bounds (hmst : T.IsMST) {x y : Fin G.n} {e : Fin G.m}
    (hstep : G.toMultigraph.EdgeStep x y e) (hne : D.owner x ≠ D.owner y) :
    D.r x ≤ G.w e ∧ D.r y ≤ G.w e ∧ D.sigma (D.owner x) (D.owner y) ≤ G.w e := by
  have hbt : b_T T x y ≤ G.w e := mst_bottleneck_le_edge hmst hstep
  have hsig : D.sigma (D.owner x) (D.owner y) ≤ b_T T x y := by
    obtain ⟨f, hf_cut, hf_pq, hf_w⟩ :=
      D.pivot_bottleneck_cutEdge (D.owner x) (D.owner_mem_A x) (D.owner y) (D.owner_mem_A y) hne
    have hfT : f ∈ T.edges := D.cutEdges_sub hf_cut
    -- `f` separates `owner x` and `owner y`, while `x` is on `owner x`'s side and `y` is on `owner y`'s side!
    have hsep_pq := treePath_edge_separates T hf_pq
    have hrx : ReachableIn G.toMultigraph (T.edges.erase f) x (D.owner x) :=
      reachableIn_mono (fun g hg => Finset.mem_erase.mpr
        ⟨fun hgf => (Finset.mem_sdiff.mp hg).2 (hgf ▸ hf_cut), (Finset.mem_sdiff.mp hg).1⟩)
        (D.owner_reachable x)
    have hry : ReachableIn G.toMultigraph (T.edges.erase f) y (D.owner y) :=
      reachableIn_mono (fun g hg => Finset.mem_erase.mpr
        ⟨fun hgf => (Finset.mem_sdiff.mp hg).2 (hgf ▸ hf_cut), (Finset.mem_sdiff.mp hg).1⟩)
        (D.owner_reachable y)
    have hx_iff : x ∈ fundamentalCut T f ↔ D.owner x ∈ fundamentalCut T f := by
      simp only [mem_fundamentalCut_iff]
      exact ⟨fun h => reachableIn_trans h hrx, fun h => reachableIn_trans h (reachableIn_symm hrx)⟩
    have hy_iff : y ∈ fundamentalCut T f ↔ D.owner y ∈ fundamentalCut T f := by
      simp only [mem_fundamentalCut_iff]
      exact ⟨fun h => reachableIn_trans h hry, fun h => reachableIn_trans h (reachableIn_symm hry)⟩
    have hf_xy : f ∈ (treePath T x y).edgeList := by
      rw [mem_treePath_edgeList_iff_separates T hfT x y]
      tauto
    unfold sigma
    rw [← hf_w]
    exact walk_w_le_maxEdge_of_mem_edgeList (treePath T x y) hf_xy
  have hrx_le : ∀ a c : Fin G.n, D.owner a ≠ D.owner c → D.r a ≤ b_T T a c := by
    intro a c hac
    by_cases hp_in : D.owner a ∈ (treePath T a c).support
    · simpa only [r_eq] using (b_T_le_of_mem_treePath T hp_in).1
    · -- Since `owner a ≠ owner c`, `treePath T a c` must cross some cut edge `f ∈ cutEdges`!
      -- Wait: if no edge on `treePath T a c` were in `cutEdges`, then `ReachableIn (T.edges \ cutEdges) a c`,
      -- contradicting `owner a ≠ owner c`!
      have hex_cut : ∃ f ∈ (treePath T a c).edgeList, f ∈ D.cutEdges := by
        by_contra hno; push Not at hno
        have hr : ReachableIn G.toMultigraph (T.edges \ D.cutEdges) a c :=
          ⟨treePath T a c, (walkUsesOnly_iff_mem_edgeList _ _).mpr fun f hf =>
            Finset.mem_sdiff.mpr ⟨(walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T a c) f hf, hno f hf⟩⟩
        exact hac ((D.owner_eq_iff a c).mpr hr)
      -- Find the FIRST cut edge `f` on `(treePath T a c).edgeList ∩ D.cutEdges` such that the prefix up to `f` avoids `D.cutEdges`:
      have hfirst : ∀ {x₀ y₀ : Fin G.n} (w : G.toMultigraph.Walk x₀ y₀),
          WalkUsesOnly T.edges w →
          (∃ f ∈ w.edgeList, f ∈ D.cutEdges) →
          ∃ f ∈ w.edgeList, f ∈ D.cutEdges ∧
            ∃ z ∈ w.support, (z = G.u f ∨ z = G.v f) ∧
              ReachableIn G.toMultigraph (T.edges \ D.cutEdges) x₀ z := by
        intro x₀ y₀ w hw hex
        induction w with
        | nil _ => obtain ⟨_, hf, _⟩ := hex; simp [Multigraph.Walk.edgeList] at hf
        | cons e' hst rest ih =>
          rename_i a₀ b₀ c₀
          by_cases he'c : e' ∈ D.cutEdges
          · refine ⟨e', List.mem_cons_self, he'c, a₀, Multigraph.Walk.head_mem_support _, ?_, reachableIn_refl _ a₀⟩
            rcases hst with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
          · have hex' : ∃ f ∈ rest.edgeList, f ∈ D.cutEdges := by
              obtain ⟨f, hf, hfc⟩ := hex
              simp only [Multigraph.Walk.edgeList, List.mem_cons] at hf
              rcases hf with rfl | hf'
              · exact absurd hfc he'c
              · exact ⟨f, hf', hfc⟩
            obtain ⟨f, hf_r, hfc, z, hz_r, hze, hrz⟩ := ih hw.2 hex'
            refine ⟨f, List.mem_cons_of_mem _ hf_r, hfc, z, List.mem_cons_of_mem _ hz_r, hze, ?_⟩
            exact reachableIn_trans
              (reachableIn_of_edge (Finset.mem_sdiff.mpr ⟨hw.1, he'c⟩) hst) hrz
      obtain ⟨f₀, hf₀_ac, hf₀_cut, z, hz_ac, hz_end, hrz⟩ :=
        hfirst (treePath T a c) (treePath_usesOnly T a c) hex_cut
      have hz_own : D.owner z = D.owner a := ((D.owner_eq_iff z a).mpr (reachableIn_symm hrz))
      obtain ⟨q₁, hq₁A, q₂, hq₂A, hqne, hf₀_q12, hf₀_w, hor'⟩ := D.corridor_cut_spec f₀ hf₀_cut
      -- `z` is an endpoint of `f₀`, so `z ∈ (treePath T q₁ q₂).support` and `D.owner z ∈ {q₁, q₂}`!
      have hz_q12 : z ∈ (treePath T q₁ q₂).support := by
        have haux : ∀ {c₁ c₂ : Fin G.n} (w : G.toMultigraph.Walk c₁ c₂),
            f₀ ∈ w.edgeList → G.u f₀ ∈ w.support ∧ G.v f₀ ∈ w.support := by
          intro c₁ c₂ w hw
          induction w with
          | nil _ => simp [Multigraph.Walk.edgeList] at hw
          | cons e' hst r ih =>
            simp only [Multigraph.Walk.edgeList, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ r.head_mem_support⟩
              · exact ⟨List.mem_cons_of_mem _ r.head_mem_support, List.mem_cons_self⟩
            · obtain ⟨hu, hv⟩ := ih hw'
              exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
        obtain ⟨hu, hv⟩ := haux (treePath T q₁ q₂) hf₀_q12
        rcases hz_end with rfl | rfl; exact hu; exact hv
      have hza_le : b_T T z (D.owner a) ≤ b_T T q₁ q₂ := by
        have hmem_o : D.owner a = q₁ ∨ D.owner a = q₂ := by
          rw [← hz_own]
          rcases hz_end with rfl | rfl <;> rcases hor' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr h1
          · exact Or.inr h2
          · exact Or.inl h2
        rcases hmem_o with heq | heq
        · rw [heq, b_T_comm]; exact (b_T_le_of_mem_treePath T hz_q12).1
        · rw [heq]; exact (b_T_le_of_mem_treePath T hz_q12).2
      have h1 : b_T T a z ≤ b_T T a c := (b_T_le_of_mem_treePath T hz_ac).1
      have h2 : b_T T q₁ q₂ ≤ b_T T a c := by
        rw [← hf₀_w]; exact walk_w_le_maxEdge_of_mem_edgeList (treePath T a c) hf₀_ac
      calc D.r a = b_T T a (D.owner a) := D.r_eq a
        _ ≤ max (b_T T a z) (b_T T z (D.owner a)) := b_T_triangle T a z (D.owner a)
        _ ≤ b_T T a c := max_le h1 (hza_le.trans h2)
  refine ⟨(hrx_le x y hne).trans hbt, ?_, hsig.trans hbt⟩
  have hry := hrx_le y x hne.symm
  rw [b_T_comm T y x] at hry
  exact hry.trans hbt

/-- **Lemma 5.2 (`lem:owners`), part 2 (Intracell radius-change edges)**:
For an intracell edge `e` with `r_x ≠ r_y`, both `r_x ≤ w e` and `r_y ≤ w e`. -/
theorem intracell_diff_r_bounds (hmst : T.IsMST) {x y : Fin G.n} {e : Fin G.m}
    (hstep : G.toMultigraph.EdgeStep x y e) (hsame : D.owner x = D.owner y)
    (hdiff : D.r x ≠ D.r y) :
    D.r x ≤ G.w e ∧ D.r y ≤ G.w e := by
  have hbt : b_T T x y ≤ G.w e := mst_bottleneck_le_edge hmst hstep
  have htx : D.r x ≤ max (b_T T x y) (D.r y) := by
    simp only [r_eq]; rw [hsame]; exact b_T_triangle T x y (D.owner y)
  have hty : D.r y ≤ max (b_T T x y) (D.r x) := by
    simp only [r_eq]; rw [← hsame, b_T_comm T x y]; exact b_T_triangle T y x (D.owner x)
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · have hy_le : D.r y ≤ b_T T x y := by
      rcases le_total (b_T T x y) (D.r x) with h | h
      · rw [max_eq_right h] at hty; linarith
      · rw [max_eq_left h] at hty; exact hty
    exact ⟨(le_of_lt hlt).trans (hy_le.trans hbt), hy_le.trans hbt⟩
  · have hx_le : D.r x ≤ b_T T x y := by
      rcases le_total (b_T T x y) (D.r y) with h | h
      · rw [max_eq_right h] at htx; linarith
      · rw [max_eq_left h] at htx; exact htx
    exact ⟨hx_le.trans hbt, (le_of_lt hgt).trans (hx_le.trans hbt)⟩

/-- Combined change-of-radius bound (intercell or intracell): whenever `r_x ≠ r_y`,
both `r_x ≤ w e` and `r_y ≤ w e`. -/
theorem diff_r_bounds (hmst : T.IsMST) {x y : Fin G.n} {e : Fin G.m}
    (hstep : G.toMultigraph.EdgeStep x y e) (hdiff : D.r x ≠ D.r y) :
    D.r x ≤ G.w e ∧ D.r y ≤ G.w e := by
  by_cases hsame : D.owner x = D.owner y
  · exact D.intracell_diff_r_bounds hmst hstep hsame hdiff
  · have h := D.intercell_bounds hmst hstep hsame
    exact ⟨h.1, h.2.1⟩

/-- **Lemma 5.2 (`lem:owners`), part 3 (Reduced-graph upper bound)**:
Every edge `e` satisfying `w e ≤ D_T T x y` (in particular every edge in `reducedGraph G T`)
obeys `w e ≤ h * (r_x + r_y) + N * sigma (owner x) (owner y)`. -/
theorem edge_le_of_le_D_T {x y : Fin G.n} {e : Fin G.m}
    (hle : G.w e ≤ D_T T x y) :
    G.w e ≤ (D.h : ℝ) * (D.r x + D.r y) + (G.n : ℝ) * D.sigma (D.owner x) (D.owner y) := by
  have htri1 := D_T_triangle T x (D.owner x) y
  have htri2 := D_T_triangle T (D.owner x) (D.owner y) y
  have hRx := D.R_le_h_mul_r x
  have hRy := D.R_le_h_mul_r y
  have hRy' : D_T T (D.owner y) y = D.R y := by rw [R_eq]; exact D_T_comm T (D.owner y) y
  have hpq := D_T_le_n_mul_b_T T (D.owner x) (D.owner y)
  simp only [R_eq] at hRx hRy hRy'
  unfold sigma at *
  linarith

end OwnerDecomp

/-- Canonical owner decomposition for any `PosGraph G`, spanning tree `T`, and `b ≥ 1`. -/
noncomputable def mkOwnerDecomp (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b) : OwnerDecomp G T b where
  hb := hb
  A := pivotSetA G T b
  A_nonempty := pivotSetA_nonempty G T b
  A_card_le := pivotSetA_card_le G T b hb
  cutEdges := cutEdgeSet G T (pivotSetA G T b)
  cutEdges_sub := cutEdgeSet_subset G T (pivotSetA G T b)
  owner := ownerOf G T b
  radiusDist := fun v => D_T T v (ownerOf G T b v)
  radiusDist_spec := fun _ => rfl
  radiusMax := fun v => b_T T v (ownerOf G T b v)
  radiusMax_spec := fun _ => rfl
  owner_mem_A := ownerOf_mem_A G T b
  owner_self_of_mem_A := fun _ hp => ownerOf_self_of_mem_A G T b hp
  owner_reachable := ownerOf_reachable G T b
  owner_eq_iff := ownerOf_eq_iff_reachable G T b
  comp_card_lt := fun _ hx => pivotDeletedComp_card_lt G T b hb hx
  comp_pivot_neighbors_le := fun _ hx => compPivotNeighbors_card_le_two G T b hx
  owner_hops_le := owner_treePath_edges_le G T b hb
  anypivot_le := fun v _ hq => anypivot_bottleneck_le G T b v hq
  pivot_bottleneck_cutEdge := fun _ hp _ hq hne => b_T_pivots_eq_max_cutEdge G T b hp hq hne
  corridor_cut_spec := by
    classical
    intro e he
    obtain ⟨heT, p, q, hpq, hcorr, rfl⟩ := Finset.mem_filter.mp he
    have hsp := corridorCutEdge_spec G T p q hpq
    refine ⟨p, hcorr.1, q, hcorr.2.1, hpq, hsp.1, hsp.2.2.1, ?_⟩
    let eStar := corridorCutEdge G T p q hpq
    have hsep := treePath_edge_separates T hsp.1
    have huv_sup : G.u eStar ∈ (treePath T p q).support ∧ G.v eStar ∈ (treePath T p q).support := by
      have haux : ∀ {a c : Fin G.n} (w : G.toMultigraph.Walk a c),
          eStar ∈ w.edgeList → G.u eStar ∈ w.support ∧ G.v eStar ∈ w.support := by
        intro a c w hw
        induction w with
        | nil _ => simp [Multigraph.Walk.edgeList] at hw
        | cons e' hst r ih =>
          simp only [Multigraph.Walk.edgeList, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ r.head_mem_support⟩
            · exact ⟨List.mem_cons_of_mem _ r.head_mem_support, List.mem_cons_self⟩
          · obtain ⟨hu, hv⟩ := ih hw'
            exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
      exact haux (treePath T p q) hsp.1
    have hside_own : ∀ (z r₁ r₂ : Fin G.n) (hc : IsCorridor G T (pivotSetA G T b) r₁ r₂),
        z ∈ (treePath T r₁ r₂).support →
        eStar ∈ (treePath T r₁ r₂).edgeList →
        eStar = corridorCutEdge G T r₁ r₂ hc.2.2.1 →
        (z ∈ fundamentalCut T eStar ↔ r₁ ∈ fundamentalCut T eStar) →
        ownerOf G T b z = r₁ := by
      intro z r₁ r₂ hc hz_sup he_12 he_is_r12 hsame
      apply ownerOf_eq_of_reachable G T b hc.1
      have hspz := treePath_split T hz_sup
      have hnot_e : eStar ∉ (treePath T z r₁).edgeList := by
        rw [mem_treePath_edgeList_iff_separates T heT z r₁]; tauto
      refine ⟨treePath T z r₁, (walkUsesOnly_iff_mem_edgeList _ _).mpr fun f hf => ?_⟩
      refine Finset.mem_sdiff.mpr ⟨(walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T z r₁) f hf, ?_⟩
      intro hf_cut
      obtain ⟨hfT, s₁, s₂, hsne, hsc, rfl⟩ := Finset.mem_filter.mp hf_cut
      have hf_12 : corridorCutEdge G T s₁ s₂ hsne ∈ (treePath T r₁ r₂).edgeList := by
        rw [← hspz, walk_edgeList_append]
        exact List.mem_append_left _ (by rw [← treePath_reverse T z r₁, walk_edgeList_reverse_mem]; exact hf)
      by_cases hzm : z ∈ pivotSetA G T b
      · rcases hc.2.2.2 z hz_sup hzm with rfl | rfl
        · rw [treePath_self] at hf; simp [Multigraph.Walk.edgeList] at hf
        · have hsep12 := treePath_edge_separates T he_12
          tauto
      · have hintern_z : ∀ w ∈ (treePath T z r₁).support, w ≠ r₁ → w ∈ pivotDeletedComp G T (pivotSetA G T b) z := by
          intro w hw hwr1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun u hu huA => ?_⟩
          have hspw := treePath_split T hw
          have hu_zr1 : u ∈ (treePath T z r₁).support := by
            rw [← hspw, walk_support_append_mem]; exact Or.inl hu
          have hu_r1z : u ∈ (treePath T r₁ z).support := by
            rw [← treePath_reverse T z r₁, walk_support_reverse_mem]; exact hu_zr1
          have hu_12 : u ∈ (treePath T r₁ r₂).support := by
            rw [← hspz, walk_support_append_mem]; exact Or.inl hu_r1z
          rcases hc.2.2.2 u hu_12 huA with rfl | rfl
          · have hnd := treePath_nodup T z u; rw [← hspw] at hnd
            have hdup : ∀ {a₁ a₂ a₃ : Fin G.n} (p₁ : G.toMultigraph.Walk a₁ a₂)
                (p₂ : G.toMultigraph.Walk a₂ a₃),
                (p₁.append p₂).support.Nodup → a₃ ∈ p₁.support → a₂ = a₃ := by
              intro a₁ a₂ a₃ p₁ p₂ hnp ha3
              induction p₁ with
              | nil _ => simp only [Multigraph.Walk.support, List.mem_singleton] at ha3; exact ha3.symm
              | cons _ _ r ih =>
                simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnp
                simp only [Multigraph.Walk.support, List.mem_cons] at ha3
                rcases ha3 with rfl | har
                · exfalso; exact hnp.1 ((walk_support_append_mem r p₂ a₃).mpr (Or.inr p₂.last_mem_support))
                · exact ih p₂ hnp.2 har
            exact hwr1 (hdup (treePath T z w) (treePath T w u) hnd hu)
          · have hnd := treePath_nodup T r₁ u; rw [← hspz] at hnd
            have hdup : ∀ {a₁ a₂ a₃ : Fin G.n} (p₁ : G.toMultigraph.Walk a₁ a₂)
                (p₂ : G.toMultigraph.Walk a₂ a₃),
                (p₁.append p₂).support.Nodup → a₃ ∈ p₁.support → a₂ = a₃ := by
              intro a₁ a₂ a₃ p₁ p₂ hnp ha3
              induction p₁ with
              | nil _ => simp only [Multigraph.Walk.support, List.mem_singleton] at ha3; exact ha3.symm
              | cons _ _ r ih =>
                simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnp
                simp only [Multigraph.Walk.support, List.mem_cons] at ha3
                rcases ha3 with rfl | har
                · exfalso; exact hnp.1 ((walk_support_append_mem r p₂ a₃).mpr (Or.inr p₂.last_mem_support))
                · exact ih p₂ hnp.2 har
            have hz_eq := hdup (treePath T r₁ z) (treePath T z u) hnd hu_r1z
            exact hzm (hz_eq ▸ hc.2.1)
        have hf_inc : G.u (corridorCutEdge G T s₁ s₂ hsne) ∈ pivotDeletedComp G T (pivotSetA G T b) z ∨
            G.v (corridorCutEdge G T s₁ s₂ hsne) ∈ pivotDeletedComp G T (pivotSetA G T b) z := by
          have haux : ∀ {a c : Fin G.n} (w : G.toMultigraph.Walk a c) {g : Fin G.m},
              w.support.Nodup → g ∈ w.edgeList →
              (∀ y ∈ w.support, y ≠ c → y ∈ pivotDeletedComp G T (pivotSetA G T b) z) →
              G.u g ∈ pivotDeletedComp G T (pivotSetA G T b) z ∨
              G.v g ∈ pivotDeletedComp G T (pivotSetA G T b) z := by
            intro a c w g hnd hg hdom
            induction w with
            | nil _ => simp [Multigraph.Walk.edgeList] at hg
            | cons e' hst r ih =>
              rename_i a₀ b₀ c₀
              simp only [Multigraph.Walk.edgeList, List.mem_cons] at hg
              rcases hg with rfl | hg'
              · have ha_ne : a₀ ≠ c₀ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ r.last_mem_support)
                have haC := hdom a₀ (Multigraph.Walk.head_mem_support _) ha_ne
                rcases hst with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact Or.inl haC; exact Or.inr haC
              · exact ih (List.nodup_cons.mp hnd).2 hg' (fun y hy => hdom y (List.mem_cons_of_mem _ hy))
          exact haux (treePath T z r₁) (treePath_nodup T z r₁) hf hintern_z
        have ⟨hs1_n, hs2_n⟩ :=
          corridor_endpoints_in_compPivotNeighbors G T hzm hsc (corridorCutEdge_spec G T s₁ s₂ hsne).1 hf_inc
        have ⟨hr1_n, hr2_n⟩ :=
          corridor_endpoints_in_compPivotNeighbors G T hzm hc hf_12 hf_inc
        have hcard2 := compPivotNeighbors_card_le_two G T b hzm
        have hnbr_eq : compPivotNeighbors G T (pivotSetA G T b) z = {r₁, r₂} := by
          have hsub : ({r₁, r₂} : Finset (Fin G.n)) ⊆ compPivotNeighbors G T (pivotSetA G T b) z := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl; exact hr1_n; exact hr2_n
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hc.2.2.1]; exact hcard2)).symm
        rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at hs1_n hs2_n
        have hfeq : corridorCutEdge G T s₁ s₂ hsne = eStar := by
          rw [he_is_r12]
          rcases hs1_n with h1 | h1 <;> rcases hs2_n with h2 | h2
          · exact absurd (h1.trans h2.symm) hsne
          · subst h1; subst h2; rfl
          · subst h1; subst h2; exact corridorCutEdge_symm G T s₁ s₂ hsne
          · exact absurd (h1.trans h2.symm) hsne
        exact hnot_e (hfeq ▸ hf)
    rcases hsep with ⟨hpF, hqF⟩ | ⟨hpF, hqF⟩
    · left
      refine ⟨hside_own (G.u eStar) p q hcorr huv_sup.1 hsp.1 rfl
          ⟨fun _ => hpF, fun _ => u_mem_fundamentalCut T eStar⟩, ?_⟩
      exact hside_own (G.v eStar) q p (isCorridor_symm G T hcorr)
        (by rw [← treePath_reverse T p q, walk_support_reverse_mem]; exact huv_sup.2)
        (by rw [← treePath_reverse T p q, walk_edgeList_reverse_mem]; exact hsp.1)
        (corridorCutEdge_symm G T p q hpq)
        ⟨fun hv => absurd hv (v_notMem_fundamentalCut T heT), fun hq => absurd hq hqF⟩
    · right
      refine ⟨hside_own (G.u eStar) q p (isCorridor_symm G T hcorr)
          (by rw [← treePath_reverse T p q, walk_support_reverse_mem]; exact huv_sup.1)
          (by rw [← treePath_reverse T p q, walk_edgeList_reverse_mem]; exact hsp.1)
          (corridorCutEdge_symm G T p q hpq)
          ⟨fun _ => hqF, fun _ => u_mem_fundamentalCut T eStar⟩, ?_⟩
      exact hside_own (G.v eStar) p q hcorr huv_sup.2 hsp.1 rfl
        ⟨fun hv => absurd hv (v_notMem_fundamentalCut T heT), fun hp => absurd hp hpF⟩

end CorridorCuts

/-! ## Section 6: Induced Pivot Tree `T_A` and Constructive `buildOwnerDecomp` -/

section PivotTreeAndBuild

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}

/-- Two pivots `p, q ∈ D.A` are directly joined by a corridor edge `e ∈ D.cutEdges`
satisfying predicate `P : ℝ → Prop`. -/
def CorridorStep (D : OwnerDecomp G T b) (P : ℝ → Prop) (p q : Fin G.n) : Prop :=
  ∃ e ∈ D.cutEdges, P (G.w e) ∧
    ((D.owner (G.u e) = p ∧ D.owner (G.v e) = q) ∨
     (D.owner (G.u e) = q ∧ D.owner (G.v e) = p))

/-- Reachability in the induced pivot tree `T_A` using only corridor edges whose weight
satisfies `P`. -/
def PivotTreeReachable (D : OwnerDecomp G T b) (P : ℝ → Prop) : Fin G.n → Fin G.n → Prop :=
  Relation.ReflTransGen (CorridorStep D P)

theorem corridorStep_symm (D : OwnerDecomp G T b) {P : ℝ → Prop} {p q : Fin G.n}
    (h : CorridorStep D P p q) : CorridorStep D P q p := by
  obtain ⟨e, he, hP, hor⟩ := h
  exact ⟨e, he, hP, hor.symm⟩

theorem pivotTreeReachable_symm (D : OwnerDecomp G T b) {P : ℝ → Prop} {p q : Fin G.n}
    (h : PivotTreeReachable D P p q) : PivotTreeReachable D P q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (corridorStep_symm D hstep) ih

/-- **Induced Pivot Tree Bottleneck Characterization**:
For any downward-closed predicate `P : ℝ → Prop` with `P 0` (such as `(· ≤ W)` or `(· < W)`
for `W > 0`), two pivots `p, q ∈ D.A` are connected in `T_A` using corridors satisfying `P`
if and only if `P (D.sigma p q)`! -/
theorem pivotTreeReachable_iff_sigma (D : OwnerDecomp G T b) {P : ℝ → Prop}
    (hP0 : P 0) (hPdown : ∀ {a c : ℝ}, a ≤ c → P c → P a)
    {p q : Fin G.n} (hp : p ∈ D.A) (hq : q ∈ D.A) :
    PivotTreeReachable D P p q ↔ P (D.sigma p q) := by
  constructor
  · intro hr
    induction hr with
    | refl => rw [D.sigma_self]; exact hP0
    | @tail r s _ hstep ih =>
      obtain ⟨e, he_cut, hPe, hor⟩ := hstep
      obtain ⟨p₁, hp₁A, p₂, hp₂A, hpne, _, he_w, hor'⟩ := D.corridor_cut_spec e he_cut
      have hrs_eq : D.sigma r s = G.w e := by
        have hpair : (r = p₁ ∧ s = p₂) ∨ (r = p₂ ∧ s = p₁) := by
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hor' with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
          · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
          · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
          · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he_w.symm
        · rw [D.sigma_comm]; exact he_w.symm
      have htri := D.sigma_triangle p r s
      have hrA : r ∈ D.A := by
        rcases hor with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact D.owner_mem_A _
      have hmaxP : P (max (D.sigma p r) (D.sigma r s)) := by
        rcases le_total (D.sigma p r) (D.sigma r s) with hle | hle
        · rw [max_eq_right hle, hrs_eq]; exact hPe
        · rw [max_eq_left hle]; exact ih hrA
      exact hPdown htri hmaxP
  · intro hPsig
    -- Walk along `treePath T p q`: every edge is in `T.edges` with weight `≤ D.sigma p q`;
    -- non-cut edges preserve `D.owner`, and cut edges take a `CorridorStep D P`!
    have hwalk : ∀ {a c : Fin G.n} (w : G.toMultigraph.Walk a c),
        WalkUsesOnly T.edges w → P w.maxEdge →
        PivotTreeReachable D P (D.owner a) (D.owner c) := by
      intro a c w hw hPw
      induction w with
      | nil _ => exact Relation.ReflTransGen.refl
      | cons e hstep rest ih =>
        rename_i a₀ b₀ c₀
        have he_le : G.w e ≤ (Multigraph.Walk.cons e hstep rest).maxEdge := le_max_left _ _
        have hrest_le : rest.maxEdge ≤ (Multigraph.Walk.cons e hstep rest).maxEdge := le_max_right _ _
        have hrest := ih hw.2 (hPdown hrest_le hPw)
        by_cases he_cut : e ∈ D.cutEdges
        · have hstep_corr : CorridorStep D P (D.owner a₀) (D.owner b₀) := by
            refine ⟨e, he_cut, hPdown he_le hPw, ?_⟩
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          exact Relation.ReflTransGen.head hstep_corr hrest
        · have hsame : D.owner a₀ = D.owner b₀ :=
            (D.owner_eq_iff a₀ b₀).mpr
              (reachableIn_of_edge (Finset.mem_sdiff.mpr ⟨hw.1, he_cut⟩) hstep)
          rw [hsame]; exact hrest
    have hres := hwalk (treePath T p q) (treePath_usesOnly T p q) hPsig
    rw [D.owner_self_of_mem_A p hp, D.owner_self_of_mem_A q hq] at hres
    exact hres

end PivotTreeAndBuild

end SSSP.Local

