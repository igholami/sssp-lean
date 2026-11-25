import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic

/-!
# Undirected Multigraphs, Shortest-Path Distances, and Predecessor Trees (Section 2)

Defines adjacency-list undirected multigraphs with arbitrary finite nonnegative
real edge lengths, walks, cycle deletion (geodesic existence), exact shortest-path
distances `dist G s v : WithTop ℝ`, tight arcs, and shortest-path predecessor trees.
-/

set_option autoImplicit false

namespace SSSP.Model

/-- An adjacency-list undirected multigraph on `n` vertices and `m` edges with
finite nonnegative real lengths. -/
structure Multigraph where
  n : ℕ
  m : ℕ
  u : Fin m → Fin n
  v : Fin m → Fin n
  w : Fin m → ℝ
  w_nonneg : ∀ e, 0 ≤ w e
  adj : Fin n → List (Fin m)
  adj_mem : ∀ x e, e ∈ adj x ↔ u e = x ∨ v e = x
  adj_nodup : ∀ x, (adj x).Nodup
  adj_sum_len : (∑ x : Fin n, (adj x).length) ≤ 2 * m

namespace Multigraph

variable (G : Multigraph)

/-- Edge `e` connects `x` to `y` in either orientation. -/
def EdgeStep (x y : Fin G.n) (e : Fin G.m) : Prop :=
  (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)

theorem edgeStep_symm {x y : Fin G.n} {e : Fin G.m} (h : G.EdgeStep x y e) :
    G.EdgeStep y x e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

/-- The other endpoint of an incident edge `e` at `x`. -/
def otherEnd (x : Fin G.n) (e : Fin G.m) : Fin G.n :=
  if G.u e = x then G.v e else G.u e

theorem edgeStep_otherEnd {x : Fin G.n} {e : Fin G.m}
    (h : G.u e = x ∨ G.v e = x) : G.EdgeStep x (G.otherEnd x e) e := by
  unfold otherEnd EdgeStep
  split_ifs with hu
  · exact Or.inl ⟨hu, rfl⟩
  · rcases h with h1 | h2
    · exact absurd h1 hu
    · exact Or.inr ⟨rfl, h2⟩

/-- A walk in `G` from `x` to `y`. -/
inductive Walk : Fin G.n → Fin G.n → Type
  | nil (x : Fin G.n) : Walk x x
  | cons {x y z : Fin G.n} (e : Fin G.m) (h : G.EdgeStep x y e) (rest : Walk y z) : Walk x z

namespace Walk

variable {G}

/-- Number of edges in a walk. -/
def edges : ∀ {x y : Fin G.n}, G.Walk x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.edges + 1

/-- Total real length of a walk. -/
def len : ∀ {x y : Fin G.n}, G.Walk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons e _ rest => G.w e + rest.len

theorem len_nonneg : ∀ {x y : Fin G.n} (p : G.Walk x y), 0 ≤ p.len
  | _, _, .nil _ => le_refl 0
  | _, _, .cons e _ rest => add_nonneg (G.w_nonneg e) rest.len_nonneg

/-- Vertices visited by a walk. -/
def support : ∀ {x y : Fin G.n}, G.Walk x y → List (Fin G.n)
  | _, _, .nil x => [x]
  | x, _, .cons _ _ rest => x :: rest.support

theorem head_mem_support {x y : Fin G.n} (p : G.Walk x y) : x ∈ p.support := by
  cases p <;> simp [support]

theorem last_mem_support : ∀ {x y : Fin G.n} (p : G.Walk x y), y ∈ p.support
  | _, _, .nil _ => by simp [support]
  | _, _, .cons _ _ rest => List.mem_cons_of_mem _ rest.last_mem_support

theorem support_length : ∀ {x y : Fin G.n} (p : G.Walk x y), p.support.length = p.edges + 1
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [support, edges, rest.support_length]

/-- Concatenate two walks. -/
def append : ∀ {x y z : Fin G.n}, G.Walk x y → G.Walk y z → G.Walk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h rest, q => .cons e h (rest.append q)

theorem len_append : ∀ {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z),
    (p.append q).len = p.len + q.len
  | _, _, _, .nil _, q => by simp [append, len]
  | _, _, _, .cons e h rest, q => by simp [append, len, rest.len_append q, add_assoc]

/-- Reverse an undirected walk. -/
def reverse : ∀ {x y : Fin G.n}, G.Walk x y → G.Walk y x
  | _, _, .nil x => .nil x
  | _, _, .cons e h rest => rest.reverse.append (.cons e (G.edgeStep_symm h) (.nil _))

theorem len_reverse : ∀ {x y : Fin G.n} (p : G.Walk x y), p.reverse.len = p.len
  | _, _, .nil _ => rfl
  | _, _, .cons e h rest => by
    simp [reverse, len_append, len, rest.len_reverse, add_comm]

/-- Take the suffix of a walk starting at a visited vertex `z`. -/
def suffixFrom : ∀ {x y : Fin G.n} (p : G.Walk x y) (z : Fin G.n),
    z ∈ p.support → G.Walk z y
  | x, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz
    subst hz; exact .nil z
  | x, _, .cons e h rest, z, hz =>
    if hzx : z = x then hzx ▸ .cons e h rest
    else
      have hz' : z ∈ rest.support := by
        simp only [support, List.mem_cons] at hz
        exact hz.resolve_left hzx
      rest.suffixFrom z hz'

theorem suffixFrom_len_le : ∀ {x y : Fin G.n} (p : G.Walk x y) (z : Fin G.n)
    (hz : z ∈ p.support), (p.suffixFrom z hz).len ≤ p.len
  | x, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz
    subst hz; simp [suffixFrom]
  | x, _, .cons e h rest, z, hz => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact le_refl _
    · have hz' : z ∈ rest.support := (List.mem_cons.mp hz).resolve_left hzx
      have ih := rest.suffixFrom_len_le z hz'
      have hw := G.w_nonneg e
      simp only [len]; linarith

theorem suffixFrom_edges_le : ∀ {x y : Fin G.n} (p : G.Walk x y) (z : Fin G.n)
    (hz : z ∈ p.support), (p.suffixFrom z hz).edges ≤ p.edges
  | x, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz
    subst hz; simp [suffixFrom]
  | x, _, .cons e h rest, z, hz => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact le_refl _
    · have hz' : z ∈ rest.support := (List.mem_cons.mp hz).resolve_left hzx
      have ih := rest.suffixFrom_edges_le z hz'
      simp only [edges]; omega

theorem suffixFrom_nodup : ∀ {x y : Fin G.n} (p : G.Walk x y) (z : Fin G.n)
    (hz : z ∈ p.support), p.support.Nodup → (p.suffixFrom z hz).support.Nodup
  | x, _, .nil _, z, hz, hn => by
    simp only [support, List.mem_singleton] at hz
    subst hz; exact hn
  | x, _, .cons e h rest, z, hz, hn => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact hn
    · exact rest.suffixFrom_nodup z _ (List.nodup_cons.mp hn).2

/-- Cycle deletion: every walk reduces to a simple path (`support.Nodup`) of no
greater length and no more edges. -/
def toPath : ∀ {x y : Fin G.n} (p : G.Walk x y),
    { q : G.Walk x y // q.support.Nodup ∧ q.len ≤ p.len ∧ q.edges ≤ p.edges }
  | _, _, .nil x => ⟨.nil x, List.nodup_singleton x, le_refl 0, le_refl 0⟩
  | x, _, .cons e h rest =>
    let ⟨q, hnodup, hlen, hedges⟩ := rest.toPath
    if hx : x ∈ q.support then
      ⟨q.suffixFrom x hx,
       q.suffixFrom_nodup x hx hnodup,
       by
        have hs := q.suffixFrom_len_le x hx
        have hw := G.w_nonneg e
        simp only [len]; linarith,
       by
        have hs := q.suffixFrom_edges_le x hx
        simp only [edges]; omega⟩
    else
      ⟨.cons e h q,
       List.nodup_cons.mpr ⟨hx, hnodup⟩,
       by simp only [len]; linarith,
       by simp only [edges]; omega⟩

theorem nodup_edges_lt {x y : Fin G.n} (p : G.Walk x y) (hn : p.support.Nodup) :
    p.edges < G.n := by
  have h1 : p.support.length ≤ Fintype.card (Fin G.n) := hn.length_le_card
  rw [Fintype.card_fin, p.support_length] at h1
  omega

/-- Maximum edge length (bottleneck) along a walk. -/
def maxEdge : ∀ {x y : Fin G.n}, G.Walk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons e _ rest => max (G.w e) rest.maxEdge

theorem maxEdge_nonneg : ∀ {x y : Fin G.n} (p : G.Walk x y), 0 ≤ p.maxEdge
  | _, _, .nil _ => le_refl 0
  | _, _, .cons e _ rest => le_trans (G.w_nonneg e) (le_max_left _ _)

theorem maxEdge_le_len : ∀ {x y : Fin G.n} (p : G.Walk x y), p.maxEdge ≤ p.len
  | _, _, .nil _ => le_refl 0
  | _, _, .cons e _ rest => by
    simp only [maxEdge, len]
    apply max_le
    · linarith [rest.len_nonneg]
    · linarith [G.w_nonneg e, rest.maxEdge_le_len]

end Walk

/-- Reachability between two vertices. -/
def Reachable (x y : Fin G.n) : Prop := Nonempty (G.Walk x y)

theorem reachable_refl (x : Fin G.n) : G.Reachable x x := ⟨.nil x⟩

theorem reachable_symm {x y : Fin G.n} (h : G.Reachable x y) : G.Reachable y x :=
  let ⟨p⟩ := h; ⟨p.reverse⟩

theorem reachable_trans {x y z : Fin G.n} (h1 : G.Reachable x y) (h2 : G.Reachable y z) :
    G.Reachable x z :=
  let ⟨p⟩ := h1; let ⟨q⟩ := h2; ⟨p.append q⟩

/-- Finite encoding of a walk as its list of traversed edges. -/
def Walk.edgeList : ∀ {x y : Fin G.n}, G.Walk x y → List (Fin G.m)
  | _, _, .nil _ => []
  | _, _, .cons e _ rest => e :: rest.edgeList

theorem Walk.len_eq_edgeList_sum : ∀ {x y : Fin G.n} (p : G.Walk x y),
    p.len = (p.edgeList.map G.w).sum
  | _, _, .nil _ => rfl
  | _, _, .cons e _ rest => by simp [Walk.len, Walk.edgeList, rest.len_eq_edgeList_sum]

theorem Walk.edgeList_length : ∀ {x y : Fin G.n} (p : G.Walk x y),
    p.edgeList.length = p.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [Walk.edgeList, Walk.edges, rest.edgeList_length]

/-- Every reachable pair admits a minimum-length walk (a geodesic), proved
via cycle deletion and finiteness of bounded-length edge lists. -/
theorem exists_geodesic {x y : Fin G.n} (hr : G.Reachable x y) :
    ∃ p : G.Walk x y, ∀ q : G.Walk x y, p.len ≤ q.len := by
  classical
  let validLists : Finset (List (Fin G.m)) :=
    (Finset.range G.n).biUnion fun k =>
      (Fintype.piFinset fun _ : Fin k => (Finset.univ : Finset (Fin G.m))).image
        (fun f => List.ofFn f)
  let realized : Finset (List (Fin G.m)) :=
    validLists.filter fun l => ∃ p : G.Walk x y, p.edgeList = l
  have hmem_valid : ∀ (r : G.Walk x y), r.support.Nodup → r.edgeList ∈ realized := by
    intro r hnodup
    have hlt : r.edgeList.length < G.n := by
      rw [r.edgeList_length]; exact r.nodup_edges_lt hnodup
    refine Finset.mem_filter.mpr ⟨?_, ⟨r, rfl⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨r.edgeList.length, Finset.mem_range.mpr hlt, ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin r.edgeList.length => r.edgeList[i], by simp, ?_⟩
    exact List.ofFn_getElem
  have hne : realized.Nonempty := by
    obtain ⟨p0⟩ := hr
    let ⟨q, hnodup, _, _⟩ := p0.toPath
    exact ⟨q.edgeList, hmem_valid q hnodup⟩
  obtain ⟨lmin, hlmin, hmin⟩ := realized.exists_min_image (fun l => (l.map G.w).sum) hne
  obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp hlmin
  refine ⟨p, fun q => ?_⟩
  let ⟨q', hnodup, hqlen, _⟩ := q.toPath
  have hqmem : q'.edgeList ∈ realized := hmem_valid q' hnodup
  calc p.len = (lmin.map G.w).sum := by rw [p.len_eq_edgeList_sum, hp]
    _ ≤ (q'.edgeList.map G.w).sum := hmin q'.edgeList hqmem
    _ = q'.len := q'.len_eq_edgeList_sum.symm
    _ ≤ q.len := hqlen

/-- Exact shortest-path distance from `x` to `y` in `WithTop ℝ`. -/
noncomputable def dist (x y : Fin G.n) : WithTop ℝ := by
  classical
  exact if h : G.Reachable x y then
    ((G.exists_geodesic h).choose.len : ℝ)
  else ⊤

theorem dist_eq_coe_of_reachable {x y : Fin G.n} (h : G.Reachable x y) :
    ∃ d : ℝ, G.dist x y = (d : WithTop ℝ) ∧ 0 ≤ d ∧
      (∃ p : G.Walk x y, p.len = d) ∧ (∀ q : G.Walk x y, d ≤ q.len) := by
  refine ⟨(G.exists_geodesic h).choose.len, by simp [dist, h],
    (G.exists_geodesic h).choose.len_nonneg, ⟨_, rfl⟩, (G.exists_geodesic h).choose_spec⟩

theorem dist_eq_top_iff (x y : Fin G.n) : G.dist x y = ⊤ ↔ ¬ G.Reachable x y := by
  unfold dist
  by_cases h : G.Reachable x y <;> simp [h]

theorem dist_le_walk {x y : Fin G.n} (p : G.Walk x y) :
    G.dist x y ≤ (p.len : WithTop ℝ) := by
  have hr : G.Reachable x y := ⟨p⟩
  simp only [dist, hr, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr ((G.exists_geodesic hr).choose_spec p)

theorem dist_self (x : Fin G.n) : G.dist x x = (0 : ℝ) := by
  obtain ⟨d, hd, hd0, _, hmin⟩ := G.dist_eq_coe_of_reachable (G.reachable_refl x)
  have hle : d ≤ 0 := hmin (.nil x)
  rw [hd]; congr; linarith

theorem dist_comm (x y : Fin G.n) : G.dist x y = G.dist y x := by
  by_cases h : G.Reachable x y
  · have h' := G.reachable_symm h
    obtain ⟨d1, hd1, _, ⟨p1, hp1⟩, hmin1⟩ := G.dist_eq_coe_of_reachable h
    obtain ⟨d2, hd2, _, ⟨p2, hp2⟩, hmin2⟩ := G.dist_eq_coe_of_reachable h'
    rw [hd1, hd2]; congr
    have h12 : d1 ≤ d2 := by
      calc d1 ≤ p2.reverse.len := hmin1 p2.reverse
        _ = p2.len := p2.len_reverse
        _ = d2 := hp2
    have h21 : d2 ≤ d1 := by
      calc d2 ≤ p1.reverse.len := hmin2 p1.reverse
        _ = p1.len := p1.len_reverse
        _ = d1 := hp1
    linarith
  · have h' : ¬ G.Reachable y x := fun hr => h (G.reachable_symm hr)
    rw [(G.dist_eq_top_iff x y).mpr h, (G.dist_eq_top_iff y x).mpr h']

theorem dist_triangle (x y z : Fin G.n) : G.dist x z ≤ G.dist x y + G.dist y z := by
  by_cases h1 : G.Reachable x y
  · by_cases h2 : G.Reachable y z
    · obtain ⟨d1, hd1, _, ⟨p1, hp1⟩, _⟩ := G.dist_eq_coe_of_reachable h1
      obtain ⟨d2, hd2, _, ⟨p2, hp2⟩, _⟩ := G.dist_eq_coe_of_reachable h2
      rw [hd1, hd2, ← WithTop.coe_add]
      calc G.dist x z ≤ ((p1.append p2).len : WithTop ℝ) := G.dist_le_walk (p1.append p2)
        _ = ((d1 + d2 : ℝ) : WithTop ℝ) := by rw [p1.len_append p2, hp1, hp2]
    · rw [(G.dist_eq_top_iff y z).mpr h2, add_top]; exact le_top
  · rw [(G.dist_eq_top_iff x y).mpr h1, top_add]; exact le_top

theorem dist_le_add_edge {s x y : Fin G.n} {e : Fin G.m} (hstep : G.EdgeStep x y e) :
    G.dist s y ≤ G.dist s x + (G.w e : WithTop ℝ) := by
  have hedge : G.dist x y ≤ (G.w e : WithTop ℝ) := by
    have h := G.dist_le_walk (.cons e hstep (.nil y))
    simpa [Walk.len] using h
  exact (G.dist_triangle s x y).trans (add_le_add_right hedge _)

/-- An arc `(x, y)` via edge `e` is tight for source `s`. -/
def IsTight (s x y : Fin G.n) (e : Fin G.m) : Prop :=
  G.EdgeStep x y e ∧ G.Reachable s x ∧ G.dist s x + (G.w e : WithTop ℝ) = G.dist s y

/-- A valid shortest-path predecessor tree on all vertices reachable from `s`. -/
structure IsShortestPathTree (s : Fin G.n) (parent : Fin G.n → Option (Fin G.n × Fin G.m)) : Prop where
  root_none : parent s = none
  reachable_iff : ∀ x, x ≠ s → (G.Reachable s x ↔ (parent x).isSome)
  tight_parent : ∀ x p e, parent x = some (p, e) → G.IsTight s p x e
  acyclic : ∃ depth : Fin G.n → ℕ, depth s = 0 ∧
    ∀ x p e, parent x = some (p, e) → depth p < depth x

/-- Output specification of Theorem 1: exact distances and a shortest-path tree
on all reachable vertices. -/
structure SSSPOutput (s : Fin G.n) where
  distOut : Fin G.n → WithTop ℝ
  parent : Fin G.n → Option (Fin G.n × Fin G.m)

def SSSPOutput.IsCorrect {s : Fin G.n} (out : G.SSSPOutput s) : Prop :=
  (∀ v, out.distOut v = G.dist s v) ∧ G.IsShortestPathTree s out.parent

end Multigraph

end SSSP.Model
