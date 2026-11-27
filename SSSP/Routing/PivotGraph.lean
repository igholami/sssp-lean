import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Pivot Graphs, Subgraph Distances, Route Certificates, and Critical Edges (Section 6.1, Lemma 6.2)

Formalizes the first part of Section 6.1 of the SSSP paper:
1. Definition 6.1 (`PivotGraph` / `PivotRoutingInstance`, `SimpleWeightedGraph`,
   subgraph shortest-path distance `dSub`, and `RouteCertificate`).
2. High-girth edge bound (`card_edges_le_two_mul_of_girth_gt`).
3. Lemma 6.2 (`lem:critical`): with `g t = 4 * ⌈log₂(t + 2)⌉ + 3`, any loopless
   undirected weighted graph on `t` vertices has at most `2 * t` critical edges
   (`PivotGraph.card_critical_le`, `card_criticalSimpleEdges_le`,
   `SimpleWeightedGraph.card_critical_le`).
-/

set_option autoImplicit false

namespace SSSP.Routing

open scoped Classical

/-! ## Section 1: Girth Threshold Parameter -/

/-- Hop-length threshold `g(t) = 4 * ⌈log₂(t + 2)⌉ + 3` from Section 6.1. -/
def g (t : ℕ) : ℕ := 4 * Nat.clog 2 (t + 2) + 3

theorem g_ge_seven (t : ℕ) : 7 ≤ g t := by
  unfold g
  have h1 : 1 ≤ Nat.clog 2 (t + 2) := Nat.clog_pos (by norm_num) (by omega)
  omega

theorem g_pos (t : ℕ) : 0 < g t := by
  have := g_ge_seven t
  omega

theorem three_mul_pow_half_g_gt (t : ℕ) : t < 3 * 2 ^ (g t / 2 - 1) := by
  set c := Nat.clog 2 (t + 2)
  have hc1 : 1 ≤ c := Nat.clog_pos (by norm_num) (by omega)
  have hhalf : g t / 2 = 2 * c + 1 := by
    unfold g
    omega
  have hsub : g t / 2 - 1 = 2 * c := by omega
  rw [hsub]
  have hpow1 : t + 2 ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) (t + 2)
  have hpow2 : 2 ^ c ≤ 2 ^ (2 * c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ## Section 2: Definition 6.1 — Pivot Graphs, Subgraph Distances, and Route Certificates -/

/-- A loopless undirected weighted multigraph on `t` pivot vertices with `M` edges
and positive real edge weights (Definition 6.1). -/
structure PivotGraph where
  t : ℕ
  M : ℕ
  u : Fin M → Fin t
  v : Fin M → Fin t
  loopless : ∀ e, u e ≠ v e
  a : Fin M → ℝ
  a_pos : ∀ e, 0 < a e

/-- Alias matching Definition 6.1 terminology. -/
abbrev PivotRoutingInstance := PivotGraph

namespace PivotGraph

variable (G : PivotGraph)

theorem a_nonneg (e : Fin G.M) : 0 ≤ G.a e := le_of_lt (G.a_pos e)

/-- Edge `e` connects `x` to `y` in either orientation. -/
def EdgeStep (x y : Fin G.t) (e : Fin G.M) : Prop :=
  (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)

theorem edgeStep_symm {x y : Fin G.t} {e : Fin G.M} (h : G.EdgeStep x y e) :
    G.EdgeStep y x e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

theorem edgeStep_iff_sym2 {x y : Fin G.t} {e : Fin G.M} :
    G.EdgeStep x y e ↔ s(G.u e, G.v e) = s(x, y) := by
  unfold EdgeStep
  rw [Sym2.eq_iff]

/-- A walk in the pivot multigraph `G` from `x` to `y`. -/
inductive Walk : Fin G.t → Fin G.t → Type
  | nil (x : Fin G.t) : Walk x x
  | cons {x y z : Fin G.t} (e : Fin G.M) (h : G.EdgeStep x y e) (rest : Walk y z) : Walk x z

namespace Walk

variable {G}

/-- Number of edges in a walk. -/
def edges : ∀ {x y : Fin G.t}, G.Walk x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.edges + 1

/-- Total real length of a walk. -/
def len : ∀ {x y : Fin G.t}, G.Walk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons e _ rest => G.a e + rest.len

theorem len_nonneg : ∀ {x y : Fin G.t} (p : G.Walk x y), 0 ≤ p.len
  | _, _, .nil _ => le_refl 0
  | _, _, .cons e _ rest => add_nonneg (G.a_nonneg e) rest.len_nonneg

/-- List of vertices visited by a walk. -/
def support : ∀ {x y : Fin G.t}, G.Walk x y → List (Fin G.t)
  | _, _, .nil x => [x]
  | x, _, .cons _ _ rest => x :: rest.support

/-- List of edges traversed by a walk. -/
def edgeList : ∀ {x y : Fin G.t}, G.Walk x y → List (Fin G.M)
  | _, _, .nil _ => []
  | _, _, .cons e _ rest => e :: rest.edgeList

theorem edgeList_length : ∀ {x y : Fin G.t} (p : G.Walk x y), p.edgeList.length = p.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [edgeList, edges, rest.edgeList_length]

/-- Concatenate two walks. -/
def append : ∀ {x y z : Fin G.t}, G.Walk x y → G.Walk y z → G.Walk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h rest, q => .cons e h (rest.append q)

theorem edges_append : ∀ {x y z : Fin G.t} (p : G.Walk x y) (q : G.Walk y z),
    (p.append q).edges = p.edges + q.edges
  | _, _, _, .nil _, q => by simp [append, edges]
  | _, _, _, .cons _ _ rest, q => by simp [append, edges, rest.edges_append q]; omega

theorem len_append : ∀ {x y z : Fin G.t} (p : G.Walk x y) (q : G.Walk y z),
    (p.append q).len = p.len + q.len
  | _, _, _, .nil _, q => by simp [append, len]
  | _, _, _, .cons _ _ rest, q => by simp [append, len, rest.len_append q, add_assoc]

theorem edgeList_append : ∀ {x y z : Fin G.t} (p : G.Walk x y) (q : G.Walk y z),
    (p.append q).edgeList = p.edgeList ++ q.edgeList
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons _ _ rest, q => by simp [append, edgeList, rest.edgeList_append q]

/-- Reverse a walk. -/
def reverse : ∀ {x y : Fin G.t}, G.Walk x y → G.Walk y x
  | _, _, .nil x => .nil x
  | _, _, .cons e h rest => rest.reverse.append (.cons e (G.edgeStep_symm h) (.nil _))

theorem edges_reverse : ∀ {x y : Fin G.t} (p : G.Walk x y), p.reverse.edges = p.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [reverse, edges_append, edges, rest.edges_reverse]

theorem len_reverse : ∀ {x y : Fin G.t} (p : G.Walk x y), p.reverse.len = p.len
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [reverse, len_append, len, rest.len_reverse, add_comm]

theorem mem_edgeList_reverse : ∀ {x y : Fin G.t} (p : G.Walk x y) (e : Fin G.M),
    e ∈ p.reverse.edgeList ↔ e ∈ p.edgeList
  | _, _, .nil _, _ => by simp [reverse, edgeList]
  | _, _, .cons e' _ rest, e => by
    simp [reverse, edgeList_append, edgeList, rest.mem_edgeList_reverse, or_comm]

/-- Suffix of a walk starting from a visited vertex `z`. -/
def suffixFrom : ∀ {x y : Fin G.t} (p : G.Walk x y) (z : Fin G.t),
    z ∈ p.support → G.Walk z y
  | _, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz
    subst hz; exact .nil z
  | x, _, .cons e h rest, z, hz =>
    if hzx : z = x then hzx ▸ .cons e h rest
    else
      have hz' : z ∈ rest.support := (List.mem_cons.mp hz).resolve_left hzx
      rest.suffixFrom z hz'

/-- Transport endpoints of a walk along equalities. -/
def cast {x₁ y₁ x₂ y₂ : Fin G.t} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : G.Walk x₁ y₁) :
    G.Walk x₂ y₂ :=
  hx ▸ hy ▸ p

@[simp] theorem cast_edges {x₁ y₁ x₂ y₂ : Fin G.t} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : G.Walk x₁ y₁) : (p.cast hx hy).edges = p.edges := by
  subst hx; subst hy; rfl

@[simp] theorem cast_edgeList {x₁ y₁ x₂ y₂ : Fin G.t} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : G.Walk x₁ y₁) : (p.cast hx hy).edgeList = p.edgeList := by
  subst hx; subst hy; rfl

theorem suffixFrom_edges_le : ∀ {x y : Fin G.t} (p : G.Walk x y) (z : Fin G.t)
    (hz : z ∈ p.support), (p.suffixFrom z hz).edges ≤ p.edges
  | _, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz
    subst hz; simp [suffixFrom]
  | _, _, .cons _ _ rest, z, hz => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact le_refl _
    · have hz' : z ∈ rest.support := (List.mem_cons.mp hz).resolve_left hzx
      have ih := rest.suffixFrom_edges_le z hz'
      simp only [edges]; omega

theorem suffixFrom_edgeList_subset : ∀ {x y : Fin G.t} (p : G.Walk x y) (z : Fin G.t)
    (hz : z ∈ p.support) {e : Fin G.M}, e ∈ (p.suffixFrom z hz).edgeList → e ∈ p.edgeList
  | _, _, .nil _, z, hz, _, he => by
    simp only [support, List.mem_singleton] at hz
    subst hz; exact he
  | _, _, .cons _ _ rest, z, hz, e, he => by
    unfold suffixFrom at he
    split_ifs at he with hzx
    · subst hzx; exact he
    · exact List.mem_cons_of_mem _ (rest.suffixFrom_edgeList_subset z _ he)

theorem suffixFrom_nodup : ∀ {x y : Fin G.t} (p : G.Walk x y) (z : Fin G.t)
    (hz : z ∈ p.support), p.support.Nodup → (p.suffixFrom z hz).support.Nodup
  | _, _, .nil _, z, hz, hn => by
    simp only [support, List.mem_singleton] at hz
    subst hz; exact hn
  | _, _, .cons _ _ rest, z, hz, hn => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact hn
    · exact rest.suffixFrom_nodup z _ (List.nodup_cons.mp hn).2

/-- Cycle deletion in `PivotGraph`: every walk reduces to a simple path using a subset
of edges and no more hops. -/
def toPath : ∀ {x y : Fin G.t} (p : G.Walk x y),
    { q : G.Walk x y // q.support.Nodup ∧ q.edges ≤ p.edges ∧
        ∀ e ∈ q.edgeList, e ∈ p.edgeList }
  | _, _, .nil x => ⟨.nil x, List.nodup_singleton x, le_refl 0, fun _ h => h⟩
  | x, _, .cons e h rest =>
    let ⟨q, hnodup, hedges, hsub⟩ := rest.toPath
    if hx : x ∈ q.support then
      ⟨q.suffixFrom x hx,
       q.suffixFrom_nodup x hx hnodup,
       by
        have hs := q.suffixFrom_edges_le x hx
        simp only [edges]; omega,
       fun e' he' => List.mem_cons_of_mem _ (hsub e' (q.suffixFrom_edgeList_subset x hx he'))⟩
    else
      ⟨.cons e h q,
       List.nodup_cons.mpr ⟨hx, hnodup⟩,
       by simp only [edges]; omega,
       fun e' he' => by
        simp only [edgeList, List.mem_cons] at he' ⊢
        rcases he' with rfl | he'
        · exact Or.inl rfl
        · exact Or.inr (hsub e' he')⟩

end Walk

end PivotGraph

/-- A route certificate for a pivot-routing instance `G` with common factor `P ≥ 1`
(Definition 6.1): a sorted dictionary of input edge weights and a per-edge dictionary
index witnessing `λ_e ≤ a_e` and a walk of length `≤ P * λ_e`. -/
structure RouteCertificate (G : PivotGraph) where
  /-- Executed integer stretch register; the real denotation below is specification-only. -/
  pCeil : ℕ
  P_ge_one : 1 ≤ (pCeil : ℝ)
  dict : List ℝ
  dict_sorted : dict.Pairwise (· ≤ ·)
  certIdx : Fin G.M → Fin dict.length
  mem_range : ∀ e : Fin G.M, dict[(certIdx e).val]'(certIdx e).isLt ∈ Set.range G.a
  le_weight : ∀ e : Fin G.M, dict[(certIdx e).val]'(certIdx e).isLt ≤ G.a e
  exists_walk : ∀ e : Fin G.M,
    ∃ p : G.Walk (G.u e) (G.v e), p.len ≤ (pCeil : ℝ) * dict[(certIdx e).val]'(certIdx e).isLt

/-- Proof-only real interpretation of the retained integer stretch register. -/
abbrev RouteCertificate.P {G : PivotGraph} (C : RouteCertificate G) : ℝ := (C.pCeil : ℝ)

theorem RouteCertificate.pCeil_eq {G : PivotGraph} (C : RouteCertificate G) :
    C.pCeil = Nat.ceil C.P := by simp [RouteCertificate.P]

/-- Certificate weight `λ_e` assigned to edge `e`. -/
def RouteCertificate.certWeight {G : PivotGraph} (C : RouteCertificate G) (e : Fin G.M) : ℝ :=
  C.dict[(C.certIdx e).val]'(C.certIdx e).isLt

/-- A simple loopless weighted graph on `t` vertices represented by a finite edge set
`E ⊆ Sym2 (Fin t)` and a weight function `w : Sym2 (Fin t) → ℝ` positive on `E`. -/
structure SimpleWeightedGraph (t : ℕ) where
  E : Finset (Sym2 (Fin t))
  loopless : ∀ e ∈ E, ¬ e.IsDiag
  w : Sym2 (Fin t) → ℝ
  w_pos : ∀ e ∈ E, 0 < w e

theorem SimpleWeightedGraph.w_nonneg {t : ℕ} (G : SimpleWeightedGraph t) {e : Sym2 (Fin t)}
    (he : e ∈ G.E) : 0 ≤ G.w e := le_of_lt (G.w_pos e he)

/-! ### Subgraph Walks and Shortest-Path Distances `dSub` -/

/-- A walk in a simple edge set `E : Finset (Sym2 (Fin t))` from `x` to `y`. -/
inductive SubWalk {t : ℕ} (E : Finset (Sym2 (Fin t))) : Fin t → Fin t → Type
  | nil (x : Fin t) : SubWalk E x x
  | cons {x y z : Fin t} (h : s(x, y) ∈ E) (rest : SubWalk E y z) : SubWalk E x z

namespace SubWalk

variable {t : ℕ} {E : Finset (Sym2 (Fin t))}

/-- Number of edges in a `SubWalk`. -/
def edges : ∀ {x y : Fin t}, SubWalk E x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.edges + 1

/-- Total length of a `SubWalk` under edge weights `w`. -/
def len (w : Sym2 (Fin t) → ℝ) : ∀ {x y : Fin t}, SubWalk E x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons (x := x) (y := y) _ rest => w s(x, y) + rest.len w

/-- Vertices visited by a `SubWalk`. -/
def support : ∀ {x y : Fin t}, SubWalk E x y → List (Fin t)
  | _, _, .nil x => [x]
  | x, _, .cons _ rest => x :: rest.support

/-- Edges traversed by a `SubWalk`. -/
def edgeList : ∀ {x y : Fin t}, SubWalk E x y → List (Sym2 (Fin t))
  | _, _, .nil _ => []
  | _, _, .cons (x := x) (y := y) _ rest => s(x, y) :: rest.edgeList

theorem support_length : ∀ {x y : Fin t} (p : SubWalk E x y), p.support.length = p.edges + 1
  | _, _, .nil _ => rfl
  | _, _, .cons _ rest => by simp [support, edges, rest.support_length]

theorem edgeList_length : ∀ {x y : Fin t} (p : SubWalk E x y), p.edgeList.length = p.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ rest => by simp [edgeList, edges, rest.edgeList_length]

theorem len_eq_edgeList_sum (w : Sym2 (Fin t) → ℝ) :
    ∀ {x y : Fin t} (p : SubWalk E x y), p.len w = (p.edgeList.map w).sum
  | _, _, .nil _ => rfl
  | _, _, .cons _ rest => by simp [len, edgeList, rest.len_eq_edgeList_sum w]

theorem edgeList_mem_E : ∀ {x y : Fin t} (p : SubWalk E x y) {e : Sym2 (Fin t)},
    e ∈ p.edgeList → e ∈ E
  | _, _, .nil _, _, he => by simp [edgeList] at he
  | _, _, .cons h rest, e, he => by
    simp only [edgeList, List.mem_cons] at he
    rcases he with rfl | he
    · exact h
    · exact rest.edgeList_mem_E he

theorem len_nonneg {w : Sym2 (Fin t) → ℝ} (hw : ∀ e ∈ E, 0 ≤ w e) :
    ∀ {x y : Fin t} (p : SubWalk E x y), 0 ≤ p.len w
  | _, _, .nil _ => le_refl 0
  | _, _, .cons h rest => add_nonneg (hw _ h) (rest.len_nonneg hw)

theorem len_le_edges_mul {w : Sym2 (Fin t) → ℝ} {B : ℝ} :
    ∀ {x y : Fin t} (p : SubWalk E x y),
      (∀ e ∈ p.edgeList, w e ≤ B) → p.len w ≤ (p.edges : ℝ) * B
  | _, _, .nil _, _ => by simp [len, edges]
  | _, _, .cons (x := x) (y := y) _ rest, hB => by
    have h1 : w s(x, y) ≤ B := hB s(x, y) (by simp [edgeList])
    have h2 : rest.len w ≤ (rest.edges : ℝ) * B :=
      rest.len_le_edges_mul (fun e he => hB e (List.mem_cons_of_mem _ he))
    simp only [len, edges, Nat.cast_add, Nat.cast_one]
    linarith

/-- Concatenate two `SubWalk`s. -/
def append : ∀ {x y z : Fin t}, SubWalk E x y → SubWalk E y z → SubWalk E x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h rest, q => .cons h (rest.append q)

theorem len_append (w : Sym2 (Fin t) → ℝ) :
    ∀ {x y z : Fin t} (p : SubWalk E x y) (q : SubWalk E y z),
      (p.append q).len w = p.len w + q.len w
  | _, _, _, .nil _, q => by simp [append, len]
  | _, _, _, .cons _ rest, q => by simp [append, len, rest.len_append w q, add_assoc]

/-- Reverse a `SubWalk`. -/
def reverse : ∀ {x y : Fin t}, SubWalk E x y → SubWalk E y x
  | _, _, .nil x => .nil x
  | _, _, .cons h rest =>
    rest.reverse.append (.cons (by rwa [Sym2.eq_swap]) (.nil _))

theorem len_reverse (w : Sym2 (Fin t) → ℝ) :
    ∀ {x y : Fin t} (p : SubWalk E x y), p.reverse.len w = p.len w
  | _, _, .nil _ => rfl
  | _, _, .cons (x := x) (y := y) _ rest => by
    simp [reverse, len_append, len, rest.len_reverse w, Sym2.eq_swap, add_comm]

/-- Lift a walk along a subset inclusion `E₁ ⊆ E₂`. -/
def lift {E₁ E₂ : Finset (Sym2 (Fin t))} (hsub : E₁ ⊆ E₂) :
    ∀ {x y : Fin t}, SubWalk E₁ x y → SubWalk E₂ x y
  | _, _, .nil x => .nil x
  | _, _, .cons h rest => .cons (hsub h) (rest.lift hsub)

theorem len_lift {E₁ E₂ : Finset (Sym2 (Fin t))} (hsub : E₁ ⊆ E₂) (w : Sym2 (Fin t) → ℝ) :
    ∀ {x y : Fin t} (p : SubWalk E₁ x y), (p.lift hsub).len w = p.len w
  | _, _, .nil _ => rfl
  | _, _, .cons _ rest => by simp [lift, len, rest.len_lift hsub w]

/-- Suffix of a `SubWalk` starting at a visited vertex `z`. -/
def suffixFrom : ∀ {x y : Fin t} (p : SubWalk E x y) (z : Fin t),
    z ∈ p.support → SubWalk E z y
  | _, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz
    subst hz; exact .nil z
  | x, _, .cons h rest, z, hz =>
    if hzx : z = x then hzx ▸ .cons h rest
    else
      have hz' : z ∈ rest.support := (List.mem_cons.mp hz).resolve_left hzx
      rest.suffixFrom z hz'

/-- Transport endpoints of a `SubWalk` along equalities. -/
def cast {x₁ y₁ x₂ y₂ : Fin t} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : SubWalk E x₁ y₁) :
    SubWalk E x₂ y₂ :=
  hx ▸ hy ▸ p

@[simp] theorem cast_edges {x₁ y₁ x₂ y₂ : Fin t} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : SubWalk E x₁ y₁) : (p.cast hx hy).edges = p.edges := by
  subst hx; subst hy; rfl

@[simp] theorem cast_edgeList {x₁ y₁ x₂ y₂ : Fin t} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : SubWalk E x₁ y₁) : (p.cast hx hy).edgeList = p.edgeList := by
  subst hx; subst hy; rfl

/-- Transport edge set of a `SubWalk` along an equality. -/
def castE {E₁ E₂ : Finset (Sym2 (Fin t))} (hE : E₁ = E₂) {x y : Fin t}
    (p : SubWalk E₁ x y) : SubWalk E₂ x y :=
  hE ▸ p

@[simp] theorem castE_edges {E₁ E₂ : Finset (Sym2 (Fin t))} (hE : E₁ = E₂) {x y : Fin t}
    (p : SubWalk E₁ x y) : (p.castE hE).edges = p.edges := by
  subst hE; rfl

@[simp] theorem castE_edgeList {E₁ E₂ : Finset (Sym2 (Fin t))} (hE : E₁ = E₂) {x y : Fin t}
    (p : SubWalk E₁ x y) : (p.castE hE).edgeList = p.edgeList := by
  subst hE; rfl

theorem suffixFrom_edges_le : ∀ {x y : Fin t} (p : SubWalk E x y) (z : Fin t)
    (hz : z ∈ p.support), (p.suffixFrom z hz).edges ≤ p.edges
  | _, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz
    subst hz; simp [suffixFrom]
  | _, _, .cons _ rest, z, hz => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact le_refl _
    · have hz' : z ∈ rest.support := (List.mem_cons.mp hz).resolve_left hzx
      have ih := rest.suffixFrom_edges_le z hz'
      simp only [edges]; omega

theorem suffixFrom_len_le {w : Sym2 (Fin t) → ℝ} (hw : ∀ e ∈ E, 0 ≤ w e) :
    ∀ {x y : Fin t} (p : SubWalk E x y) (z : Fin t) (hz : z ∈ p.support),
      (p.suffixFrom z hz).len w ≤ p.len w
  | _, _, .nil _, z, hz => by
    simp only [support, List.mem_singleton] at hz
    subst hz; simp [suffixFrom]
  | _, _, .cons h rest, z, hz => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact le_refl _
    · have hz' : z ∈ rest.support := (List.mem_cons.mp hz).resolve_left hzx
      have ih := rest.suffixFrom_len_le hw z hz'
      have hw0 := hw _ h
      simp only [len]; linarith

theorem suffixFrom_nodup : ∀ {x y : Fin t} (p : SubWalk E x y) (z : Fin t)
    (hz : z ∈ p.support), p.support.Nodup → (p.suffixFrom z hz).support.Nodup
  | _, _, .nil _, z, hz, hn => by
    simp only [support, List.mem_singleton] at hz
    subst hz; exact hn
  | _, _, .cons _ rest, z, hz, hn => by
    unfold suffixFrom
    split_ifs with hzx
    · subst hzx; exact hn
    · exact rest.suffixFrom_nodup z _ (List.nodup_cons.mp hn).2

theorem suffixFrom_edgeList_subset : ∀ {x y : Fin t} (p : SubWalk E x y) (z : Fin t)
    (hz : z ∈ p.support) {e : Sym2 (Fin t)}, e ∈ (p.suffixFrom z hz).edgeList → e ∈ p.edgeList
  | _, _, .nil _, z, hz, _, he => by
    simp only [support, List.mem_singleton] at hz
    subst hz; exact he
  | _, _, .cons _ rest, z, hz, e, he => by
    unfold suffixFrom at he
    split_ifs at he with hzx
    · subst hzx; exact he
    · exact List.mem_cons_of_mem _ (rest.suffixFrom_edgeList_subset z _ he)

/-- Cycle deletion in `SubWalk`: produces a simple path (`support.Nodup`) with no more edges
and using a subset of edges. -/
def toPath : ∀ {x y : Fin t} (p : SubWalk E x y),
    { q : SubWalk E x y // q.support.Nodup ∧ q.edges ≤ p.edges ∧
        ∀ e ∈ q.edgeList, e ∈ p.edgeList }
  | _, _, .nil x => ⟨.nil x, List.nodup_singleton x, le_refl 0, fun _ h => h⟩
  | x, _, .cons h rest =>
    let ⟨q, hnodup, hedges, hsub⟩ := rest.toPath
    if hx : x ∈ q.support then
      ⟨q.suffixFrom x hx,
       q.suffixFrom_nodup x hx hnodup,
       by
        have hs := q.suffixFrom_edges_le x hx
        simp only [edges]; omega,
       fun e' he' => List.mem_cons_of_mem _ (hsub e' (q.suffixFrom_edgeList_subset x hx he'))⟩
    else
      ⟨.cons h q,
       List.nodup_cons.mpr ⟨hx, hnodup⟩,
       by simp only [edges]; omega,
       fun e' he' => by
        simp only [edgeList, List.mem_cons] at he' ⊢
        rcases he' with rfl | he'
        · exact Or.inl rfl
        · exact Or.inr (hsub e' he')⟩

/-- Cycle deletion also does not increase walk length when edge weights are nonnegative. -/
def toPathWeighted {w : Sym2 (Fin t) → ℝ} (hw : ∀ e ∈ E, 0 ≤ w e) :
    ∀ {x y : Fin t} (p : SubWalk E x y),
      { q : SubWalk E x y // q.support.Nodup ∧ q.len w ≤ p.len w ∧ q.edges ≤ p.edges }
  | _, _, .nil x => ⟨.nil x, List.nodup_singleton x, le_refl 0, le_refl 0⟩
  | x, _, .cons h rest =>
    let ⟨q, hnodup, hlen, hedges⟩ := rest.toPathWeighted hw
    if hx : x ∈ q.support then
      ⟨q.suffixFrom x hx,
       q.suffixFrom_nodup x hx hnodup,
       by
        have hs := q.suffixFrom_len_le hw x hx
        have hw0 := hw _ h
        simp only [len]; linarith,
       by
        have hs := q.suffixFrom_edges_le x hx
        simp only [edges]; omega⟩
    else
      ⟨.cons h q,
       List.nodup_cons.mpr ⟨hx, hnodup⟩,
       by simp only [len]; linarith,
       by simp only [edges]; omega⟩

theorem nodup_edges_lt {x y : Fin t} (p : SubWalk E x y) (hn : p.support.Nodup) :
    p.edges < t := by
  have h1 : p.support.length ≤ Fintype.card (Fin t) := hn.length_le_card
  rw [Fintype.card_fin, p.support_length] at h1
  omega

end SubWalk

/-- Reachability in a simple edge set `E`. -/
def SubReachable {t : ℕ} (E : Finset (Sym2 (Fin t))) (x y : Fin t) : Prop :=
  Nonempty (SubWalk E x y)

theorem subReachable_refl {t : ℕ} (E : Finset (Sym2 (Fin t))) (x : Fin t) :
    SubReachable E x x := ⟨.nil x⟩

theorem subReachable_symm {t : ℕ} {E : Finset (Sym2 (Fin t))} {x y : Fin t}
    (h : SubReachable E x y) : SubReachable E y x :=
  let ⟨p⟩ := h; ⟨p.reverse⟩

theorem subReachable_trans {t : ℕ} {E : Finset (Sym2 (Fin t))} {x y z : Fin t}
    (h1 : SubReachable E x y) (h2 : SubReachable E y z) : SubReachable E x z :=
  let ⟨p⟩ := h1; let ⟨q⟩ := h2; ⟨p.append q⟩

/-- Every reachable pair in `E` admits a minimum-length simple path under any weight function `w`. -/
theorem exists_min_simple_subWalk {t : ℕ} (E : Finset (Sym2 (Fin t)))
    (w : Sym2 (Fin t) → ℝ) {x y : Fin t} (hr : SubReachable E x y) :
    ∃ p : SubWalk E x y, p.support.Nodup ∧
      ∀ q : SubWalk E x y, q.support.Nodup → p.len w ≤ q.len w := by
  let validLists : Finset (List (Sym2 (Fin t))) :=
    (Finset.range t).biUnion fun k =>
      (Fintype.piFinset fun _ : Fin k => (Finset.univ : Finset (Sym2 (Fin t)))).image
        (fun f => List.ofFn f)
  let realized : Finset (List (Sym2 (Fin t))) :=
    validLists.filter fun l => ∃ p : SubWalk E x y, p.support.Nodup ∧ p.edgeList = l
  have hmem_valid : ∀ (r : SubWalk E x y), r.support.Nodup → r.edgeList ∈ realized := by
    intro r hnodup
    have hlt : r.edgeList.length < t := by
      rw [r.edgeList_length]; exact r.nodup_edges_lt hnodup
    refine Finset.mem_filter.mpr ⟨?_, ⟨r, hnodup, rfl⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨r.edgeList.length, Finset.mem_range.mpr hlt, ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin r.edgeList.length => r.edgeList[i], by simp, ?_⟩
    exact List.ofFn_getElem
  have hne : realized.Nonempty := by
    obtain ⟨p0⟩ := hr
    let ⟨q, hnodup, _, _⟩ := p0.toPath
    exact ⟨q.edgeList, hmem_valid q hnodup⟩
  obtain ⟨lmin, hlmin, hmin⟩ := realized.exists_min_image (fun l => (l.map w).sum) hne
  obtain ⟨_, p, hpnodup, hp⟩ := Finset.mem_filter.mp hlmin
  refine ⟨p, hpnodup, fun q hqnodup => ?_⟩
  have hqmem : q.edgeList ∈ realized := hmem_valid q hqnodup
  calc p.len w = (lmin.map w).sum := by rw [p.len_eq_edgeList_sum w, hp]
    _ ≤ (q.edgeList.map w).sum := hmin q.edgeList hqmem
    _ = q.len w := (q.len_eq_edgeList_sum w).symm

/-- Shortest-path distance `d_E(x, y) : WithTop ℝ` in a subgraph `(E, w)`
(equals `⊤` when `x` and `y` are disconnected). -/
noncomputable def dSub {t : ℕ} (E : Finset (Sym2 (Fin t))) (w : Sym2 (Fin t) → ℝ)
    (x y : Fin t) : WithTop ℝ :=
  if h : SubReachable E x y then
    ((exists_min_simple_subWalk E w h).choose.len w : ℝ)
  else ⊤

theorem dSub_eq_top_iff {t : ℕ} (E : Finset (Sym2 (Fin t))) (w : Sym2 (Fin t) → ℝ)
    (x y : Fin t) : dSub E w x y = ⊤ ↔ ¬ SubReachable E x y := by
  unfold dSub
  by_cases h : SubReachable E x y <;> simp [h]

theorem dSub_le_walk {t : ℕ} {E : Finset (Sym2 (Fin t))} {w : Sym2 (Fin t) → ℝ}
    (hw : ∀ e ∈ E, 0 ≤ w e) {x y : Fin t} (p : SubWalk E x y) :
    dSub E w x y ≤ (p.len w : WithTop ℝ) := by
  have hr : SubReachable E x y := ⟨p⟩
  simp only [dSub, hr, ↓reduceDIte]
  let ⟨q, hqnodup, hqlen, _⟩ := p.toPathWeighted hw
  have hmin := (exists_min_simple_subWalk E w hr).choose_spec.2 q hqnodup
  exact WithTop.coe_le_coe.mpr (le_trans hmin hqlen)

theorem dSub_eq_coe_of_reachable {t : ℕ} {E : Finset (Sym2 (Fin t))} {w : Sym2 (Fin t) → ℝ}
    (hw : ∀ e ∈ E, 0 ≤ w e) {x y : Fin t} (hr : SubReachable E x y) :
    ∃ d : ℝ, dSub E w x y = (d : WithTop ℝ) ∧ 0 ≤ d ∧
      (∃ p : SubWalk E x y, p.len w = d) ∧ (∀ q : SubWalk E x y, d ≤ q.len w) := by
  refine ⟨(exists_min_simple_subWalk E w hr).choose.len w, by simp [dSub, hr],
    (exists_min_simple_subWalk E w hr).choose.len_nonneg hw, ⟨_, rfl⟩, fun q => ?_⟩
  let ⟨q', hq'nodup, hq'len, _⟩ := q.toPathWeighted hw
  exact le_trans ((exists_min_simple_subWalk E w hr).choose_spec.2 q' hq'nodup) hq'len

theorem dSub_self {t : ℕ} {E : Finset (Sym2 (Fin t))} {w : Sym2 (Fin t) → ℝ}
    (hw : ∀ e ∈ E, 0 ≤ w e) (x : Fin t) : dSub E w x x = (0 : ℝ) := by
  obtain ⟨d, hd, hd0, _, hmin⟩ := dSub_eq_coe_of_reachable hw (subReachable_refl E x)
  have hle : d ≤ 0 := hmin (.nil x)
  rw [hd]; congr; linarith

theorem dSub_comm {t : ℕ} {E : Finset (Sym2 (Fin t))} {w : Sym2 (Fin t) → ℝ}
    (hw : ∀ e ∈ E, 0 ≤ w e) (x y : Fin t) : dSub E w x y = dSub E w y x := by
  by_cases h : SubReachable E x y
  · have h' := subReachable_symm h
    obtain ⟨d1, hd1, _, ⟨p1, hp1⟩, hmin1⟩ := dSub_eq_coe_of_reachable hw h
    obtain ⟨d2, hd2, _, ⟨p2, hp2⟩, hmin2⟩ := dSub_eq_coe_of_reachable hw h'
    rw [hd1, hd2]; congr
    have h12 : d1 ≤ d2 := by
      calc d1 ≤ p2.reverse.len w := hmin1 p2.reverse
        _ = p2.len w := p2.len_reverse w
        _ = d2 := hp2
    have h21 : d2 ≤ d1 := by
      calc d2 ≤ p1.reverse.len w := hmin2 p1.reverse
        _ = p1.len w := p1.len_reverse w
        _ = d1 := hp1
    linarith
  · have h' : ¬ SubReachable E y x := fun hr => h (subReachable_symm hr)
    rw [(dSub_eq_top_iff E w x y).mpr h, (dSub_eq_top_iff E w y x).mpr h']

theorem dSub_triangle {t : ℕ} {E : Finset (Sym2 (Fin t))} {w : Sym2 (Fin t) → ℝ}
    (hw : ∀ e ∈ E, 0 ≤ w e) (x y z : Fin t) :
    dSub E w x z ≤ dSub E w x y + dSub E w y z := by
  by_cases h1 : SubReachable E x y
  · by_cases h2 : SubReachable E y z
    · obtain ⟨d1, hd1, _, ⟨p1, hp1⟩, _⟩ := dSub_eq_coe_of_reachable hw h1
      obtain ⟨d2, hd2, _, ⟨p2, hp2⟩, _⟩ := dSub_eq_coe_of_reachable hw h2
      rw [hd1, hd2, ← WithTop.coe_add]
      calc dSub E w x z ≤ ((p1.append p2).len w : WithTop ℝ) := dSub_le_walk hw (p1.append p2)
        _ = ((d1 + d2 : ℝ) : WithTop ℝ) := by rw [p1.len_append w p2, hp1, hp2]
    · rw [(dSub_eq_top_iff E w y z).mpr h2, add_top]; exact le_top
  · rw [(dSub_eq_top_iff E w x y).mpr h1, top_add]; exact le_top

theorem dSub_le_edge {t : ℕ} {E : Finset (Sym2 (Fin t))} {w : Sym2 (Fin t) → ℝ}
    (hw : ∀ e ∈ E, 0 ≤ w e) {x y : Fin t} (hxy : s(x, y) ∈ E) :
    dSub E w x y ≤ (w s(x, y) : WithTop ℝ) := by
  have h := dSub_le_walk hw (SubWalk.cons hxy (.nil y))
  simpa [SubWalk.len] using h

theorem dSub_le_of_subset {t : ℕ} {E₁ E₂ : Finset (Sym2 (Fin t))} {w : Sym2 (Fin t) → ℝ}
    (hsub : E₁ ⊆ E₂) (hw₂ : ∀ e ∈ E₂, 0 ≤ w e) (x y : Fin t) :
    dSub E₂ w x y ≤ dSub E₁ w x y := by
  by_cases h1 : SubReachable E₁ x y
  · have hw₁ : ∀ e ∈ E₁, 0 ≤ w e := fun e he => hw₂ e (hsub he)
    obtain ⟨d1, hd1, _, ⟨p1, hp1⟩, _⟩ := dSub_eq_coe_of_reachable hw₁ h1
    rw [hd1]
    calc dSub E₂ w x y ≤ ((p1.lift hsub).len w : WithTop ℝ) := dSub_le_walk hw₂ (p1.lift hsub)
      _ = (d1 : WithTop ℝ) := by rw [p1.len_lift hsub w, hp1]
  · rw [(dSub_eq_top_iff E₁ w x y).mpr h1]; exact le_top

/-! ## Section 3: High-Girth Simple Graphs Have at Most `2 * t` Edges -/

/-- A simple cycle of length `L ≥ 3` in a simple edge set `E : Finset (Sym2 (Fin t))`. -/
structure SimpleCycle {t : ℕ} (E : Finset (Sym2 (Fin t))) (L : ℕ) where
  hL : 3 ≤ L
  verts : Fin L → Fin t
  injective : Function.Injective verts
  adj : ∀ i : Fin L, s(verts i, verts ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈ E

/-- Predicate for a non-backtracking walk of length `k` starting at `r` inside vertex set `S`. -/
private def IsNBWalk {t : ℕ} (E : Finset (Sym2 (Fin t))) (S : Finset (Fin t))
    (r : Fin t) (k : ℕ) (w : Fin (k + 1) → Fin t) : Prop :=
  w 0 = r ∧
  (∀ i : Fin (k + 1), w i ∈ S) ∧
  (∀ i : Fin k, s(w i.castSucc, w i.succ) ∈ E) ∧
  (∀ (i : ℕ) (hi : i + 2 < k + 1), w ⟨i + 2, hi⟩ ≠ w ⟨i, by omega⟩)

/-- Finset of all non-backtracking walks of length `k` starting at `r` inside `S`. -/
private noncomputable def nbWalks {t : ℕ} (E : Finset (Sym2 (Fin t))) (S : Finset (Fin t))
    (r : Fin t) (k : ℕ) : Finset (Fin (k + 1) → Fin t) :=
  Finset.univ.filter (IsNBWalk E S r k)

/-- If every vertex in `S` has at least `3` neighbors in `S`, then for every `k ≥ 1`
there are at least `3 * 2 ^ (k - 1)` non-backtracking walks of length `k` from `r ∈ S`. -/
private theorem card_nbWalks_ge {t : ℕ} (E : Finset (Sym2 (Fin t))) (S : Finset (Fin t))
    (r : Fin t) (hr : r ∈ S)
    (hdeg : ∀ v ∈ S, 3 ≤ (S.filter (fun u => s(v, u) ∈ E)).card) :
    ∀ k : ℕ, 1 ≤ k → 3 * 2 ^ (k - 1) ≤ (nbWalks E S r k).card := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one]
    let nbrs := S.filter (fun u => s(r, u) ∈ E)
    let f : Fin t → (Fin 2 → Fin t) := fun u i => if i.val = 0 then r else u
    have hsub : nbrs.image f ⊆ nbWalks E S r 1 := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨huS, hru⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
      · simp [f]
      · intro i
        fin_cases i
        · simpa [f] using hr
        · simpa [f] using huS
      · intro i
        fin_cases i
        simpa [f] using hru
      · intro i hi; omega
    have hinj : Function.Injective f := by
      intro u₁ u₂ h
      have h1 := congrFun h 1
      simpa [f] using h1
    calc 3 ≤ nbrs.card := hdeg r hr
      _ = (nbrs.image f).card := (Finset.card_image_of_injective nbrs hinj).symm
      _ ≤ (nbWalks E S r 1).card := Finset.card_le_card hsub
  | succ k hk ih =>
    let W := nbWalks E S r k
    let nexts : (Fin (k + 1) → Fin t) → Finset (Fin t) := fun w =>
      (S.filter (fun u => s(w ⟨k, by omega⟩, u) ∈ E)).erase (w ⟨k - 1, by omega⟩)
    let ext : (Σ _ : Fin (k + 1) → Fin t, Fin t) → (Fin (k + 2) → Fin t) :=
      fun p => Fin.snoc p.1 p.2
    have hsub : (W.sigma nexts).image ext ⊆ nbWalks E S r (k + 1) := by
      intro w' hw'
      obtain ⟨⟨w, u⟩, hwu, rfl⟩ := Finset.mem_image.mp hw'
      rw [Finset.mem_sigma] at hwu
      obtain ⟨hwW, huNext⟩ := hwu
      obtain ⟨_, hw0, hwS, hwE, hwNB⟩ := Finset.mem_filter.mp hwW
      obtain ⟨hune, huFilt⟩ := Finset.mem_erase.mp huNext
      obtain ⟨huS, hwuE⟩ := Finset.mem_filter.mp huFilt
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
      · have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        dsimp only [ext]
        rw [h0, Fin.snoc_castSucc]
        exact hw0
      · intro i
        dsimp only [ext]
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]; exact huS
        · intro j; rw [Fin.snoc_castSucc]; exact hwS j
      · intro i
        dsimp only [ext]
        refine Fin.lastCases ?_ ?_ i
        · have hlast1 : (Fin.last k).castSucc = (Fin.last k : Fin (k + 1)).castSucc := rfl
          have hlast2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [hlast1, Fin.snoc_castSucc, hlast2, Fin.snoc_last]
          exact hwuE
        · intro j
          have h1 : j.castSucc.castSucc = (j.castSucc : Fin (k + 1)).castSucc := rfl
          have h2 : j.castSucc.succ = (j.succ : Fin (k + 1)).castSucc := rfl
          rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
          exact hwE j
      · intro i hi
        dsimp only [ext]
        by_cases hlt : i + 2 < k + 1
        · have h1 : (⟨i + 2, hi⟩ : Fin (k + 2)) = (⟨i + 2, hlt⟩ : Fin (k + 1)).castSucc := rfl
          have h2 : (⟨i, by omega⟩ : Fin (k + 2)) = (⟨i, by omega⟩ : Fin (k + 1)).castSucc := rfl
          rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
          exact hwNB i hlt
        · have heq1 : (⟨i + 2, hi⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
            ext; dsimp [Fin.last]; omega
          have heq2 : (⟨i, by omega⟩ : Fin (k + 2)) = (⟨k - 1, by omega⟩ : Fin (k + 1)).castSucc := by
            ext; dsimp [Fin.castSucc]; omega
          rw [heq1, Fin.snoc_last, heq2, Fin.snoc_castSucc]
          exact hune
    have hinj : Function.Injective ext := by
      intro ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ h
      dsimp only [ext] at h
      have hu : u₁ = u₂ := by
        have := congrFun h (Fin.last (k + 1))
        simpa [Fin.snoc_last] using this
      have hw : w₁ = w₂ := by
        funext i
        have := congrFun h i.castSucc
        simpa [Fin.snoc_castSucc] using this
      subst hw; subst hu; rfl
    have hnext_ge : ∀ w ∈ W, 2 ≤ (nexts w).card := by
      intro w hw
      obtain ⟨_, _, hwS, _, _⟩ := Finset.mem_filter.mp hw
      have h3 := hdeg (w ⟨k, by omega⟩) (hwS ⟨k, by omega⟩)
      have hcard := Finset.pred_card_le_card_erase (s := S.filter (fun u => s(w ⟨k, by omega⟩, u) ∈ E))
        (a := w ⟨k - 1, by omega⟩)
      dsimp only [nexts]
      omega
    have hsigma : 2 * W.card ≤ (W.sigma nexts).card := by
      rw [Finset.card_sigma]
      calc 2 * W.card = ∑ _w ∈ W, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ W, (nexts w).card := Finset.sum_le_sum hnext_ge
    have hpow : 3 * 2 ^ (k + 1 - 1) = 2 * (3 * 2 ^ (k - 1)) := by
      have hk' : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk', pow_succ]; ring
    calc 3 * 2 ^ (k + 1 - 1) = 2 * (3 * 2 ^ (k - 1)) := hpow
      _ ≤ 2 * W.card := Nat.mul_le_mul_left 2 ih
      _ ≤ (W.sigma nexts).card := hsigma
      _ = ((W.sigma nexts).image ext).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (nbWalks E S r (k + 1)).card := Finset.card_le_card hsub

/-- A non-injective non-backtracking walk of length `j` in a loopless graph yields a simple cycle
of length `L ≤ j`. -/
private theorem simpleCycle_of_not_injective_nbWalk {t : ℕ} {E : Finset (Sym2 (Fin t))}
    (hloopless : ∀ e ∈ E, ¬ e.IsDiag) {S : Finset (Fin t)} {r : Fin t} {j : ℕ}
    {w : Fin (j + 1) → Fin t} (hw : IsNBWalk E S r j w) (hnotinj : ¬ Function.Injective w) :
    ∃ L, L ≤ j ∧ Nonempty (SimpleCycle E L) := by
  obtain ⟨_, _, hwE, hwNB⟩ := hw
  have hP : ∃ d : ℕ, 0 < d ∧ ∃ a b : Fin (j + 1), a.val + d = b.val ∧ w a = w b := by
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.val - a.val, by omega, a, b, by omega, hab⟩
    · exact ⟨a.val - b.val, by omega, b, a, by omega, hab.symm⟩
  set d := Nat.find hP with hd_def
  obtain ⟨hd_pos, a, b, hab_add, hwab⟩ := Nat.find_spec hP
  have ha_lt : a.val < j + 1 := a.isLt
  have hb_lt : b.val < j + 1 := b.isLt
  have hd_le_j : d ≤ j := by omega
  have hd_ge_3 : 3 ≤ d := by
    by_contra hlt
    push Not at hlt
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with hd1 | hd2
    · have ha : a.val < j := by omega
      have hstep := hwE ⟨a.val, ha⟩
      have hb_eq : (⟨a.val, ha⟩ : Fin j).succ = b := by ext; simp [Fin.succ]; omega
      rw [hb_eq] at hstep
      have hcast : (⟨a.val, ha⟩ : Fin j).castSucc = a := by ext; rfl
      rw [hcast, hwab] at hstep
      exact hloopless _ hstep (Sym2.mk_isDiag_iff.mpr rfl)
    · have ha2 : a.val + 2 < j + 1 := by omega
      have hnb := hwNB a.val ha2
      have hb_eq : (⟨a.val + 2, ha2⟩ : Fin (j + 1)) = b := by ext; dsimp; omega
      have ha_eq : (⟨a.val, by omega⟩ : Fin (j + 1)) = a := by ext; rfl
      rw [hb_eq, ha_eq] at hnb
      exact hnb hwab.symm
  refine ⟨d, hd_le_j, ⟨{
    hL := hd_ge_3
    verts := fun i => w ⟨a.val + i.val, by have := i.isLt; omega⟩
    injective := by
      intro i₁ i₂ hEq
      have hi1 := i₁.isLt
      have hi2 := i₂.isLt
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hmin := Nat.find_min hP (m := i₂.val - i₁.val) (by omega)
        exact hmin ⟨by omega, ⟨a.val + i₁.val, by omega⟩, ⟨a.val + i₂.val, by omega⟩,
          by dsimp; omega, hEq⟩
      · have hmin := Nat.find_min hP (m := i₁.val - i₂.val) (by omega)
        exact hmin ⟨by omega, ⟨a.val + i₂.val, by omega⟩, ⟨a.val + i₁.val, by omega⟩,
          by dsimp; omega, hEq.symm⟩
    adj := by
      intro i
      have hi := i.isLt
      by_cases hlt : i.val + 1 < d
      · have hmod : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt hlt
        have hstep := hwE ⟨a.val + i.val, by omega⟩
        have h1 : (⟨a.val + i.val, by omega⟩ : Fin j).castSucc =
            ⟨a.val + i.val, by omega⟩ := rfl
        have h2 : (⟨a.val + i.val, by omega⟩ : Fin j).succ =
            ⟨a.val + (i.val + 1) % d, by omega⟩ := by
          ext; dsimp [Fin.succ]; rw [hmod]; omega
        rwa [h1, h2] at hstep
      · have hid : i.val + 1 = d := by omega
        have hmod : (i.val + 1) % d = 0 := by rw [hid, Nat.mod_self]
        have hstep := hwE ⟨a.val + i.val, by omega⟩
        have h1 : (⟨a.val + i.val, by omega⟩ : Fin j).castSucc =
            ⟨a.val + i.val, by omega⟩ := rfl
        have h2 : (⟨a.val + i.val, by omega⟩ : Fin j).succ = b := by
          ext; dsimp [Fin.succ]; omega
        have h3 : (⟨a.val + (i.val + 1) % d, by omega⟩ : Fin (j + 1)) = a := by
          ext; dsimp; rw [hmod]; omega
        rw [h1, h2, ← hwab] at hstep
        rwa [h3]
  }⟩⟩

/-- Two distinct injective non-backtracking walks of length `j` with the same start and end
yield a simple cycle of length `L ≤ 2 * j`. -/
private theorem simpleCycle_of_two_injective_nbWalks {t : ℕ} {E : Finset (Sym2 (Fin t))}
    {S : Finset (Fin t)} {r : Fin t} {j : ℕ}
    {p q : Fin (j + 1) → Fin t} (hp : IsNBWalk E S r j p) (hq : IsNBWalk E S r j q)
    (hpinj : Function.Injective p) (hqinj : Function.Injective q)
    (hne : p ≠ q) (hend : p ⟨j, by omega⟩ = q ⟨j, by omega⟩) :
    ∃ L, L ≤ 2 * j ∧ Nonempty (SimpleCycle E L) := by
  obtain ⟨hp0, _, hpE, _⟩ := hp
  obtain ⟨hq0, _, hqE, _⟩ := hq
  -- Find the first index m where p m ≠ q m
  have hDiff : ∃ m : ℕ, ∃ hm : m < j + 1, p ⟨m, hm⟩ ≠ q ⟨m, hm⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    exact hall i.val i.isLt
  let m := Nat.find hDiff
  obtain ⟨hm, hpmq⟩ := Nat.find_spec hDiff
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    apply hpmq
    have : (⟨m, hm⟩ : Fin (j + 1)) = 0 := by ext; exact h0
    rw [this, hp0, hq0]
  let a := m - 1
  have ha_lt_j : a < j := by
    by_contra hge
    have hmj : m = j := by omega
    apply hpmq
    have : (⟨m, hm⟩ : Fin (j + 1)) = ⟨j, by omega⟩ := by ext; exact hmj
    rw [this]; exact hend
  have hpa_eq_qa : p ⟨a, by omega⟩ = q ⟨a, by omega⟩ := by
    by_contra hne_a
    have hmin := Nat.find_min hDiff (m := a) (by omega)
    exact hmin ⟨by omega, hne_a⟩
  have hpa1_ne_qa1 : p ⟨a + 1, by omega⟩ ≠ q ⟨a + 1, by omega⟩ := by
    have h1 : (⟨a + 1, by omega⟩ : Fin (j + 1)) = ⟨m, hm⟩ := by ext; dsimp [a]; omega
    rw [h1]; exact hpmq
  -- Find the smallest b > a such that p b = q c for some c > a
  have hReconv : ∃ b : ℕ, a < b ∧ ∃ hb : b < j + 1, ∃ c : Fin (j + 1),
      a < c.val ∧ p ⟨b, hb⟩ = q c := by
    exact ⟨j, ha_lt_j, by omega, ⟨j, by omega⟩, ha_lt_j, hend⟩
  set b := Nat.find hReconv with hb_def
  obtain ⟨ha_lt_b, hb_lt, c, ha_lt_c, hpb_eq_qc⟩ := Nat.find_spec hReconv
  have hc_lt : c.val < j + 1 := c.isLt
  set L := (b - a) + (c.val - a) with hL_def
  have hL_le : L ≤ 2 * j := by omega
  have hL_ge_3 : 3 ≤ L := by
    by_contra hlt
    have hb1 : b = a + 1 := by omega
    have hc1 : c.val = a + 1 := by omega
    apply hpa1_ne_qa1
    have h1 : (⟨a + 1, by omega⟩ : Fin (j + 1)) = ⟨b, hb_lt⟩ := by ext; exact hb1.symm
    have h2 : (⟨a + 1, by omega⟩ : Fin (j + 1)) = c := by ext; exact hc1.symm
    calc p ⟨a + 1, by omega⟩ = p ⟨b, hb_lt⟩ := congrArg p h1
      _ = q c := hpb_eq_qc
      _ = q ⟨a + 1, by omega⟩ := congrArg q h2.symm
  let verts : Fin L → Fin t := fun i =>
    if hi : i.val ≤ b - a then p ⟨a + i.val, by omega⟩
    else q ⟨c.val - (i.val - (b - a)), by omega⟩
  have hverts_inj : Function.Injective verts := by
    intro i₁ i₂ hEq
    have hi1 := i₁.isLt
    have hi2 := i₂.isLt
    dsimp only [verts] at hEq
    split_ifs at hEq with h1 h2 h2
    · have := hpinj hEq
      have hval : a + i₁.val = a + i₂.val := congrArg Fin.val this
      ext; omega
    · -- p (a + i₁) = q k with a < k < c
      have hk_gt : a < c.val - (i₂.val - (b - a)) := by omega
      have hk_lt : c.val - (i₂.val - (b - a)) < c.val := by omega
      by_cases hi1_zero : i₁.val = 0
      · have hpa : (⟨a + i₁.val, by omega⟩ : Fin (j + 1)) = ⟨a, by omega⟩ := by
          ext; dsimp; omega
        rw [hpa, hpa_eq_qa] at hEq
        have := congrArg Fin.val (hqinj hEq)
        dsimp at this; omega
      · by_cases hi1_end : i₁.val = b - a
        · have hpb : (⟨a + i₁.val, by omega⟩ : Fin (j + 1)) = ⟨b, hb_lt⟩ := by
            ext; dsimp; omega
          rw [hpb, hpb_eq_qc] at hEq
          have := congrArg Fin.val (hqinj hEq)
          dsimp at this; omega
        · have hmin := Nat.find_min hReconv (m := a + i₁.val) (by omega)
          exact absurd ⟨by omega, by omega, ⟨c.val - (i₂.val - (b - a)), by omega⟩,
            hk_gt, hEq⟩ hmin
    · -- Symmetric cross case: q k = p (a + i₂)
      have hk_gt : a < c.val - (i₁.val - (b - a)) := by omega
      have hk_lt : c.val - (i₁.val - (b - a)) < c.val := by omega
      by_cases hi2_zero : i₂.val = 0
      · have hpa : (⟨a + i₂.val, by omega⟩ : Fin (j + 1)) = ⟨a, by omega⟩ := by
          ext; dsimp; omega
        rw [hpa, hpa_eq_qa] at hEq
        have := congrArg Fin.val (hqinj hEq)
        dsimp at this; omega
      · by_cases hi2_end : i₂.val = b - a
        · have hpb : (⟨a + i₂.val, by omega⟩ : Fin (j + 1)) = ⟨b, hb_lt⟩ := by
            ext; dsimp; omega
          rw [hpb, hpb_eq_qc] at hEq
          have := congrArg Fin.val (hqinj hEq)
          dsimp at this; omega
        · have hmin := Nat.find_min hReconv (m := a + i₂.val) (by omega)
          exact absurd ⟨by omega, by omega, ⟨c.val - (i₁.val - (b - a)), by omega⟩,
            hk_gt, hEq.symm⟩ hmin
    · have := congrArg Fin.val (hqinj hEq)
      dsimp at this
      ext; omega
  have hverts_adj : ∀ i : Fin L,
      s(verts i, verts ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈ E := by
    intro i
    have hi := i.isLt
    by_cases h1 : i.val < b - a
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hv1 : verts i = p ⟨a + i.val, by omega⟩ := by
        dsimp only [verts]; simp [show i.val ≤ b - a by omega]
      have hv2 : verts ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ =
          p ⟨a + i.val + 1, by omega⟩ := by
        dsimp only [verts]; simp only [hmod]
        simp [show i.val + 1 ≤ b - a by omega, add_assoc]
      rw [hv1, hv2]
      exact hpE ⟨a + i.val, by omega⟩
    · by_cases h2 : i.val = b - a
      · have hv1 : verts i = q c := by
          dsimp only [verts]; simp only [show i.val ≤ b - a by omega, ↓reduceDIte]
          have : (⟨a + i.val, by omega⟩ : Fin (j + 1)) = ⟨b, hb_lt⟩ := by ext; dsimp; omega
          rw [this]; exact hpb_eq_qc
        have hv2 : verts ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ =
            q ⟨c.val - 1, by omega⟩ := by
          by_cases hc1 : c.val - a = 1
          · have hmod : (i.val + 1) % L = 0 := by
              have : i.val + 1 = L := by omega
              rw [this, Nat.mod_self]
            dsimp only [verts]; simp only [hmod]
            simp only [show 0 ≤ b - a by omega, ↓reduceDIte]
            have ha0 : (⟨a + 0, by omega⟩ : Fin (j + 1)) = ⟨a, by omega⟩ := by ext; simp
            rw [ha0, hpa_eq_qa]
            congr 1; ext; dsimp; omega
          · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            dsimp only [verts]; simp only [hmod]
            simp only [show ¬ (i.val + 1 ≤ b - a) by omega, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        rw [hv1, hv2, Sym2.eq_swap]
        have hstep := hqE ⟨c.val - 1, by omega⟩
        have hcast : (⟨c.val - 1, by omega⟩ : Fin j).castSucc = ⟨c.val - 1, by omega⟩ := rfl
        have hsucc : (⟨c.val - 1, by omega⟩ : Fin j).succ = c := by ext; dsimp [Fin.succ]; omega
        rwa [hcast, hsucc] at hstep
      · -- i.val > b - a
        have hv1 : verts i = q ⟨c.val - (i.val - (b - a)), by omega⟩ := by
          dsimp only [verts]; simp only [show ¬ (i.val ≤ b - a) by omega, ↓reduceDIte]
        by_cases hlast : i.val + 1 = L
        · have hmod : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
          have hv2 : verts ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = q ⟨a, by omega⟩ := by
            dsimp only [verts]; simp only [hmod]
            simp only [show 0 ≤ b - a by omega, ↓reduceDIte]
            have ha0 : (⟨a + 0, by omega⟩ : Fin (j + 1)) = ⟨a, by omega⟩ := by ext; simp
            rw [ha0, hpa_eq_qa]
          rw [hv1, hv2, Sym2.eq_swap]
          have hstep := hqE ⟨a, by omega⟩
          have hcast : (⟨a, by omega⟩ : Fin j).castSucc = ⟨a, by omega⟩ := rfl
          have hsucc : (⟨a, by omega⟩ : Fin j).succ =
              ⟨c.val - (i.val - (b - a)), by omega⟩ := by
            ext; dsimp [Fin.succ]; omega
          rwa [hcast, hsucc] at hstep
        · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hv2 : verts ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ =
              q ⟨c.val - (i.val + 1 - (b - a)), by omega⟩ := by
            dsimp only [verts]; simp only [hmod]
            simp only [show ¬ (i.val + 1 ≤ b - a) by omega, ↓reduceDIte]
          rw [hv1, hv2, Sym2.eq_swap]
          have hstep := hqE ⟨c.val - (i.val + 1 - (b - a)), by omega⟩
          have hcast : (⟨c.val - (i.val + 1 - (b - a)), by omega⟩ : Fin j).castSucc =
              ⟨c.val - (i.val + 1 - (b - a)), by omega⟩ := rfl
          have hsucc : (⟨c.val - (i.val + 1 - (b - a)), by omega⟩ : Fin j).succ =
              ⟨c.val - (i.val - (b - a)), by omega⟩ := by
            ext; dsimp [Fin.succ]; omega
          rwa [hcast, hsucc] at hstep
  exact ⟨L, hL_le, ⟨⟨hL_ge_3, verts, hverts_inj, hverts_adj⟩⟩⟩

/-- In a loopless simple graph on `t` vertices with no simple cycle of length `≤ g t + 1`,
every nonempty vertex subset `S` has a vertex of degree at most `2` inside `S`. -/
private theorem exists_deg_le_two_of_girth_gt {t : ℕ} {E : Finset (Sym2 (Fin t))}
    (hloopless : ∀ e ∈ E, ¬ e.IsDiag)
    (hgirth : ∀ L, L ≤ g t + 1 → IsEmpty (SimpleCycle E L))
    {S : Finset (Fin t)} (hS : S.Nonempty) :
    ∃ v ∈ S, (S.filter (fun u => s(v, u) ∈ E)).card ≤ 2 := by
  by_contra hno
  push Not at hno
  have hdeg : ∀ v ∈ S, 3 ≤ (S.filter (fun u => s(v, u) ∈ E)).card := fun v hv => hno v hv
  obtain ⟨r, hr⟩ := hS
  let j := g t / 2
  have hj_ge : 1 ≤ j := by
    have := g_ge_seven t
    omega
  have hcard_gt : Fintype.card (Fin t) < (nbWalks E S r j).card := by
    rw [Fintype.card_fin]
    exact lt_of_lt_of_le (three_mul_pow_half_g_gt t) (card_nbWalks_ge E S r hr hdeg j hj_ge)
  -- Pigeonhole on the endpoint map w ↦ w ⟨j, _⟩
  have hcoll : ∃ p ∈ nbWalks E S r j, ∃ q ∈ nbWalks E S r j,
      p ≠ q ∧ p ⟨j, by omega⟩ = q ⟨j, by omega⟩ := by
    have hlt : (Finset.univ : Finset (Fin t)).card < (nbWalks E S r j).card := by
      simpa using hcard_gt
    exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ => Finset.mem_univ _)
  obtain ⟨p, hp, q, hq, hne, hend⟩ := hcoll
  have hpW : IsNBWalk E S r j p := (Finset.mem_filter.mp hp).2
  have hqW : IsNBWalk E S r j q := (Finset.mem_filter.mp hq).2
  have h2j : 2 * j ≤ g t + 1 := by omega
  by_cases hpinj : Function.Injective p
  · by_cases hqinj : Function.Injective q
    · obtain ⟨L, hL, ⟨C⟩⟩ :=
        simpleCycle_of_two_injective_nbWalks hpW hqW hpinj hqinj hne hend
      exact (hgirth L (le_trans hL h2j)).false C
    · obtain ⟨L, hL, ⟨C⟩⟩ := simpleCycle_of_not_injective_nbWalk hloopless hqW hqinj
      exact (hgirth L (by omega)).false C
  · obtain ⟨L, hL, ⟨C⟩⟩ := simpleCycle_of_not_injective_nbWalk hloopless hpW hpinj
    exact (hgirth L (by omega)).false C

/-- Edges of `E` with both endpoints in `S`. -/
private def edgesIn {t : ℕ} (E : Finset (Sym2 (Fin t))) (S : Finset (Fin t)) :
    Finset (Sym2 (Fin t)) :=
  E.filter (fun e => ∀ v ∈ e, v ∈ S)

/-- Degree-peeling bound: if every nonempty `T ⊆ S` has a vertex of degree `≤ 2` in `T`,
then `E` has at most `2 * S.card` edges induced on `S`. -/
private theorem card_edgesIn_le_two_mul {t : ℕ} (E : Finset (Sym2 (Fin t)))
    (hpeel : ∀ T : Finset (Fin t), T.Nonempty → ∃ v ∈ T, (T.filter (fun u => s(v, u) ∈ E)).card ≤ 2) :
    ∀ S : Finset (Fin t), (edgesIn E S).card ≤ 2 * S.card := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hS : S.Nonempty
    · have hn_pos : 1 ≤ n := by rw [← hn]; exact Finset.Nonempty.card_pos hS
      obtain ⟨v, hvS, hvdeg⟩ := hpeel S hS
      let S' := S.erase v
      have hS'_card : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hvS, hn]
      have hih : (edgesIn E S').card ≤ 2 * S'.card :=
        ih S'.card (by omega) S' rfl
      -- Partition edgesIn E S into edgesIn E S' and edges incident to v
      let inc := (edgesIn E S).filter (fun e => v ∈ e)
      let noninc := (edgesIn E S).filter (fun e => v ∉ e)
      have hpart : (edgesIn E S).card = inc.card + noninc.card := by
        have hdisj : Disjoint inc noninc := by
          rw [Finset.disjoint_filter]
          intro _ _ h1 h2; exact h2 h1
        have hunion : inc ∪ noninc = edgesIn E S := by
          ext e; simp only [inc, noninc, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hnoninc_sub : noninc ⊆ edgesIn E S' := by
        intro e he
        obtain ⟨heS, hvnot⟩ := Finset.mem_filter.mp he
        obtain ⟨heE, hall⟩ := Finset.mem_filter.mp heS
        refine Finset.mem_filter.mpr ⟨heE, fun u hu => ?_⟩
        refine Finset.mem_erase.mpr ⟨?_, hall u hu⟩
        intro huv; subst huv; exact hvnot hu
      have hinc_sub : inc ⊆ (S.filter (fun u => s(v, u) ∈ E)).image (fun u => s(v, u)) := by
        intro e he
        obtain ⟨heS, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨heE, hall⟩ := Finset.mem_filter.mp heS
        obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
        refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨hall u (Sym2.mem_mk_right v u), heE⟩
      have hinc_le : inc.card ≤ 2 := by
        calc inc.card ≤ ((S.filter (fun u => s(v, u) ∈ E)).image (fun u => s(v, u))).card :=
              Finset.card_le_card hinc_sub
          _ ≤ (S.filter (fun u => s(v, u) ∈ E)).card := Finset.card_image_le
          _ ≤ 2 := hvdeg
      have hnoninc_le : noninc.card ≤ 2 * (n - 1) := by
        calc noninc.card ≤ (edgesIn E S').card := Finset.card_le_card hnoninc_sub
          _ ≤ 2 * S'.card := hih
          _ = 2 * (n - 1) := by rw [hS'_card]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      have hempty : edgesIn E ∅ = ∅ := by
        ext e
        simp only [edgesIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hall
        induction e using Sym2.ind with
        | _ x y => exact hall x (Sym2.mem_mk_left x y)
      rw [hempty]; simp

/-- **High-girth sparsity bound**: any loopless simple graph on `t` vertices with no
simple cycle of length `≤ g t + 1` has at most `2 * t` edges. -/
theorem card_edges_le_two_mul_of_girth_gt {t : ℕ} (E : Finset (Sym2 (Fin t)))
    (hloopless : ∀ e ∈ E, ¬ e.IsDiag)
    (hgirth : ∀ L, L ≤ g t + 1 → IsEmpty (SimpleCycle E L)) :
    E.card ≤ 2 * t := by
  have hpeel : ∀ T : Finset (Fin t), T.Nonempty →
      ∃ v ∈ T, (T.filter (fun u => s(v, u) ∈ E)).card ≤ 2 :=
    fun T hT => exists_deg_le_two_of_girth_gt hloopless hgirth hT
  have h := card_edgesIn_le_two_mul E hpeel Finset.univ
  have huniv : edgesIn E Finset.univ = E := by
    ext e; simp [edgesIn]
  rw [huniv, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-! ## Section 4: Lemma 6.2 (`lem:critical`) — Critical Edges Bound (`≤ 2 * t`) -/

/-! ### 4.1 Critical Edges in a Pivot Multigraph (`PivotGraph`) -/

namespace PivotGraph

/-- An edge `e` in a pivot multigraph `G` is **critical** if after deleting `e`,
its endpoints have no walk (equivalently no simple path) of at most `g G.t` edges
each of weight at most `G.a e`. -/
def IsCritical (G : PivotGraph) (e : Fin G.M) : Prop :=
  ¬ ∃ p : G.Walk (G.u e) (G.v e),
      p.edges ≤ g G.t ∧ e ∉ p.edgeList ∧ ∀ e' ∈ p.edgeList, G.a e' ≤ G.a e

/-- Equivalently, `IsCritical` can be stated in terms of simple paths (`p.support.Nodup`). -/
theorem isCritical_iff_no_simple_path (G : PivotGraph) (e : Fin G.M) :
    G.IsCritical e ↔
      ¬ ∃ p : G.Walk (G.u e) (G.v e),
        p.support.Nodup ∧ p.edges ≤ g G.t ∧ e ∉ p.edgeList ∧
          ∀ e' ∈ p.edgeList, G.a e' ≤ G.a e := by
  unfold IsCritical
  constructor
  · intro h ⟨p, _, hedges, hnot, hle⟩
    exact h ⟨p, hedges, hnot, hle⟩
  · intro h ⟨p, hedges, hnot, hle⟩
    let ⟨q, hnodup, hqedges, hsub⟩ := p.toPath
    exact h ⟨q, hnodup, le_trans hqedges hedges,
      fun he => hnot (hsub e he), fun e' he' => hle e' (hsub e' he')⟩

/-- Finset of all critical edges of `G`. -/
noncomputable def criticalEdges (G : PivotGraph) : Finset (Fin G.M) :=
  Finset.univ.filter (fun e => G.IsCritical e)

/-- Two distinct parallel edges in `G` cannot both be critical. -/
theorem parallel_not_both_critical (G : PivotGraph) {e₁ e₂ : Fin G.M}
    (hne : e₁ ≠ e₂) (hpar : s(G.u e₁, G.v e₁) = s(G.u e₂, G.v e₂)) :
    ¬ (G.IsCritical e₁ ∧ G.IsCritical e₂) := by
  rintro ⟨hc₁, hc₂⟩
  rcases le_total (G.a e₁) (G.a e₂) with hle | hle
  · apply hc₂
    have hstep : G.EdgeStep (G.u e₂) (G.v e₂) e₁ := (G.edgeStep_iff_sym2).mpr hpar
    refine ⟨.cons e₁ hstep (.nil _), ?_, ?_, ?_⟩
    · have := g_ge_seven G.t; simp [Walk.edges]; omega
    · simp [Walk.edgeList, hne.symm]
    · intro e' he'; simp [Walk.edgeList] at he'; subst he'; exact hle
  · apply hc₁
    have hstep : G.EdgeStep (G.u e₁) (G.v e₁) e₂ := (G.edgeStep_iff_sym2).mpr hpar.symm
    refine ⟨.cons e₂ hstep (.nil _), ?_, ?_, ?_⟩
    · have := g_ge_seven G.t; simp [Walk.edges]; omega
    · simp [Walk.edgeList, hne]
    · intro e' he'; simp [Walk.edgeList] at he'; subst he'; exact hle

/-- Build a walk along a sequence of consecutive steps around a cycle of length `L`. -/
private def cycleArcWalk (G : PivotGraph) {L : ℕ} (hL : 0 < L)
    (verts : Fin L → Fin G.t) (edges : Fin L → Fin G.M)
    (hadj : ∀ i : Fin L, G.EdgeStep (verts i) (verts ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) (edges i))
    (start : ℕ) :
    ∀ k : ℕ, G.Walk (verts ⟨start % L, Nat.mod_lt _ hL⟩)
                    (verts ⟨(start + k) % L, Nat.mod_lt _ hL⟩)
  | 0 =>
    Walk.cast rfl (by simp) (.nil _)
  | k + 1 =>
    let idx : Fin L := ⟨(start + k) % L, Nat.mod_lt _ hL⟩
    have hmod : ((start + k) % L + 1) % L = (start + (k + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    let step : G.Walk (verts idx) (verts ⟨(start + (k + 1)) % L, Nat.mod_lt _ hL⟩) :=
      .cons (edges idx) (by
        have h := hadj idx
        have heq : (⟨(idx.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
            ⟨(start + (k + 1)) % L, Nat.mod_lt _ hL⟩ := by ext; exact hmod
        rwa [heq] at h) (.nil _)
    (cycleArcWalk G hL verts edges hadj start k).append step

private theorem cycleArcWalk_edges (G : PivotGraph) {L : ℕ} (hL : 0 < L)
    (verts : Fin L → Fin G.t) (edges : Fin L → Fin G.M)
    (hadj : ∀ i : Fin L, G.EdgeStep (verts i) (verts ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) (edges i))
    (start : ℕ) :
    ∀ k : ℕ, (cycleArcWalk G hL verts edges hadj start k).edges = k
  | 0 => by simp [cycleArcWalk, Walk.edges]
  | k + 1 => by
    simp [cycleArcWalk, Walk.edges_append, Walk.edges, cycleArcWalk_edges G hL verts edges hadj start k]

private theorem cycleArcWalk_mem_edgeList (G : PivotGraph) {L : ℕ} (hL : 0 < L)
    (verts : Fin L → Fin G.t) (edges : Fin L → Fin G.M)
    (hadj : ∀ i : Fin L, G.EdgeStep (verts i) (verts ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) (edges i))
    (start : ℕ) :
    ∀ k : ℕ, ∀ e ∈ (cycleArcWalk G hL verts edges hadj start k).edgeList,
      ∃ r : ℕ, r < k ∧ e = edges ⟨(start + r) % L, Nat.mod_lt _ hL⟩
  | 0, e, he => by simp [cycleArcWalk, Walk.edgeList] at he
  | k + 1, e, he => by
    simp only [cycleArcWalk, Walk.edgeList_append, Walk.edgeList, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨r, hr, rfl⟩ := cycleArcWalk_mem_edgeList G hL verts edges hadj start k e he
      exact ⟨r, by omega, rfl⟩
    · exact ⟨k, by omega, rfl⟩

/-- No simple cycle of length `≤ g G.t + 1` exists in the critical subgraph of `G`. -/
theorem critical_no_short_cycle (G : PivotGraph) :
    ∀ L, L ≤ g G.t + 1 →
      IsEmpty (SimpleCycle (G.criticalEdges.image (fun e => s(G.u e, G.v e))) L) := by
  intro L hL
  refine ⟨fun C => ?_⟩
  have hLpos : 0 < L := by have := C.hL; omega
  -- Pick a critical edge witness for each cycle step
  have hwit : ∀ i : Fin L, ∃ e ∈ G.criticalEdges,
      s(G.u e, G.v e) = s(C.verts i, C.verts ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩) := by
    intro i
    obtain ⟨e, he, hsym⟩ := Finset.mem_image.mp (C.adj i)
    exact ⟨e, he, hsym⟩
  let edgeOf : Fin L → Fin G.M := fun i => (hwit i).choose
  have hedgeCrit : ∀ i : Fin L, G.IsCritical (edgeOf i) :=
    fun i => (Finset.mem_filter.mp (hwit i).choose_spec.1).2
  have hedgeStep : ∀ i : Fin L,
      G.EdgeStep (C.verts i) (C.verts ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩) (edgeOf i) :=
    fun i => G.edgeStep_iff_sym2.mpr (hwit i).choose_spec.2
  -- Distinct cycle steps carry distinct edges (since C.verts is injective and L ≥ 3)
  have hedgeInj : Function.Injective edgeOf := by
    intro i j hij
    dsimp only [edgeOf] at hij
    have hsym : s(C.verts i, C.verts ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩) =
        s(C.verts j, C.verts ⟨(j.val + 1) % L, Nat.mod_lt _ hLpos⟩) := by
      rw [← (hwit i).choose_spec.2, ← (hwit j).choose_spec.2, hij]
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact C.injective h1
    · have hi1 : i.val = (j.val + 1) % L := congrArg Fin.val (C.injective h1)
      have hj1 : (i.val + 1) % L = j.val := congrArg Fin.val (C.injective h2)
      have hL3 := C.hL
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      -- Either j + 1 < L or j + 1 = L; in both cases ((j + 1) % L + 1) % L ≠ j
      by_cases hjm : j.val + 1 < L
      · rw [Nat.mod_eq_of_lt hjm] at hi1
        by_cases hjm2 : j.val + 2 < L
        · rw [hi1, Nat.mod_eq_of_lt (by omega)] at hj1; omega
        · have : j.val + 2 = L := by omega
          rw [hi1, show j.val + 1 + 1 = L by omega, Nat.mod_self] at hj1; omega
      · have hjL : j.val + 1 = L := by omega
        rw [hjL, Nat.mod_self] at hi1
        rw [hi1, Nat.mod_eq_of_lt (by omega)] at hj1; omega
  -- Choose an index i* maximizing G.a (edgeOf i)
  have hne : (Finset.univ : Finset (Fin L)).Nonempty :=
    ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ (fun i => G.a (edgeOf i)) hne
  -- The remaining L - 1 edges around the cycle form a witness walk against criticality of edgeOf imax
  let w := cycleArcWalk G hLpos C.verts edgeOf hedgeStep (imax.val + 1) (L - 1)
  have hstart : (⟨(imax.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) =
      ⟨(imax.val + 1) % L, Nat.mod_lt _ hLpos⟩ := rfl
  have hend : (⟨(imax.val + 1 + (L - 1)) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = imax := by
    ext; dsimp
    have : imax.val + 1 + (L - 1) = imax.val + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt imax.isLt]
  -- Orient w to connect G.u (edgeOf imax) and G.v (edgeOf imax)
  have hstep_max := hedgeStep imax
  have hw_edges : w.edges ≤ g G.t := by
    rw [cycleArcWalk_edges]; omega
  have hw_not_mem : edgeOf imax ∉ w.edgeList := by
    intro hmem
    obtain ⟨r, hr, heq⟩ := cycleArcWalk_mem_edgeList G hLpos C.verts edgeOf hedgeStep
      (imax.val + 1) (L - 1) (edgeOf imax) hmem
    have hind : imax = ⟨(imax.val + 1 + r) % L, Nat.mod_lt _ hLpos⟩ := hedgeInj heq
    have hval : imax.val = (imax.val + 1 + r) % L := congrArg Fin.val hind
    have him := imax.isLt
    by_cases hlt : imax.val + 1 + r < L
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hsub : (imax.val + 1 + r) % L = imax.val + 1 + r - L := by
        have hlt2 : imax.val + 1 + r - L < L := by omega
        have := Nat.mod_eq_sub_mod (by omega : L ≤ imax.val + 1 + r)
        rw [this, Nat.mod_eq_of_lt hlt2]
      rw [hsub] at hval; omega
  have hw_wt : ∀ e' ∈ w.edgeList, G.a e' ≤ G.a (edgeOf imax) := by
    intro e' he'
    obtain ⟨r, _, rfl⟩ := cycleArcWalk_mem_edgeList G hLpos C.verts edgeOf hedgeStep
      (imax.val + 1) (L - 1) e' he'
    exact himax _ (Finset.mem_univ _)
  -- Contradict G.IsCritical (edgeOf imax)
  apply hedgeCrit imax
  rcases hstep_max with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · -- C.verts imax = G.u (edgeOf imax), C.verts (imax + 1) = G.v (edgeOf imax)
    -- w goes from C.verts (imax + 1) to C.verts imax, so w.reverse goes from G.u to G.v
    have hfrom : C.verts ⟨(imax.val + 1) % L, Nat.mod_lt _ hLpos⟩ = G.v (edgeOf imax) := hv.symm
    have hto : C.verts ⟨(imax.val + 1 + (L - 1)) % L, Nat.mod_lt _ hLpos⟩ = G.u (edgeOf imax) := by
      rw [hend]; exact hu.symm
    let p : G.Walk (G.u (edgeOf imax)) (G.v (edgeOf imax)) := w.reverse.cast hto hfrom
    exact ⟨p, by simp [p, Walk.edges_reverse, hw_edges],
      fun h => hw_not_mem (by simpa [p, Walk.mem_edgeList_reverse] using h),
      fun e' h => hw_wt e' (by simpa [p, Walk.mem_edgeList_reverse] using h)⟩
  · -- C.verts imax = G.v (edgeOf imax), C.verts (imax + 1) = G.u (edgeOf imax)
    have hfrom : C.verts ⟨(imax.val + 1) % L, Nat.mod_lt _ hLpos⟩ = G.u (edgeOf imax) := hu.symm
    have hto : C.verts ⟨(imax.val + 1 + (L - 1)) % L, Nat.mod_lt _ hLpos⟩ = G.v (edgeOf imax) := by
      rw [hend]; exact hv.symm
    let p : G.Walk (G.u (edgeOf imax)) (G.v (edgeOf imax)) := w.cast hfrom hto
    exact ⟨p, by simp [p, hw_edges],
      fun h => hw_not_mem (by simpa [p] using h),
      fun e' h => hw_wt e' (by simpa [p] using h)⟩

/-- **Lemma 6.2 (`lem:critical`) for multigraphs**: a loopless weighted multigraph on `t`
vertices has at most `2 * t` critical edges. -/
theorem card_critical_le (G : PivotGraph) : G.criticalEdges.card ≤ 2 * G.t := by
  let Ecrit := G.criticalEdges.image (fun e => s(G.u e, G.v e))
  have hinj : Set.InjOn (fun e => s(G.u e, G.v e)) (G.criticalEdges : Set (Fin G.M)) := by
    intro e₁ he₁ e₂ he₂ hpar
    by_contra hne
    exact G.parallel_not_both_critical hne hpar
      ⟨(Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2⟩
  have hcard : G.criticalEdges.card = Ecrit.card :=
    (Finset.card_image_of_injOn hinj).symm
  have hloopless : ∀ e ∈ Ecrit, ¬ e.IsDiag := by
    intro e he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.mk_isDiag_iff]
    exact G.loopless e'
  rw [hcard]
  exact card_edges_le_two_mul_of_girth_gt Ecrit hloopless G.critical_no_short_cycle

end PivotGraph

/-! ### 4.2 Critical Edges in a Simple Weighted Edge Set `(E, w)` -/

/-- An edge `e ∈ E` is **critical** in `(E, w)` if after deleting `e` from `E`,
its endpoints have no walk in `E.erase e` of at most `g t` edges each of weight `≤ w e`. -/
def IsCriticalEdge {t : ℕ} (E : Finset (Sym2 (Fin t))) (w : Sym2 (Fin t) → ℝ)
    (e : Sym2 (Fin t)) : Prop :=
  e ∈ E ∧ ∀ x y : Fin t, e = s(x, y) →
    ¬ ∃ p : SubWalk (E.erase e) x y,
        p.edges ≤ g t ∧ ∀ e' ∈ p.edgeList, w e' ≤ w e

/-- Finset of all critical edges of `(E, w)`. -/
noncomputable def criticalSimpleEdges {t : ℕ} (E : Finset (Sym2 (Fin t)))
    (w : Sym2 (Fin t) → ℝ) : Finset (Sym2 (Fin t)) :=
  E.filter (fun e => IsCriticalEdge E w e)

/-- Helper: build a `SubWalk` along consecutive steps of a simple cycle. -/
private def simpleCycleArcWalk {t : ℕ} {E : Finset (Sym2 (Fin t))} {L : ℕ} (hL : 0 < L)
    (verts : Fin L → Fin t)
    (hadj : ∀ i : Fin L, s(verts i, verts ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) ∈ E)
    (start : ℕ) :
    ∀ k : ℕ, SubWalk E (verts ⟨start % L, Nat.mod_lt _ hL⟩)
                       (verts ⟨(start + k) % L, Nat.mod_lt _ hL⟩)
  | 0 =>
    SubWalk.cast rfl (by simp) (.nil _)
  | k + 1 =>
    let idx : Fin L := ⟨(start + k) % L, Nat.mod_lt _ hL⟩
    have hmod : ((start + k) % L + 1) % L = (start + (k + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hstep : s(verts idx, verts ⟨(start + (k + 1)) % L, Nat.mod_lt _ hL⟩) ∈ E := by
      have h := hadj idx
      have heq : (⟨(idx.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
          ⟨(start + (k + 1)) % L, Nat.mod_lt _ hL⟩ := by ext; exact hmod
      rwa [heq] at h
    (simpleCycleArcWalk hL verts hadj start k).append (.cons hstep (.nil _))

private theorem simpleCycleArcWalk_edges {t : ℕ} {E : Finset (Sym2 (Fin t))} {L : ℕ} (hL : 0 < L)
    (verts : Fin L → Fin t)
    (hadj : ∀ i : Fin L, s(verts i, verts ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) ∈ E)
    (start : ℕ) :
    ∀ k : ℕ, (simpleCycleArcWalk hL verts hadj start k).edges = k := by
  intro k
  induction k with
  | zero => simp [simpleCycleArcWalk, SubWalk.edges]
  | succ k ih =>
    -- Prove edges_append inline via induction on left walk
    have happ : ∀ {x y z : Fin t} (p : SubWalk E x y) (q : SubWalk E y z),
        (p.append q).edges = p.edges + q.edges := by
      intro x y z p q
      induction p with
      | nil _ => simp [SubWalk.append, SubWalk.edges]
      | cons _ rest ihp => simp [SubWalk.append, SubWalk.edges, ihp]; omega
    simp [simpleCycleArcWalk, happ, SubWalk.edges, ih]

private theorem simpleCycleArcWalk_mem_edgeList {t : ℕ} {E : Finset (Sym2 (Fin t))}
    {L : ℕ} (hL : 0 < L) (verts : Fin L → Fin t)
    (hadj : ∀ i : Fin L, s(verts i, verts ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) ∈ E)
    (start : ℕ) :
    ∀ k : ℕ, ∀ e ∈ (simpleCycleArcWalk hL verts hadj start k).edgeList,
      ∃ r : ℕ, r < k ∧
        e = s(verts ⟨(start + r) % L, Nat.mod_lt _ hL⟩,
              verts ⟨(start + r + 1) % L, Nat.mod_lt _ hL⟩) := by
  have happ : ∀ {x y z : Fin t} (p : SubWalk E x y) (q : SubWalk E y z),
      (p.append q).edgeList = p.edgeList ++ q.edgeList := by
    intro x y z p q
    induction p with
    | nil _ => rfl
    | cons _ rest ihp => simp [SubWalk.append, SubWalk.edgeList, ihp]
  intro k
  induction k with
  | zero => intro e he; simp [simpleCycleArcWalk, SubWalk.edgeList] at he
  | succ k ih =>
    intro e he
    simp only [simpleCycleArcWalk, happ, SubWalk.edgeList, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨r, hr, rfl⟩ := ih e he
      exact ⟨r, by omega, rfl⟩
    · exact ⟨k, by omega, rfl⟩

/-- Lift a `SubWalk E x y` avoiding an edge `e` to `SubWalk (E.erase e) x y`. -/
private def SubWalk.toErase {t : ℕ} {E : Finset (Sym2 (Fin t))} {e : Sym2 (Fin t)} :
    ∀ {x y : Fin t} (p : SubWalk E x y), e ∉ p.edgeList → SubWalk (E.erase e) x y
  | _, _, .nil x, _ => .nil x
  | _, _, .cons (x := x) (y := y) h rest, hnot =>
    have hne : s(x, y) ≠ e := fun heq => hnot (by simp [SubWalk.edgeList, heq])
    have hnot' : e ∉ rest.edgeList := fun hmem => hnot (List.mem_cons_of_mem _ hmem)
    .cons (Finset.mem_erase.mpr ⟨hne, h⟩) (rest.toErase hnot')

private theorem SubWalk.toErase_edges {t : ℕ} {E : Finset (Sym2 (Fin t))} {e : Sym2 (Fin t)} :
    ∀ {x y : Fin t} (p : SubWalk E x y) (hnot : e ∉ p.edgeList),
      (p.toErase hnot).edges = p.edges
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ rest, hnot => by simp [SubWalk.toErase, SubWalk.edges, rest.toErase_edges]

private theorem SubWalk.toErase_edgeList {t : ℕ} {E : Finset (Sym2 (Fin t))} {e : Sym2 (Fin t)} :
    ∀ {x y : Fin t} (p : SubWalk E x y) (hnot : e ∉ p.edgeList),
      (p.toErase hnot).edgeList = p.edgeList
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ rest, hnot => by simp [SubWalk.toErase, SubWalk.edgeList, rest.toErase_edgeList]

/-- No simple cycle of length `≤ g t + 1` consists solely of critical edges in `(E, w)`. -/
theorem criticalSimpleEdges_no_short_cycle {t : ℕ} (E : Finset (Sym2 (Fin t)))
    (w : Sym2 (Fin t) → ℝ) :
    ∀ L, L ≤ g t + 1 → IsEmpty (SimpleCycle (criticalSimpleEdges E w) L) := by
  intro L hL
  refine ⟨fun C => ?_⟩
  have hLpos : 0 < L := by have := C.hL; omega
  let stepEdge : Fin L → Sym2 (Fin t) := fun i =>
    s(C.verts i, C.verts ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩)
  have hstep_crit : ∀ i : Fin L, IsCriticalEdge E w (stepEdge i) :=
    fun i => (Finset.mem_filter.mp (C.adj i)).2
  have hstep_E : ∀ i : Fin L, stepEdge i ∈ E := fun i => (hstep_crit i).1
  have hstep_inj : Function.Injective stepEdge := by
    intro i j hij
    dsimp only [stepEdge] at hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact C.injective h1
    · have hi1 : i.val = (j.val + 1) % L := congrArg Fin.val (C.injective h1)
      have hj1 : (i.val + 1) % L = j.val := congrArg Fin.val (C.injective h2)
      have hL3 := C.hL
      have hj_lt := j.isLt
      by_cases hjm : j.val + 1 < L
      · rw [Nat.mod_eq_of_lt hjm] at hi1
        by_cases hjm2 : j.val + 2 < L
        · rw [hi1, Nat.mod_eq_of_lt (by omega)] at hj1; omega
        · rw [hi1, show j.val + 1 + 1 = L by omega, Nat.mod_self] at hj1; omega
      · have hjL : j.val + 1 = L := by omega
        rw [hjL, Nat.mod_self] at hi1
        rw [hi1, Nat.mod_eq_of_lt (by omega)] at hj1; omega
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ (fun i => w (stepEdge i)) hne
  let walk := simpleCycleArcWalk hLpos C.verts hstep_E (imax.val + 1) (L - 1)
  have hend : (⟨(imax.val + 1 + (L - 1)) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = imax := by
    ext; dsimp
    have : imax.val + 1 + (L - 1) = imax.val + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt imax.isLt]
  have hnot_mem : stepEdge imax ∉ walk.edgeList := by
    intro hmem
    obtain ⟨r, hr, heq⟩ := simpleCycleArcWalk_mem_edgeList hLpos C.verts hstep_E
      (imax.val + 1) (L - 1) (stepEdge imax) hmem
    have heq' : stepEdge imax = stepEdge ⟨(imax.val + 1 + r) % L, Nat.mod_lt _ hLpos⟩ := by
      rw [heq]; dsimp only [stepEdge]
      congr 2; ext; dsimp
      rw [Nat.mod_add_mod]
    have hind := hstep_inj heq'
    have hval : imax.val = (imax.val + 1 + r) % L := congrArg Fin.val hind
    have him := imax.isLt
    by_cases hlt : imax.val + 1 + r < L
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hsub : (imax.val + 1 + r) % L = imax.val + 1 + r - L := by
        have hlt2 : imax.val + 1 + r - L < L := by omega
        have := Nat.mod_eq_sub_mod (by omega : L ≤ imax.val + 1 + r)
        rw [this, Nat.mod_eq_of_lt hlt2]
      rw [hsub] at hval; omega
  let walk' : SubWalk (E.erase (stepEdge imax))
      (C.verts ⟨(imax.val + 1) % L, Nat.mod_lt _ hLpos⟩)
      (C.verts imax) := (walk.toErase hnot_mem).cast rfl (congrArg C.verts hend)
  have hwalk'_edges : walk'.edges = L - 1 := by
    simp [walk', walk, SubWalk.toErase_edges, simpleCycleArcWalk_edges]
  have hwalk'_wt : ∀ e' ∈ walk'.edgeList, w e' ≤ w (stepEdge imax) := by
    intro e' he'
    have he1 : e' ∈ walk.edgeList := by
      simpa [walk', SubWalk.toErase_edgeList] using he'
    obtain ⟨r, _, rfl⟩ := simpleCycleArcWalk_mem_edgeList hLpos C.verts hstep_E
      (imax.val + 1) (L - 1) e' he1
    have heq : s(C.verts ⟨(imax.val + 1 + r) % L, Nat.mod_lt _ hLpos⟩,
        C.verts ⟨(imax.val + 1 + r + 1) % L, Nat.mod_lt _ hLpos⟩) =
        stepEdge ⟨(imax.val + 1 + r) % L, Nat.mod_lt _ hLpos⟩ := by
      dsimp only [stepEdge]
      congr 2; ext; dsimp
      rw [Nat.mod_add_mod]
    rw [heq]
    exact himax _ (Finset.mem_univ _)
  -- Contradict criticality of stepEdge imax using walk'.reverse
  have hrev_edges : ∀ {x y : Fin t} (p : SubWalk (E.erase (stepEdge imax)) x y),
      p.reverse.edges = p.edges := by
    have happ : ∀ {x y z : Fin t} (p : SubWalk (E.erase (stepEdge imax)) x y)
        (q : SubWalk (E.erase (stepEdge imax)) y z), (p.append q).edges = p.edges + q.edges := by
      intro x y z p q
      induction p with
      | nil _ => simp [SubWalk.append, SubWalk.edges]
      | cons _ rest ihp => simp [SubWalk.append, SubWalk.edges, ihp]; omega
    intro x y p
    induction p with
    | nil _ => rfl
    | cons _ rest ih => simp [SubWalk.reverse, happ, SubWalk.edges, ih]
  have hrev_mem : ∀ {x y : Fin t} (p : SubWalk (E.erase (stepEdge imax)) x y) (e' : Sym2 (Fin t)),
      e' ∈ p.reverse.edgeList ↔ e' ∈ p.edgeList := by
    have happ : ∀ {x y z : Fin t} (p : SubWalk (E.erase (stepEdge imax)) x y)
        (q : SubWalk (E.erase (stepEdge imax)) y z),
        (p.append q).edgeList = p.edgeList ++ q.edgeList := by
      intro x y z p q
      induction p with
      | nil _ => rfl
      | cons _ rest ihp => simp [SubWalk.append, SubWalk.edgeList, ihp]
    intro x y p e'
    induction p with
    | nil _ => simp [SubWalk.reverse, SubWalk.edgeList]
    | cons _ rest ih =>
      simp [SubWalk.reverse, happ, SubWalk.edgeList, ih, Sym2.eq_swap, or_comm]
  exact (hstep_crit imax).2 (C.verts imax) (C.verts ⟨(imax.val + 1) % L, Nat.mod_lt _ hLpos⟩) rfl
    ⟨walk'.reverse, by rw [hrev_edges, hwalk'_edges]; omega,
     fun e' he' => hwalk'_wt e' ((hrev_mem walk' e').mp he')⟩

/-- **Lemma 6.2 (`lem:critical`) for simple weighted graphs**: a loopless edge set `E`
on `t` vertices with any weight function `w` has at most `2 * t` critical edges. -/
theorem card_criticalSimpleEdges_le {t : ℕ} (E : Finset (Sym2 (Fin t)))
    (hloopless : ∀ e ∈ E, ¬ e.IsDiag) (w : Sym2 (Fin t) → ℝ) :
    (criticalSimpleEdges E w).card ≤ 2 * t := by
  have hcrit_loopless : ∀ e ∈ criticalSimpleEdges E w, ¬ e.IsDiag :=
    fun e he => hloopless e (Finset.mem_filter.mp he).1
  exact card_edges_le_two_mul_of_girth_gt (criticalSimpleEdges E w) hcrit_loopless
    (criticalSimpleEdges_no_short_cycle E w)

/-- Wrapper of Lemma 6.2 for `SimpleWeightedGraph t`. -/
theorem SimpleWeightedGraph.card_critical_le {t : ℕ} (G : SimpleWeightedGraph t) :
    (criticalSimpleEdges G.E G.w).card ≤ 2 * t :=
  card_criticalSimpleEdges_le G.E G.loopless G.w

end SSSP.Routing
