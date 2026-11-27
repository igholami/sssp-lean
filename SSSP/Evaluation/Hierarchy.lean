import SSSP.Model.Graph
import SSSP.Model.CostModel
import Mathlib.Tactic

/-!
# Ordered Hierarchies and Seeded Ordered Hierarchies (Section 4, Definitions 4.1 & 4.2)

Defines directed state graphs projecting to an undirected physical multigraph,
ordered hierarchies with light-arc acyclicity and physical connecting trees,
seeded ordered hierarchies with feasible initial offers, tight witnesses,
protected states, and the prefix-tightness lemma.
-/

set_option autoImplicit false

namespace SSSP.Evaluation

open SSSP.Model

/-- A finite directed graph on `N` states and `M` arcs with nonnegative real lengths
projecting onto an undirected physical `Multigraph`. -/
structure StateGraph (phys : Multigraph) where
  N : ℕ
  M : ℕ
  src : Fin M → Fin N
  dst : Fin M → Fin N
  len : Fin M → ℝ
  len_nonneg : ∀ e, 0 ≤ len e
  proj : Fin N → Fin phys.n
  arc_feasible : ∀ e, phys.dist (proj (src e)) (proj (dst e)) ≤ (len e : WithTop ℝ)
  outAdj : Fin N → List (Fin M)
  outAdj_mem : ∀ x e, e ∈ outAdj x ↔ src e = x
  outAdj_nodup : ∀ x, (outAdj x).Nodup
  outAdj_sum_len : (∑ x : Fin N, (outAdj x).length) = M

namespace StateGraph

variable {phys : Multigraph} (D : StateGraph phys)

/-- Directed walk in the state graph `D`. -/
inductive Walk : Fin D.N → Fin D.N → Type
  | nil (x : Fin D.N) : Walk x x
  | cons {x y z : Fin D.N} (e : Fin D.M) (hsrc : D.src e = x) (hdst : D.dst e = y)
      (rest : Walk y z) : Walk x z

namespace Walk

variable {D}

def len : ∀ {x y : Fin D.N}, D.Walk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons e _ _ rest => D.len e + rest.len

theorem len_nonneg : ∀ {x y : Fin D.N} (p : D.Walk x y), 0 ≤ p.len
  | _, _, .nil _ => le_refl 0
  | _, _, .cons e _ _ rest => add_nonneg (D.len_nonneg e) rest.len_nonneg

def edges : ∀ {x y : Fin D.N}, D.Walk x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ rest => rest.edges + 1

def append : ∀ {x y z : Fin D.N}, D.Walk x y → D.Walk y z → D.Walk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h1 h2 rest, q => .cons e h1 h2 (rest.append q)

theorem len_append : ∀ {x y z : Fin D.N} (p : D.Walk x y) (q : D.Walk y z),
    (p.append q).len = p.len + q.len
  | _, _, _, .nil _, q => by simp [append, len]
  | _, _, _, .cons e h1 h2 rest, q => by simp [append, len, rest.len_append q, add_assoc]

/-- Every state walk projects to a physical distance upper bound. -/
theorem phys_dist_le : ∀ {x y : Fin D.N} (p : D.Walk x y),
    phys.dist (D.proj x) (D.proj y) ≤ (p.len : WithTop ℝ)
  | x, _, .nil _ => by
    simp only [len]
    rw [phys.dist_self]
  | x, z, .cons e h1 h2 rest => by
    simp only [len, WithTop.coe_add]
    have hstep : phys.dist (D.proj x) (D.proj (D.dst e)) ≤ (D.len e : WithTop ℝ) := by
      rw [← h1]; exact D.arc_feasible e
    have hrest : phys.dist (D.proj (D.dst e)) (D.proj z) ≤ (rest.len : WithTop ℝ) := by
      rw [h2]; exact rest.phys_dist_le
    exact (phys.dist_triangle _ _ _).trans (add_le_add hstep hrest)

end Walk

end StateGraph

/-- A certified bidirectional physical link between two states `x, y` of length
at most `bound`. -/
structure PhysLink {phys : Multigraph} (D : StateGraph phys) where
  x : Fin D.N
  y : Fin D.N
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  certified : phys.dist (D.proj x) (D.proj y) ≤ (weight : WithTop ℝ)

/-- Definition 4.1 (`def:hier`): An ordered hierarchy over a state graph `D`. -/
structure OrderedHierarchy {phys : Multigraph} (D : StateGraph phys) where
  /-- Number of hierarchy nodes (leaves + internal nodes). -/
  K : ℕ
  /-- Parent pointer of the rooted hierarchy forest (`none` for roots). -/
  parent : Fin K → Option (Fin K)
  /-- Depth of each hierarchy node (`0` at roots, `depth p + 1` for child of `p`). -/
  depth : Fin K → ℕ
  depth_root : ∀ u, parent u = none → depth u = 0
  depth_child : ∀ u p, parent u = some p → depth u = depth p + 1
  /-- Leaf map embedding each state into a distinct leaf of the forest. -/
  leaf : Fin D.N → Fin K
  leaf_inj : Function.Injective leaf
  leaf_is_leaf : ∀ x u, parent u ≠ some (leaf x)
  /-- Every non-leaf (internal) node has at least two children. -/
  isInternal : Fin K → Bool
  isInternal_iff : ∀ u, isInternal u = true ↔ u ∉ Set.range leaf
  internal_deg_ge_two : ∀ u, isInternal u = true →
    2 ≤ (Finset.univ.filter fun c : Fin K => parent c = some u).card
  /-- Positive height `h(C)` on internal nodes, nondecreasing towards the root. -/
  height : Fin K → ℝ
  height_pos : ∀ u, isInternal u = true → 0 < height u
  height_mono : ∀ u p, isInternal u = true → parent u = some p → height u ≤ height p
  /-- Connection constant `c0 ≥ 1` (e.g., `c0 = 2`). -/
  c0 : ℝ
  c0_ge_one : 1 ≤ c0
  /-- Certified physical connecting links on children of each internal node,
  each of weight `≤ c0 * height C`, spanning the children of `C`. -/
  links : List (PhysLink D)
  /-- Each internal node has an acyclic topological rank on its children for all
  interchild arcs of length `< height C`, and the roots have an acyclic rank
  on all interroot arcs. -/
  rootRank : Fin K → ℕ
  childRank : Fin K → Fin K → ℕ
  /-- Ancestor relation: `isAnc a u` means `a` is an ancestor of `u` (possibly `a = u`). -/
  isAnc : Fin K → Fin K → Prop
  isAnc_refl : ∀ u, isAnc u u
  isAnc_parent : ∀ u p, parent u = some p → ∀ a, isAnc a u ↔ a = u ∨ isAnc a p
  /-- Root of each node's tree. -/
  rootOf : Fin K → Fin K
  rootOf_isRoot : ∀ u, parent (rootOf u) = none
  rootOf_anc : ∀ u, isAnc (rootOf u) u
  /-- Interroot arcs strictly increase `rootRank`. -/
  root_acyclic : ∀ e : Fin D.M,
    rootOf (leaf (D.src e)) ≠ rootOf (leaf (D.dst e)) →
    rootRank (rootOf (leaf (D.src e))) < rootRank (rootOf (leaf (D.dst e)))
  /-- Light interchild arcs (length `< height C`) strictly increase `childRank C`. -/
  light_acyclic : ∀ (C c1 c2 : Fin K) (e : Fin D.M),
    isInternal C = true →
    parent c1 = some C → parent c2 = some C → c1 ≠ c2 →
    isAnc c1 (leaf (D.src e)) → isAnc c2 (leaf (D.dst e)) →
    D.len e < height C →
    childRank C c1 < childRank C c2
  /-- For every internal node `C`, the links in `links` between states below `C`
  of weight `≤ c0 * height C` connect all children of `C`. -/
  children_connected : ∀ (C : Fin K), isInternal C = true →
    ∀ (c1 c2 : Fin K), parent c1 = some C → parent c2 = some C →
      Relation.ReflTransGen
        (fun a b : Fin K =>
          parent a = some C ∧ parent b = some C ∧
          ∃ lk ∈ links, lk.weight ≤ c0 * height C ∧
            ((isAnc a (leaf lk.x) ∧ isAnc b (leaf lk.y)) ∨
             (isAnc b (leaf lk.x) ∧ isAnc a (leaf lk.y))))
        c1 c2

  /-- Stored comparison thresholds. Semantic constructors may use the default;
  the implemented normalizer materializes these entries with counted additions. -/
  linkBoundHeight : Fin K → ℝ := fun u => c0 * height u
  linkBoundHeight_eq : ∀ u, linkBoundHeight u = c0 * height u := by
    intro u
    rfl

/-- Target distance `δ(v) = min_i { c_i + d(v_i, v) }` from a finite list of
weighted physical sources `(v_i, c_i)`. -/
noncomputable def targetDist (phys : Multigraph)
    (sources : List (Fin phys.n × ℝ)) (v : Fin phys.n) : WithTop ℝ :=
  (sources.map fun sc => (sc.2 : WithTop ℝ) + phys.dist sc.1 v).foldr min ⊤

theorem targetDist_le_source (phys : Multigraph)
    (sources : List (Fin phys.n × ℝ)) (v : Fin phys.n)
    {s : Fin phys.n} {c : ℝ} (hmem : (s, c) ∈ sources) :
    targetDist phys sources v ≤ (c : WithTop ℝ) + phys.dist s v := by
  unfold targetDist
  induction sources with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih htl)

theorem targetDist_le_add_dist (phys : Multigraph)
    (sources : List (Fin phys.n × ℝ)) (u v : Fin phys.n) :
    targetDist phys sources v ≤ targetDist phys sources u + phys.dist u v := by
  unfold targetDist
  induction sources with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases le_total ((hd.2 : WithTop ℝ) + phys.dist hd.1 u)
        ((tl.map fun sc => (sc.2 : WithTop ℝ) + phys.dist sc.1 u).foldr min ⊤) with hle | hle
    · rw [min_eq_left hle]
      refine le_trans (min_le_left _ _) ?_
      rw [add_assoc]
      exact add_le_add_right (phys.dist_triangle hd.1 u v) _
    · rw [min_eq_right hle]
      exact le_trans (min_le_right _ _) ih

/-- Single-source specialization `sources = [(s, 0)]` equals `phys.dist s v`. -/
theorem targetDist_single (phys : Multigraph) (s v : Fin phys.n) :
    targetDist phys [(s, 0)] v = phys.dist s v := by
  simp [targetDist]

/-- Definition 4.2 (`def:seeded`): A seeded ordered hierarchy. -/
structure SeededOrderedHierarchy {phys : Multigraph} (D : StateGraph phys) extends
    OrderedHierarchy D where
  sources : List (Fin phys.n × ℝ)
  initOffer : Fin D.N → WithTop ℝ
  init_feasible : ∀ x, targetDist phys sources (D.proj x) ≤ initOffer x

namespace SeededOrderedHierarchy

variable {phys : Multigraph} {D : StateGraph phys} (H : SeededOrderedHierarchy D)

/-- A tight witness to state `y` is a state walk from some `x` to `y` whose
initial offer plus walk length equals `δ(π(y))` (and is finite). -/
structure TightWitness (y : Fin D.N) where
  start : Fin D.N
  walk : D.Walk start y
  startVal : ℝ
  init_eq : H.initOffer start = (startVal : WithTop ℝ)
  tight : ((startVal + walk.len : ℝ) : WithTop ℝ) = targetDist phys H.sources (D.proj y)

/-- State `y` is protected if it admits a tight witness. -/
def Protected (y : Fin D.N) : Prop := Nonempty (H.TightWitness y)

/-- Every prefix of a tight witness is tight (Section 4, immediately after Definition 4.2). -/
theorem prefix_tight {x y z : Fin D.N} {d0 : ℝ}
    (hinit : H.initOffer x = (d0 : WithTop ℝ))
    (p : D.Walk x y) (q : D.Walk y z)
    (htight : ((d0 + (p.append q).len : ℝ) : WithTop ℝ) = targetDist phys H.sources (D.proj z)) :
    ((d0 + p.len : ℝ) : WithTop ℝ) = targetDist phys H.sources (D.proj y) := by
  apply le_antisymm
  · -- Upper bound: if d0 + p.len > δ(π(y)), then δ(π(z)) ≤ δ(π(y)) + q.len < d0 + p.len + q.len
    have htri := targetDist_le_add_dist phys H.sources (D.proj y) (D.proj z)
    have hq := q.phys_dist_le
    have hle_z : targetDist phys H.sources (D.proj z) ≤
        targetDist phys H.sources (D.proj y) + (q.len : WithTop ℝ) :=
      htri.trans (add_le_add_right hq _)
    rw [← htight, p.len_append q] at hle_z
    cases hdy : targetDist phys H.sources (D.proj y) with
    | top => exact le_top
    | coe dy =>
      rw [hdy, ← WithTop.coe_add] at hle_z
      have hreal : d0 + (p.len + q.len) ≤ dy + q.len := WithTop.coe_le_coe.mp hle_z
      exact WithTop.coe_le_coe.mpr (by linarith)
  · -- Lower bound: feasibility of initOffer x + physical projection of p
    have hf := H.init_feasible x
    rw [hinit] at hf
    have hp := p.phys_dist_le
    have htri := targetDist_le_add_dist phys H.sources (D.proj x) (D.proj y)
    calc targetDist phys H.sources (D.proj y)
        ≤ targetDist phys H.sources (D.proj x) + phys.dist (D.proj x) (D.proj y) := htri
      _ ≤ (d0 : WithTop ℝ) + (p.len : WithTop ℝ) := add_le_add hf hp
      _ = ((d0 + p.len : ℝ) : WithTop ℝ) := (WithTop.coe_add d0 p.len).symm

end SeededOrderedHierarchy

end SSSP.Evaluation
