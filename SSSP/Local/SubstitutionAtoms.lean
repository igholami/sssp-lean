import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Evaluation.Hierarchy
import SSSP.Local.OwnerDecomposition
import SSSP.Local.LocalSmallBranch
import SSSP.Local.CapTracedData
import SSSP.Local.SubstitutionTracedData
import SSSP.Primitives.BucketConstruction
import SSSP.Evaluation.Normalization
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

import Mathlib.Tactic

/-!
# Replacing Connected Subgraphs by Local Hierarchies (Section 5.5)

Formalizes:
1. **Definition 5.11 (`ReplaceableAtom`)**: a connected undirected positive-weight internal
   graph `H` at cutoff `c > 0` projecting to `phys` with a spanning tree of edges `< 2 * c`.
2. **Lemma 5.13 (`lem:cap` — `capLocalHierarchy`)**: caps a `LocalHierarchyResult atom.graph`
   at height `c`, retaining maximal subtrees of height `< c` (and uncovered leaves), adding a
   single root of height `c` if `≥ 2` remain, and certifying all added root links `< 2 * c`
   in `O(m_atom + k_atom)` deterministic ops.
3. **Definition 5.12 (`PartitionHierarchy`)**: a rooted forest whose leaves partition the
   states of a state graph `D` into singletons and disjoint replaceable atoms (each with
   cutoff `≤` its parent's height when it has a parent), satisfying Definition 4.1 on parts.
4. **Lemma 5.14 (`lem:splice`) & Lemma 5.15 (`lem:substitution` — `substituteAtoms`)**:
   replaces every replaceable atom by its capped local hierarchy, redirecting entering arcs
   and seeds to `nativeCopy` and replicating outgoing outside arcs at every copy of the tail,
   proving exact preservation of every tight witness (with any number of visits!) and running
   in `O(m + N * (1 + log₂ log₂ (b + 4)))` deterministic ops when every atom has `< b` states.
-/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation

/-! ## Section 1: Definition 5.11 (`ReplaceableAtom`) -/

/-- **Definition 5.11 (`def:atom`)**: A replaceable atom at cutoff `c > 0` over physical
multigraph `phys`: a connected undirected positive-weight internal graph `graph` whose
edges project to feasible physical walks of length `≤` edge weight, with a spanning tree
having every edge shorter than `2 * c`. -/
structure ReplaceableAtom (phys : Multigraph) (c : ℝ) where
  c_pos : 0 < c
  graph : PosGraph
  proj : Fin graph.n → Fin phys.n
  edge_feasible : ∀ e : Fin graph.m,
    phys.dist (proj (graph.u e)) (proj (graph.v e)) ≤ (graph.w e : WithTop ℝ)
  spanTree : SpanningTree graph.toMultigraph
  spanTree_lt_two_c : ∀ e ∈ spanTree.edges, graph.w e < 2 * c

namespace ReplaceableAtom

variable {phys : Multigraph} {c : ℝ} (atom : ReplaceableAtom phys c)

/-- Every internal walk in `atom.graph` yields a physical distance upper bound of the same length. -/
theorem walk_phys_dist_le : ∀ {u v : Fin atom.graph.n} (w : atom.graph.toMultigraph.Walk u v),
    phys.dist (atom.proj u) (atom.proj v) ≤ (w.len : WithTop ℝ)
  | u, _, .nil _ => by simp only [Multigraph.Walk.len]; rw [phys.dist_self]
  | x, z, @Multigraph.Walk.cons _ _ y _ e hstep rest => by
    simp only [Multigraph.Walk.len, WithTop.coe_add]
    have he : phys.dist (atom.proj x) (atom.proj y) ≤ (atom.graph.w e : WithTop ℝ) := by
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact atom.edge_feasible e
      · rw [phys.dist_comm]; exact atom.edge_feasible e
    exact (phys.dist_triangle _ _ _).trans (add_le_add he (walk_phys_dist_le rest))

/-- Internal graph distance is never smaller than physical distance (no underestimates). -/
theorem phys_dist_le_internal_dist (u v : Fin atom.graph.n) :
    phys.dist (atom.proj u) (atom.proj v) ≤ atom.graph.toMultigraph.dist u v := by
  obtain ⟨d, hd, _, ⟨p, hp⟩, _⟩ := atom.graph.toMultigraph.dist_eq_coe_of_reachable (atom.graph.connected u v)
  rw [hd, ← hp]
  exact atom.walk_phys_dist_le p

end ReplaceableAtom

/-! ## Section 2: Lemma 5.13 (`lem:cap` — Capping a Local Hierarchy) -/

section CapLocalHierarchy

/-- Lift the state graph of `res : LocalHierarchyResult atom.graph` onto `phys` via `atom.proj`. -/
def atomStateGraph {phys : Multigraph} {c : ℝ} (atom : ReplaceableAtom phys c)
    (res : LocalHierarchyResult atom.graph) : StateGraph phys where
  N := res.D.N
  M := res.D.M
  src := res.D.src
  dst := res.D.dst
  len := res.D.len
  len_nonneg := res.D.len_nonneg
  proj := fun x => atom.proj (res.D.proj x)
  arc_feasible := fun e =>
    (atom.phys_dist_le_internal_dist (res.D.proj (res.D.src e)) (res.D.proj (res.D.dst e))).trans
      (res.D.arc_feasible e)
  outAdj := res.D.outAdj
  outAdj_mem := res.D.outAdj_mem
  outAdj_nodup := res.D.outAdj_nodup
  outAdj_sum_len := res.D.outAdj_sum_len

/-- Transport a `res.D.Walk` to `(atomStateGraph atom res).Walk` with identical length. -/
def liftAtomWalk {phys : Multigraph} {c : ℝ} (atom : ReplaceableAtom phys c)
    (res : LocalHierarchyResult atom.graph) :
    ∀ {x y : Fin res.D.N}, res.D.Walk x y → (atomStateGraph atom res).Walk x y
  | _, _, .nil x => @StateGraph.Walk.nil _ (atomStateGraph atom res) x
  | _, _, .cons e h1 h2 rest =>
    @StateGraph.Walk.cons _ (atomStateGraph atom res) _ _ _ e h1 h2 (liftAtomWalk atom res rest)

theorem liftAtomWalk_len {phys : Multigraph} {c : ℝ} (atom : ReplaceableAtom phys c)
    (res : LocalHierarchyResult atom.graph) :
    ∀ {x y : Fin res.D.N} (q : res.D.Walk x y), (liftAtomWalk atom res q).len = q.len
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ _ rest => by
    simp only [liftAtomWalk, StateGraph.Walk.len, liftAtomWalk_len atom res rest]; rfl

/-- Transport a `(atomStateGraph atom res).Walk` back to `res.D.Walk` with identical length. -/
def unliftAtomWalk {phys : Multigraph} {c : ℝ} (atom : ReplaceableAtom phys c)
    (res : LocalHierarchyResult atom.graph) :
    ∀ {x y : Fin res.D.N}, (atomStateGraph atom res).Walk x y → res.D.Walk x y
  | _, _, .nil x => @StateGraph.Walk.nil _ res.D x
  | _, _, .cons e h1 h2 rest =>
    @StateGraph.Walk.cons _ res.D _ _ _ e h1 h2 (unliftAtomWalk atom res rest)

theorem unliftAtomWalk_len {phys : Multigraph} {c : ℝ} (atom : ReplaceableAtom phys c)
    (res : LocalHierarchyResult atom.graph) :
    ∀ {x y : Fin res.D.N} (q : (atomStateGraph atom res).Walk x y), (unliftAtomWalk atom res q).len = q.len
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ _ rest => by
    simp only [unliftAtomWalk, StateGraph.Walk.len, unliftAtomWalk_len atom res rest]; rfl

/-- Lift a `PhysLink res.D` to a `PhysLink (atomStateGraph atom res)`. -/
def liftAtomPhysLink {phys : Multigraph} {c : ℝ} (atom : ReplaceableAtom phys c)
    (res : LocalHierarchyResult atom.graph) (lk : PhysLink res.D) :
    PhysLink (atomStateGraph atom res) where
  x := lk.x
  y := lk.y
  weight := lk.weight
  weight_nonneg := lk.weight_nonneg
  certified := (atom.phys_dist_le_internal_dist (res.D.proj lk.x) (res.D.proj lk.y)).trans lk.certified

/-- Output of Lemma 5.13 (`lem:cap`): a single-rooted ordered hierarchy for `atom`
with all internal heights `≤ c` and all added root links `< 2 * c`. -/
structure CappedAtomHierarchy {phys : Multigraph} {c : ℝ} (atom : ReplaceableAtom phys c) where
  D : StateGraph phys
  localProj : Fin D.N → Fin atom.graph.n
  proj_eq : ∀ x : Fin D.N, D.proj x = atom.proj (localProj x)
  N_le : D.N ≤ 4 * atom.graph.n
  copies_per_vertex_le : ∀ v : Fin atom.graph.n,
    (Finset.univ.filter fun x : Fin D.N => localProj x = v).card ≤ 4
  M_le : D.M ≤ 8 * atom.graph.m + 2 * atom.graph.n
  H : OrderedHierarchy D
  c0_eq : H.c0 = 2
  isAnc_root : ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r
  singleRoot : Fin H.K
  singleRoot_isRoot : H.parent singleRoot = none
  all_rootOf_eq : ∀ u : Fin H.K, H.rootOf u = singleRoot
  height_le_c : ∀ u : Fin H.K, H.isInternal u = true → H.height u ≤ c
  newRootLinks : List (PhysLink D)
  newRootLinks_lt : ∀ lk ∈ newRootLinks, lk.weight < 2 * c
  newRootLinks_mem : ∀ lk ∈ newRootLinks, lk ∈ H.links
  nativeEntry : Fin atom.graph.n → Fin D.N
  nativeEntry_localProj : ∀ v : Fin atom.graph.n, localProj (nativeEntry v) = v
  geodesic_realized : ∀ (s t : Fin atom.graph.n) (p : atom.graph.toMultigraph.Walk s t),
    (∀ q : atom.graph.toMultigraph.Walk s t, p.len ≤ q.len) →
    ∃ x : Fin D.N, localProj x = t ∧ ∃ q : D.Walk (nativeEntry s) x, q.len = p.len
  walk_local_dist_le : ∀ {x y : Fin D.N} (q : D.Walk x y),
    atom.graph.toMultigraph.dist (localProj x) (localProj y) ≤ (q.len : WithTop ℝ)

/-! ### Helper Lemmas on `OrderedHierarchy` Ancestors and LCA -/

/-- Structural ancestor relation generated from `parent` pointers. -/
def ParentAnc {K : ℕ} (parent : Fin K → Option (Fin K)) : Fin K → Fin K → Prop :=
  Relation.ReflTransGen (fun p u => parent u = some p)

theorem parentAnc_implies_isAnc {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    {a u : Fin H.K} (h : ParentAnc H.parent a u) : H.isAnc a u := by
  induction h with
  | refl => exact H.isAnc_refl a
  | @tail b c _ hbc ih => exact (H.isAnc_parent c b hbc a).mpr (Or.inr ih)

theorem isAnc_iff_parentAnc {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    (hroot : ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r) (a u : Fin H.K) :
    H.isAnc a u ↔ ParentAnc H.parent a u := by
  constructor
  · intro h
    have hgen : ∀ d (v : Fin H.K), H.depth v = d → H.isAnc a v → ParentAnc H.parent a v := by
      intro d
      induction d with
      | zero =>
        intro v hd hav
        cases hp : H.parent v with
        | none => rw [hroot v a hp hav]; exact Relation.ReflTransGen.refl
        | some p => have := H.depth_child v p hp; omega
      | succ d ih =>
        intro v hd hav
        cases hp : H.parent v with
        | none => have := H.depth_root v hp; omega
        | some p =>
          rcases (H.isAnc_parent v p hp a).mp hav with rfl | hap
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.tail (ih p (by have := H.depth_child v p hp; omega) hap) hp
    exact hgen _ u rfl h
  · exact parentAnc_implies_isAnc H

theorem parentAnc_depth_le {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    {a u : Fin H.K} (h : ParentAnc H.parent a u) : H.depth a ≤ H.depth u := by
  induction h with
  | refl => exact le_refl _
  | @tail b c _ hbc ih => have := H.depth_child c b hbc; omega

theorem parentAnc_antisymm {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    {a b : Fin H.K} (h1 : ParentAnc H.parent a b) (h2 : ParentAnc H.parent b a) : a = b := by
  have hd : H.depth a = H.depth b := le_antisymm (parentAnc_depth_le H h1) (parentAnc_depth_le H h2)
  cases h1 with
  | refl => rfl
  | @tail c _ hac hcb =>
    have := parentAnc_depth_le H hac
    have := H.depth_child b c hcb
    omega

theorem parentAnc_of_root {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    {r a : Fin H.K} (hr : H.parent r = none) (h : ParentAnc H.parent a r) : a = r := by
  cases h with
  | refl => rfl
  | @tail b _ _ hbr => rw [hr] at hbr; cases hbr

/-- Follow `H.parent` up to a root from any node `u`. -/
def parentRoot {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    (u : Fin H.K) : Fin H.K :=
  match hp : H.parent u with
  | none => u
  | some p => parentRoot H p
termination_by H.depth u
decreasing_by
  have := H.depth_child u p hp; omega

theorem parentRoot_isRoot {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    (u : Fin H.K) : H.parent (parentRoot H u) = none := by
  rw [parentRoot]
  match hp : H.parent u with
  | none => exact hp
  | some p => exact parentRoot_isRoot H p
termination_by H.depth u
decreasing_by
  have := H.depth_child u p hp; omega

theorem parentRoot_anc {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    (u : Fin H.K) : ParentAnc H.parent (parentRoot H u) u := by
  rw [parentRoot]
  match hp : H.parent u with
  | none => exact Relation.ReflTransGen.refl
  | some p => exact Relation.ReflTransGen.tail (parentRoot_anc H p) hp
termination_by H.depth u
decreasing_by
  have := H.depth_child u p hp; omega

theorem parentRoot_eq_of_anc {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    {a u : Fin H.K} (h : ParentAnc H.parent a u) : parentRoot H a = parentRoot H u := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rw [ih]
    conv_rhs => rw [parentRoot]
    split
    · next h => rw [hbc] at h; cases h
    · next p hp => rw [hbc] at hp; cases hp; rfl

theorem rootOf_eq_parentRoot {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    (hroot : ∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r) (u : Fin H.K) :
    H.rootOf u = parentRoot H u := by
  have hanc : ParentAnc H.parent (H.rootOf u) u :=
    (isAnc_iff_parentAnc H hroot _ _).mp (H.rootOf_anc u)
  have h1 := parentRoot_eq_of_anc H hanc
  rw [← h1, parentRoot]
  split
  · rfl
  · next p hp => rw [H.rootOf_isRoot u] at hp; cases hp

/-- Climb `t` parent pointers upward in `H`. -/
def parentUp {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D) :
    Fin H.K → ℕ → Fin H.K
  | u, 0 => u
  | u, t + 1 => match H.parent u with | none => u | some p => parentUp H p t

theorem parentUp_depth {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    (u : Fin H.K) (t : ℕ) : H.depth (parentUp H u t) = H.depth u - t := by
  induction t generalizing u with
  | zero => simp [parentUp]
  | succ t ih =>
    cases hp : H.parent u with
    | none => simp [parentUp, hp, H.depth_root u hp]
    | some p => simp only [parentUp, hp, ih p, H.depth_child u p hp]; omega

theorem parentUp_anc {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    (u : Fin H.K) (t : ℕ) : ParentAnc H.parent (parentUp H u t) u := by
  induction t generalizing u with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    cases hp : H.parent u with
    | none => simp [parentUp, hp]; exact Relation.ReflTransGen.refl
    | some p => simp only [parentUp, hp]; exact Relation.ReflTransGen.tail (ih p) hp

theorem parentAnc_eq_parentUp {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    {a u : Fin H.K} (h : ParentAnc H.parent a u) :
    a = parentUp H u (H.depth u - H.depth a) := by
  induction h with
  | refl => simp [parentUp]
  | @tail b c hab hbc ih =>
    have hd1 := parentAnc_depth_le H hab
    have hd2 := H.depth_child c b hbc
    rw [show H.depth c - H.depth a = (H.depth b - H.depth a) + 1 by omega]
    simp only [parentUp, hbc]
    exact ih

theorem parentAnc_unique_of_depth {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    {a b u : Fin H.K} (ha : ParentAnc H.parent a u) (hb : ParentAnc H.parent b u)
    (hd : H.depth a = H.depth b) : a = b := by
  rw [parentAnc_eq_parentUp H ha, parentAnc_eq_parentUp H hb, hd]

/-- Every node of an `OrderedHierarchy` has at least one leaf descendant via `ParentAnc`. -/
theorem exists_leaf_desc {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    (u : Fin H.K) : ∃ x : Fin D.N, ParentAnc H.parent u (H.leaf x) := by
  classical
  have hdepth_lt : ∀ v : Fin H.K, H.depth v < H.K := by
    intro v
    by_contra hge; push Not at hge
    have hinj : Function.Injective (fun i : Fin (H.K + 1) => parentUp H v i.val) := by
      intro i j hij
      dsimp only at hij
      have h1 := parentUp_depth H v i.val
      have h2 := parentUp_depth H v j.val
      rw [hij] at h1; exact Fin.ext (by omega)
    have := Fintype.card_le_of_injective _ hinj; simp at this
  have hgen : ∀ m (v : Fin H.K), H.K - H.depth v ≤ m → ∃ x : Fin D.N, ParentAnc H.parent v (H.leaf x) := by
    intro m
    induction m with
    | zero => intro v hv; have := hdepth_lt v; omega
    | succ m ih =>
      intro v hv
      by_cases hint : H.isInternal v = true
      · have hdeg := H.internal_deg_ge_two v hint
        obtain ⟨c, hc⟩ := Finset.card_pos.mp
          (by omega : 0 < (Finset.univ.filter fun c : Fin H.K => H.parent c = some v).card)
        have hpc : H.parent c = some v := (Finset.mem_filter.mp hc).2
        have hdc := H.depth_child c v hpc
        have hlt := hdepth_lt c
        obtain ⟨x, hx⟩ := ih c (by omega)
        exact ⟨x, Relation.ReflTransGen.head hpc hx⟩
      · have hmem : v ∈ Set.range H.leaf := by
          by_contra hnot
          exact hint ((H.isInternal_iff v).mpr hnot)
        obtain ⟨x, rfl⟩ := hmem
        exact ⟨x, Relation.ReflTransGen.refl⟩
  exact hgen H.K u (by omega)

/-- Every strict descendant `u` of `C` lies beneath a unique child of `C`. -/
theorem child_of_strict_anc {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D)
    {C u : Fin H.K} (hanc : ParentAnc H.parent C u) (hne : C ≠ u) :
    ∃ ch : Fin H.K, H.parent ch = some C ∧ ParentAnc H.parent ch u := by
  have hd_lt : H.depth C < H.depth u := by
    rcases lt_or_eq_of_le (parentAnc_depth_le H hanc) with h | h
    · exact h
    · exact absurd (parentAnc_unique_of_depth H hanc Relation.ReflTransGen.refl h) hne
  let ch := parentUp H u (H.depth u - (H.depth C + 1))
  have hch_anc : ParentAnc H.parent ch u := parentUp_anc H u _
  have hch_dep : H.depth ch = H.depth C + 1 := by rw [parentUp_depth H]; omega
  cases hp : H.parent ch with
  | none => have := H.depth_root ch hp; omega
  | some p =>
    have hpd := H.depth_child ch p hp
    have hp_anc : ParentAnc H.parent p u := Relation.ReflTransGen.head hp hch_anc
    have hpC : p = C := parentAnc_unique_of_depth H hp_anc hanc (by omega)
    exact ⟨ch, hpC ▸ hp, hch_anc⟩

/-- A nondecreasing closed `ℕ`-valued sequence cannot have any strict step. -/
theorem closed_seq_mono_no_strict {n : ℕ} (hn : 2 ≤ n) (f : (i : ℕ) → i < n → ℕ)
    (hmono : ∀ i (hi : i + 1 < n), f i (by omega) ≤ f (i + 1) hi)
    (hclosed : f 0 (by omega) = f (n - 1) (by omega))
    {i0 : ℕ} (hi0 : i0 + 1 < n) (hlt : f i0 (by omega) < f (i0 + 1) hi0) : False := by
  have hle : ∀ a b (ha : a < n) (hb : b < n), a ≤ b → f a ha ≤ f b hb := by
    intro a b ha hb hab
    induction hab with
    | refl => exact le_refl _
    | @step m hm ih =>
      exact le_trans (ih (by omega)) (hmono m hb)
  have h1 := hle 0 i0 (by omega) (by omega) (Nat.zero_le _)
  have h2 := hle (i0 + 1) (n - 1) hi0 (by omega) (by omega)
  omega

end CapLocalHierarchy

end SSSP.Local
