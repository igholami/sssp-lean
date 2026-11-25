import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Evaluation.Hierarchy
import SSSP.Local.OwnerDecomposition
import SSSP.Local.LocalHierarchy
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
private theorem closed_seq_mono_no_strict {n : ℕ} (hn : 2 ≤ n) (f : (i : ℕ) → i < n → ℕ)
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

/-- Climb up `H.parent` to the maximal ancestor satisfying `retained`. -/
private def maxRetAncOf {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (retained : Fin H.K → Prop) [DecidablePred retained]
    (u : Fin H.K) : Fin H.K :=
  match hp : H.parent u with
  | none => u
  | some p => if retained p then maxRetAncOf H retained p else u
termination_by H.depth u
decreasing_by
  have := H.depth_child u p hp; omega

/-- **Lemma 5.13 (`lem:cap`)**: Construct the capped ordered hierarchy for a replaceable atom
`atom : ReplaceableAtom phys c` given `res : LocalHierarchyResult atom.graph`, in `O(m + k)` ops. -/
noncomputable def capLocalHierarchy {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) (res : LocalHierarchyResult atom.graph) :
    Comp (CappedAtomHierarchy atom) := by
  classical
  let Dp := atomStateGraph atom res
  let H0 := res.H
  let retained : Fin H0.K → Prop := fun u => H0.isInternal u = false ∨ H0.height u < c
  have hret_down : ∀ u p : Fin H0.K, H0.parent u = some p → retained p → retained u := by
    intro u p hp hretp
    by_cases hu : H0.isInternal u = true
    · right
      have hp_int : H0.isInternal p = true := by
        rw [H0.isInternal_iff]; rintro ⟨x, rfl⟩; exact H0.leaf_is_leaf x u hp
      rcases hretp with hpf | hplt
      · rw [hp_int] at hpf; cases hpf
      · exact lt_of_le_of_lt (H0.height_mono u p hu hp) hplt
    · exact Or.inl (Bool.eq_false_iff.mpr hu)
  have hret_anc_down : ∀ a u : Fin H0.K, ParentAnc H0.parent a u → retained a → retained u := by
    intro a u h ha
    induction h with
    | refl => exact ha
    | tail _ hbc ih => exact hret_down _ _ hbc ih
  have hleaf_ret : ∀ x : Fin Dp.N, retained (H0.leaf x) := fun x => Or.inl (by
    cases hi : H0.isInternal (H0.leaf x)
    · rfl
    · exfalso; exact ((H0.isInternal_iff _).mp hi) ⟨x, rfl⟩)
  let isMaxRet : Fin H0.K → Prop := fun u =>
    retained u ∧ ∀ p : Fin H0.K, H0.parent u = some p → ¬ retained p
  let maxRetSet : Finset (Fin H0.K) := Finset.univ.filter isMaxRet
  let maxRetAnc : Fin H0.K → Fin H0.K := maxRetAncOf H0 retained
  have hmaxRetAnc_spec : ∀ u : Fin H0.K, retained u →
      isMaxRet (maxRetAnc u) ∧ ParentAnc H0.parent (maxRetAnc u) u := by
    intro u hu
    have hgen : ∀ d (v : Fin H0.K), H0.depth v = d → retained v →
        isMaxRet (maxRetAnc v) ∧ ParentAnc H0.parent (maxRetAnc v) v := by
      intro d
      induction d with
      | zero =>
        intro v hd hv
        cases hp : H0.parent v with
        | none =>
          dsimp only [maxRetAnc]; rw [maxRetAncOf]
          split
          · exact ⟨⟨hv, fun _ h => by rw [hp] at h; cases h⟩, Relation.ReflTransGen.refl⟩
          · next _ h' => rw [hp] at h'; cases h'
        | some p => have := H0.depth_child v p hp; omega
      | succ d ih =>
        intro v hd hv
        cases hp : H0.parent v with
        | none => have := H0.depth_root v hp; omega
        | some p =>
          dsimp only [maxRetAnc]; rw [maxRetAncOf]
          split
          · next h' => rw [hp] at h'; cases h'
          · next p' hp' =>
            rw [hp] at hp'; cases hp'
            split_ifs with hretp
            · obtain ⟨hm, ha⟩ := ih p (by have := H0.depth_child v p hp; omega) hretp
              exact ⟨hm, Relation.ReflTransGen.tail ha hp⟩
            · exact ⟨⟨hv, fun p'' hp'' => by rw [hp] at hp''; cases hp''; exact hretp⟩, Relation.ReflTransGen.refl⟩
    exact hgen _ u rfl hu
  have hmaxRetAnc_eq_of_parent : ∀ {u p : Fin H0.K}, H0.parent u = some p → retained p →
      maxRetAnc u = maxRetAnc p := by
    intro u p hp hretp
    dsimp only [maxRetAnc]
    conv_lhs => rw [maxRetAncOf]
    split
    · next h' => rw [hp] at h'; cases h'
    · next p' hp' => rw [hp] at hp'; cases hp'; exact if_pos hretp
  have hmaxRetAnc_self : ∀ {u : Fin H0.K}, isMaxRet u → maxRetAnc u = u := by
    intro u ⟨_, hno⟩
    dsimp only [maxRetAnc]; rw [maxRetAncOf]
    split
    · rfl
    · next p hp => exact if_neg (hno p hp)
  have hmaxRetAnc_eq_of_anc : ∀ {m u : Fin H0.K}, isMaxRet m → ParentAnc H0.parent m u →
      maxRetAnc u = m := by
    intro m u hm hanc
    induction hanc with
    | refl => exact hmaxRetAnc_self hm
    | @tail b c hmb hbc ih =>
      have hretb : retained b := hret_anc_down m b hmb hm.1
      rw [hmaxRetAnc_eq_of_parent hbc hretb, ih]
  have hmaxRet_ne : maxRetSet.Nonempty := by
    let x0 : Fin Dp.N := res.nativeEntry ⟨0, atom.graph.n_pos⟩
    exact ⟨maxRetAnc (H0.leaf x0), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hmaxRetAnc_spec (H0.leaf x0) (hleaf_ret x0)).1⟩⟩
  let zeroLinks : List (PhysLink Dp) :=
    (List.finRange Dp.N).map fun x =>
      { x := x
        y := res.nativeEntry (res.D.proj x)
        weight := 0
        weight_nonneg := le_refl 0
        certified := by
          change phys.dist (atom.proj (res.D.proj x))
            (atom.proj (res.D.proj (res.nativeEntry (res.D.proj x)))) ≤ _
          rw [res.nativeEntry_proj, phys.dist_self] }
  let treeLinks : List (PhysLink Dp) :=
    atom.spanTree.edges.toList.map fun e =>
      { x := res.nativeEntry (atom.graph.u e)
        y := res.nativeEntry (atom.graph.v e)
        weight := atom.graph.w e
        weight_nonneg := atom.graph.w_nonneg e
        certified := by
          change phys.dist (atom.proj (res.D.proj (res.nativeEntry _)))
            (atom.proj (res.D.proj (res.nativeEntry _))) ≤ _
          rw [res.nativeEntry_proj, res.nativeEntry_proj]
          exact atom.edge_feasible e }
  let addedLinks : List (PhysLink Dp) := zeroLinks ++ treeLinks
  have hadded_lt : ∀ lk ∈ addedLinks, lk.weight < 2 * c := by
    intro lk hlk
    rcases List.mem_append.mp hlk with hz | ht
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; linarith [atom.c_pos]
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact atom.spanTree_lt_two_c e (Finset.mem_toList.mp he)
  let liftedOldLinks : List (PhysLink Dp) := H0.links.map (liftAtomPhysLink atom res)
  let cappedData : { H : OrderedHierarchy Dp //
      H.c0 = 2 ∧
      (∀ r a : Fin H.K, H.parent r = none → H.isAnc a r → a = r) ∧
      ∃ r : Fin H.K, H.parent r = none ∧ (∀ u, H.rootOf u = r) ∧
      (∀ u, H.isInternal u = true → H.height u ≤ c) ∧
      (∀ lk ∈ addedLinks, lk ∈ H.links) } := by
    by_cases h2 : 2 ≤ maxRetSet.card
    · -- Case 2: Add ONE new root `Sum.inr ()` of height `c` above all maximal retained nodes.
      let RetNode := { u : Fin H0.K // retained u }
      let NewNode := RetNode ⊕ Unit
      let K' : ℕ := Fintype.card NewNode
      let eqvN : NewNode ≃ Fin K' := Fintype.equivFin NewNode
      let toN : NewNode → Fin K' := eqvN
      let fromN : Fin K' → NewNode := eqvN.symm
      let newRoot : Fin K' := toN (Sum.inr ())
      let parentN : Fin K' → Option (Fin K') := fun w =>
        match fromN w with
        | Sum.inr () => none
        | Sum.inl y =>
          match H0.parent y.1 with
          | none => some newRoot
          | some p => if hp : retained p then some (toN (Sum.inl ⟨p, hp⟩)) else some newRoot
      have hparent_newRoot : parentN newRoot = none := by
        dsimp only [parentN, newRoot, fromN, toN]; rw [Equiv.symm_apply_apply]
      let depthN : Fin K' → ℕ := fun w =>
        match fromN w with
        | Sum.inr () => 0
        | Sum.inl y => H0.depth y.1 - H0.depth (maxRetAnc y.1) + 1
      have hdepth_rootN : ∀ w, parentN w = none → depthN w = 0 := by
        intro w hw; dsimp only [parentN, depthN] at hw ⊢
        cases h : fromN w with
        | inr _ => rfl
        | inl x =>
          rw [h] at hw; dsimp only at hw
          cases hp : H0.parent x.1 with
          | none => rw [hp] at hw; cases hw
          | some p => rw [hp] at hw; dsimp only at hw; split_ifs at hw <;> cases hw
      have hdepth_childN : ∀ w par, parentN w = some par → depthN w = depthN par + 1 := by
        intro w par hw; dsimp only [parentN, depthN] at hw ⊢
        cases h : fromN w with
        | inr _ => rw [h] at hw; cases hw
        | inl x =>
          rw [h] at hw; dsimp only at hw
          cases hp : H0.parent x.1 with
          | none =>
            rw [hp] at hw; dsimp only at hw
            have hpar : par = newRoot := (Option.some.inj hw).symm
            subst hpar
            have hmr : maxRetAnc x.1 = x.1 :=
              hmaxRetAnc_self ⟨x.2, fun _ h' => by rw [hp] at h'; cases h'⟩
            simp [newRoot, toN, fromN, hmr]
          | some p =>
            rw [hp] at hw; dsimp only at hw
            split_ifs at hw with hretp
            · have hpar : par = toN (Sum.inl ⟨p, hretp⟩) := (Option.some.inj hw).symm
              subst hpar
              simp only [fromN, toN, Equiv.symm_apply_apply]
              rw [hmaxRetAnc_eq_of_parent hp hretp]
              have hd1 := H0.depth_child x.1 p hp
              have hd2 := parentAnc_depth_le H0 (hmaxRetAnc_spec p hretp).2
              omega
            · have hpar : par = newRoot := (Option.some.inj hw).symm
              subst hpar
              have hmr : maxRetAnc x.1 = x.1 :=
                hmaxRetAnc_self ⟨x.2, fun p' hp' => by rw [hp] at hp'; cases hp'; exact hretp⟩
              simp [newRoot, toN, fromN, hmr]
      let leafN : Fin Dp.N → Fin K' := fun x => toN (Sum.inl ⟨H0.leaf x, hleaf_ret x⟩)
      have hleaf_injN : Function.Injective leafN := fun x y hxy =>
        H0.leaf_inj (congrArg Subtype.val (Sum.inl.inj (eqvN.injective hxy)))
      have hleaf_is_leafN : ∀ x w, parentN w ≠ some (leafN x) := by
        intro x w hw; dsimp only [parentN, leafN] at hw
        cases h : fromN w with
        | inr _ => rw [h] at hw; cases hw
        | inl y =>
          rw [h] at hw; dsimp only at hw
          cases hp : H0.parent y.1 with
          | none =>
            rw [hp] at hw; dsimp only at hw; have := eqvN.injective (Option.some.inj hw); cases this
          | some p =>
            rw [hp] at hw; dsimp only at hw
            split_ifs at hw with hretp
            · have h1 : p = H0.leaf x := congrArg (Subtype.val : RetNode → Fin H0.K) (Sum.inl.inj (eqvN.injective (Option.some.inj hw)))
              rw [h1] at hp; exact H0.leaf_is_leaf x y.1 hp
            · have := eqvN.injective (Option.some.inj hw); cases this
      let isIntN : Fin K' → Bool := fun w =>
        match fromN w with
        | Sum.inr () => true
        | Sum.inl y => H0.isInternal y.1
      have hisInt_iffN : ∀ w, isIntN w = true ↔ w ∉ Set.range leafN := by
        intro w; dsimp only [isIntN, leafN]
        cases h : fromN w with
        | inr _ =>
          simp only [true_iff, Set.mem_range, not_exists]
          intro x hx; have := congrArg fromN hx; rw [h] at this; simp [fromN, toN] at this
        | inl y =>
          rw [H0.isInternal_iff]
          simp only [Set.mem_range, not_exists]
          constructor
          · intro hnot x hx
            have h1 := congrArg fromN hx; rw [h] at h1
            dsimp only [fromN, toN] at h1; rw [Equiv.symm_apply_apply] at h1
            exact hnot x (congrArg (Subtype.val : RetNode → Fin H0.K) (Sum.inl.inj h1))
          · intro hnot x hx
            exact hnot x (eqvN.symm.injective (by simp [fromN, toN, h, Subtype.ext_iff, hx]))
      have hdeg2N : ∀ w, isIntN w = true →
          2 ≤ (Finset.univ.filter fun ch : Fin K' => parentN ch = some w).card := by
        intro w hw
        cases h : fromN w with
        | inr _ =>
          have hw_eq : w = newRoot := eqvN.symm.injective (by simp [fromN, toN, newRoot, h])
          subst hw_eq
          let f : { m : Fin H0.K // isMaxRet m } → Fin K' := fun m => toN (Sum.inl ⟨m.1, m.2.1⟩)
          have hfinj : Function.Injective f := fun a b hab => by
            have h1 := Sum.inl.inj (eqvN.injective hab)
            exact Subtype.ext (congrArg (Subtype.val : RetNode → Fin H0.K) h1)
          have hf_sub : (Finset.univ : Finset { m : Fin H0.K // isMaxRet m }).image f ⊆
              Finset.univ.filter fun ch : Fin K' => parentN ch = some newRoot := by
            intro ch hch
            obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hch
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [parentN, f, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only
            have hno := hm.2
            cases hp : H0.parent m with
            | none => rfl
            | some p => simp [hno p hp]
          calc 2 ≤ maxRetSet.card := h2
            _ = Fintype.card { m : Fin H0.K // isMaxRet m } := by rw [Fintype.card_subtype]
            _ = ((Finset.univ : Finset { m : Fin H0.K // isMaxRet m }).image f).card := by
                rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
            _ ≤ _ := Finset.card_le_card hf_sub
        | inl y =>
          have hy_int : H0.isInternal y.1 = true := by simpa [isIntN, h] using hw
          have hdeg0 := H0.internal_deg_ge_two y.1 hy_int
          let f : { ch : Fin H0.K // H0.parent ch = some y.1 } → Fin K' :=
            fun ch => toN (Sum.inl ⟨ch.1, hret_down ch.1 y.1 ch.2 y.2⟩)
          have hfinj : Function.Injective f := fun a b hab => by
            have h1 := Sum.inl.inj (eqvN.injective hab)
            exact Subtype.ext (congrArg (Subtype.val : RetNode → Fin H0.K) h1)
          have hf_sub : (Finset.univ : Finset { ch : Fin H0.K // H0.parent ch = some y.1 }).image f ⊆
              Finset.univ.filter fun ch : Fin K' => parentN ch = some w := by
            intro ch hch
            obtain ⟨⟨c0, hc0⟩, _, rfl⟩ := Finset.mem_image.mp hch
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [parentN, f, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only
            rw [hc0]; dsimp only; rw [dif_pos y.2]
            congr 1; exact eqvN.symm.injective (by simp [fromN, toN, h])
          calc 2 ≤ (Finset.univ.filter fun c0 : Fin H0.K => H0.parent c0 = some y.1).card := hdeg0
            _ = Fintype.card { ch : Fin H0.K // H0.parent ch = some y.1 } := by rw [Fintype.card_subtype]
            _ = ((Finset.univ : Finset { ch : Fin H0.K // H0.parent ch = some y.1 }).image f).card := by
                rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
            _ ≤ _ := Finset.card_le_card hf_sub
      let heightN : Fin K' → ℝ := fun w =>
        match fromN w with
        | Sum.inr () => c
        | Sum.inl y => H0.height y.1
      have hheight_posN : ∀ w, isIntN w = true → 0 < heightN w := by
        intro w hw; dsimp only [isIntN, heightN] at hw ⊢
        cases h : fromN w with
        | inr _ => exact atom.c_pos
        | inl y => rw [h] at hw; dsimp only at hw; exact H0.height_pos y.1 hw
      have hheight_le_cN : ∀ w, isIntN w = true → heightN w ≤ c := by
        intro w hw; dsimp only [isIntN, heightN] at hw ⊢
        cases h : fromN w with
        | inr _ => exact le_refl c
        | inl y =>
          rw [h] at hw; dsimp only at hw
          rcases y.2 with hf | hlt
          · rw [hw] at hf; cases hf
          · exact le_of_lt hlt
      have hheight_monoN : ∀ w par, isIntN w = true → parentN w = some par → heightN w ≤ heightN par := by
        intro w par hw hpar
        dsimp only [parentN] at hpar
        cases h : fromN w with
        | inr _ => rw [h] at hpar; cases hpar
        | inl y =>
          rw [h] at hpar; dsimp only at hpar
          have hy_int : H0.isInternal y.1 = true := by simpa [isIntN, h] using hw
          cases hp : H0.parent y.1 with
          | none =>
            rw [hp] at hpar; dsimp only at hpar
            have heq : par = newRoot := (Option.some.inj hpar).symm
            subst heq
            have hle := hheight_le_cN w hw
            simpa [heightN, newRoot, fromN, toN] using hle
          | some p =>
            rw [hp] at hpar; dsimp only at hpar
            split_ifs at hpar with hretp
            · have heq : par = toN (Sum.inl ⟨p, hretp⟩) := (Option.some.inj hpar).symm
              subst heq
              dsimp only [heightN]; rw [h]; simp only [fromN, toN, Equiv.symm_apply_apply]
              exact H0.height_mono y.1 p hy_int hp
            · have heq : par = newRoot := (Option.some.inj hpar).symm
              subst heq
              have hle := hheight_le_cN w hw
              simpa [heightN, newRoot, fromN, toN] using hle
      let isAncN : Fin K' → Fin K' → Prop := ParentAnc parentN
      have hisAnc_reflN : ∀ w, isAncN w w := fun _ => Relation.ReflTransGen.refl
      have hisAnc_parentN : ∀ w par, parentN w = some par → ∀ a, isAncN a w ↔ a = w ∨ isAncN a par := by
        intro w par hpar a
        constructor
        · intro h
          cases h with
          | refl => exact Or.inl rfl
          | @tail b _ hab hbw =>
            rw [hpar] at hbw; have hbp : b = par := Option.some.inj hbw.symm
            exact Or.inr (hbp ▸ hab)
        · rintro (rfl | hap)
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.tail hap hpar
      have hisAnc_rootN : ∀ r a : Fin K', parentN r = none → isAncN a r → a = r := by
        intro r a hr h
        cases h with
        | refl => rfl
        | @tail b _ _ hbr => rw [hr] at hbr; cases hbr
      have hisAncN_to_H0 : ∀ (a u : RetNode),
          isAncN (toN (Sum.inl a)) (toN (Sum.inl u)) → ParentAnc H0.parent a.1 u.1 := by
        intro a u h
        have hgen : ∀ x y : Fin K', ParentAnc parentN x y →
            ∀ (a' u' : RetNode), x = toN (Sum.inl a') → y = toN (Sum.inl u') →
              ParentAnc H0.parent a'.1 u'.1 := by
          intro x y hxy
          induction hxy with
          | refl =>
            intro a' u' hx hy
            have heq := eqvN.injective (hx.symm.trans hy); cases heq; exact Relation.ReflTransGen.refl
          | @tail b c hxb hbc ih =>
            intro a' u' hx hc
            subst hx; subst hc
            dsimp only [parentN, fromN, toN] at hbc
            rw [Equiv.symm_apply_apply] at hbc; dsimp only at hbc
            cases hp : H0.parent u'.1 with
            | none =>
              rw [hp] at hbc; dsimp only at hbc
              have hb : b = newRoot := (Option.some.inj hbc).symm
              subst hb
              have hne : toN (Sum.inl a') ≠ newRoot := fun he => by cases eqvN.injective he
              exact absurd (hisAnc_rootN newRoot _ hparent_newRoot hxb) hne
            | some p =>
              rw [hp] at hbc; dsimp only at hbc
              split_ifs at hbc with hretp
              · have hb : b = toN (Sum.inl ⟨p, hretp⟩) := (Option.some.inj hbc).symm
                exact Relation.ReflTransGen.tail (ih a' ⟨p, hretp⟩ rfl hb) hp
              · have hb : b = newRoot := (Option.some.inj hbc).symm
                subst hb
                have hne : toN (Sum.inl a') ≠ newRoot := fun he => by cases eqvN.injective he
                exact absurd (hisAnc_rootN newRoot _ hparent_newRoot hxb) hne
        exact hgen _ _ h a u rfl rfl
      have hH0_to_isAncN : ∀ (a u : RetNode),
          ParentAnc H0.parent a.1 u.1 → isAncN (toN (Sum.inl a)) (toN (Sum.inl u)) := by
        intro a u h
        have hgen : ∀ x y : Fin H0.K, ParentAnc H0.parent x y →
            ∀ (hx : retained x) (hy : retained y),
              isAncN (toN (Sum.inl ⟨x, hx⟩)) (toN (Sum.inl ⟨y, hy⟩)) := by
          intro x y hxy
          induction hxy with
          | refl => intro _ _; exact Relation.ReflTransGen.refl
          | @tail b d hxb hbd ih =>
            intro hx hd
            have hb : retained b := hret_anc_down x b hxb hx
            have hpar : parentN (toN (Sum.inl ⟨d, hd⟩)) = some (toN (Sum.inl ⟨b, hb⟩)) := by
              dsimp only [parentN, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only
              rw [hbd]; dsimp only; rw [dif_pos hb]
            exact Relation.ReflTransGen.tail (ih hx hb) hpar
        exact hgen a.1 u.1 h a.2 u.2
      have hisAncN_newRoot : ∀ w : Fin K', isAncN newRoot w := by
        intro w
        have hgen : ∀ d (v : Fin K'), depthN v = d → isAncN newRoot v := by
          intro d
          induction d with
          | zero =>
            intro v hv
            cases hp : parentN v with
            | none =>
              have hv_eq : v = newRoot := by
                dsimp only [parentN] at hp
                cases hf : fromN v with
                | inr _ => exact eqvN.symm.injective (by simp [fromN, toN, newRoot, hf])
                | inl x =>
                  rw [hf] at hp; dsimp only at hp
                  cases h0 : H0.parent x.1 with
                  | none => rw [h0] at hp; cases hp
                  | some p => rw [h0] at hp; dsimp only at hp; split_ifs at hp <;> cases hp
              subst hv_eq; exact Relation.ReflTransGen.refl
            | some p => have := hdepth_childN v p hp; omega
          | succ d ih =>
            intro v hv
            cases hp : parentN v with
            | none => have := hdepth_rootN v hp; omega
            | some p => exact Relation.ReflTransGen.tail (ih p (by have := hdepth_childN v p hp; omega)) hp
        exact hgen _ w rfl
      -- **Check 1 of Lemma 5.13 (`light_acyclic` at `newRoot` via `dagRank`)**:
      let rootChildRel : Fin K' → Fin K' → Prop := fun c1 c2 =>
        parentN c1 = some newRoot ∧ parentN c2 = some newRoot ∧ c1 ≠ c2 ∧
        ∃ e : Fin Dp.M, Dp.len e < c ∧ isAncN c1 (leafN (Dp.src e)) ∧ isAncN c2 (leafN (Dp.dst e))
      have hchild_is_maxRet : ∀ ch : Fin K', parentN ch = some newRoot →
          ∃ m : RetNode, ch = toN (Sum.inl m) ∧ isMaxRet m.1 := by
        intro ch hch; dsimp only [parentN] at hch
        cases hf : fromN ch with
        | inr _ => rw [hf] at hch; cases hch
        | inl m =>
          have hcheq : ch = toN (Sum.inl m) := eqvN.symm.injective (by simp [fromN, toN, hf])
          rw [hf] at hch; dsimp only at hch
          cases hp : H0.parent m.1 with
          | none => exact ⟨m, hcheq, m.2, fun _ h => by rw [hp] at h; cases h⟩
          | some p =>
            rw [hp] at hch; dsimp only at hch; split_ifs at hch with hretp
            · have := eqvN.injective (Option.some.inj hch); cases this
            · exact ⟨m, hcheq, m.2, fun p' hp' => by rw [hp] at hp'; cases hp'; exact hretp⟩
      have hrootChildRel_acyc : ∀ c0 : Fin K', ¬ Relation.TransGen rootChildRel c0 c0 := by
        intro c0 hcyc
        have hpath : ∀ a b : Fin K', Relation.TransGen rootChildRel a b →
            ∃ (l : List (Fin K')) (hl : 2 ≤ l.length),
              (∀ i (hi : i + 1 < l.length), rootChildRel (l[i]'(by omega)) (l[i + 1]'hi)) ∧
              l[0]'(by omega) = a ∧ l[l.length - 1]'(by omega) = b := by
          intro a b h
          induction h with
          | @single x hr =>
            refine ⟨[a, x], by simp, fun i hi => ?_, rfl, rfl⟩
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact hr
          | @tail x y _ hxy ih =>
            obtain ⟨l, hl2, hsteps, h0, hlast⟩ := ih
            refine ⟨l ++ [y], by simp; omega, fun i hi => ?_, ?_, ?_⟩
            · rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < l.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                exact hsteps i hlt
              · have hieq : i = l.length - 1 := by omega
                subst hieq
                rw [List.getElem_append_left (by omega), hlast]
                have hidx : l.length - 1 + 1 = l.length := by omega
                simp only [hidx, List.getElem_append_right (le_refl l.length), Nat.sub_self, List.getElem_singleton]
                exact hxy
            · rw [List.getElem_append_left (by omega)]; exact h0
            · have hidx : (l ++ [y]).length - 1 = l.length := by simp
              simp only [hidx, List.getElem_append_right (le_refl l.length), Nat.sub_self, List.getElem_singleton]
        obtain ⟨l, hl2, hsteps, h0, hlast⟩ := hpath c0 c0 hcyc
        have hclosed : l[0]'(by omega) = l[l.length - 1]'(by omega) := h0.trans hlast.symm
        have hl_child : ∀ i (hi : i < l.length), parentN (l[i]'hi) = some newRoot := by
          intro i hi
          by_cases hlt : i + 1 < l.length
          · exact (hsteps i hlt).1
          · have hstep0 := hsteps (l.length - 2) (by omega)
            have : l.length - 2 + 1 = i := by omega
            simpa [this] using hstep0.2.1
        let mOf : (i : ℕ) → (i < l.length) → Fin H0.K := fun i hi =>
          (hchild_is_maxRet (l[i]'hi) (hl_child i hi)).choose.1
        have hmOf_eq : ∀ i hi, l[i]'hi = toN (Sum.inl (hchild_is_maxRet (l[i]'hi) (hl_child i hi)).choose) :=
          fun i hi => (hchild_is_maxRet (l[i]'hi) (hl_child i hi)).choose_spec.1
        have hmOf_max : ∀ i hi, isMaxRet (mOf i hi) :=
          fun i hi => (hchild_is_maxRet (l[i]'hi) (hl_child i hi)).choose_spec.2
        have hmOf_closed : mOf 0 (by omega) = mOf (l.length - 1) (by omega) := by
          have h1 := (hmOf_eq 0 (by omega)).symm.trans (hclosed.trans (hmOf_eq (l.length - 1) (by omega)))
          exact congrArg Subtype.val (Sum.inl.inj (eqvN.injective h1))
        have hstep_arc : ∀ i (hi : i + 1 < l.length),
            ∃ e : Fin res.D.M, res.D.len e < c ∧
              ParentAnc H0.parent (mOf i (by omega)) (H0.leaf (res.D.src e)) ∧
              ParentAnc H0.parent (mOf (i + 1) hi) (H0.leaf (res.D.dst e)) := by
          intro i hi
          obtain ⟨_, _, _, e, hlt, ha1, ha2⟩ := hsteps i hi
          rw [hmOf_eq i (by omega)] at ha1
          rw [hmOf_eq (i + 1) hi] at ha2
          exact ⟨e, hlt, hisAncN_to_H0 _ _ ha1, hisAncN_to_H0 _ _ ha2⟩
        by_cases hcross : ∃ (i : ℕ) (hi : i + 1 < l.length),
            parentRoot H0 (mOf i (by omega)) ≠ parentRoot H0 (mOf (i + 1) hi)
        · -- Subcase A: some step crosses original roots → contradicts `H0.root_acyclic`!
          obtain ⟨i0, hi0, hne0⟩ := hcross
          have hstep_rank : ∀ i (hi : i + 1 < l.length),
              H0.rootRank (parentRoot H0 (mOf i (by omega))) ≤
                H0.rootRank (parentRoot H0 (mOf (i + 1) hi)) ∧
              (parentRoot H0 (mOf i (by omega)) ≠ parentRoot H0 (mOf (i + 1) hi) →
                H0.rootRank (parentRoot H0 (mOf i (by omega))) <
                  H0.rootRank (parentRoot H0 (mOf (i + 1) hi))) := by
            intro i hi
            by_cases heq : parentRoot H0 (mOf i (by omega)) = parentRoot H0 (mOf (i + 1) hi)
            · exact ⟨by rw [heq], fun h => absurd heq h⟩
            · obtain ⟨e, _, ha1, ha2⟩ := hstep_arc i hi
              have hr1 : H0.rootOf (H0.leaf (res.D.src e)) = parentRoot H0 (mOf i (by omega)) :=
                (rootOf_eq_parentRoot H0 res.isAnc_root _).trans (parentRoot_eq_of_anc H0 ha1).symm
              have hr2 : H0.rootOf (H0.leaf (res.D.dst e)) = parentRoot H0 (mOf (i + 1) hi) :=
                (rootOf_eq_parentRoot H0 res.isAnc_root _).trans (parentRoot_eq_of_anc H0 ha2).symm
              have hlt := H0.root_acyclic e (by rw [hr1, hr2]; exact heq)
              rw [hr1, hr2] at hlt
              exact ⟨le_of_lt hlt, fun _ => hlt⟩
          exact closed_seq_mono_no_strict hl2
            (fun i hi => H0.rootRank (parentRoot H0 (mOf i hi)))
            (fun i hi => (hstep_rank i hi).1)
            (by rw [hmOf_closed])
            hi0 ((hstep_rank i0 hi0).2 hne0)
        · -- Subcase B: all `mOf i` share ONE `parentRoot H0`, pick deepest common ancestor `C_high`!
          push Not at hcross
          have hsame_root : ∀ i (hi : i < l.length),
              parentRoot H0 (mOf i hi) = parentRoot H0 (mOf 0 (by omega)) := by
            intro i
            induction i with
            | zero => intro _; rfl
            | succ i ih =>
              intro hi
              exact (hcross i hi).symm.trans (ih (by omega))
          let commonAncs : Finset (Fin H0.K) :=
            Finset.univ.filter fun a => ∀ i (hi : i < l.length), ParentAnc H0.parent a (mOf i hi)
          have hca_ne : commonAncs.Nonempty :=
            ⟨parentRoot H0 (mOf 0 (by omega)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
              rw [← hsame_root i hi]; exact parentRoot_anc H0 _⟩⟩
          obtain ⟨C_high, hC_mem, hC_max⟩ := commonAncs.exists_max_image H0.depth hca_ne
          have hC_anc : ∀ i (hi : i < l.length), ParentAnc H0.parent C_high (mOf i hi) :=
            (Finset.mem_filter.mp hC_mem).2
          have hC_ne : ∀ i (hi : i < l.length), C_high ≠ mOf i hi := by
            intro i hi heq
            have h01_ne : mOf 0 (by omega) ≠ mOf 1 (by omega) := by
              intro h
              have := (hsteps 0 (by omega)).2.2.1
              apply this
              rw [hmOf_eq 0 (by omega), hmOf_eq 1 (by omega)]
              congr 2; exact Subtype.ext h
            obtain ⟨j, hj, hji⟩ : ∃ (j : ℕ) (hj : j < l.length), mOf i hi ≠ mOf j hj := by
              by_cases h0i : mOf i hi = mOf 0 (by omega)
              · exact ⟨1, by omega, by rw [h0i]; exact h01_ne⟩
              · exact ⟨0, by omega, h0i⟩
            have hanc_ij : ParentAnc H0.parent (mOf i hi) (mOf j hj) := heq ▸ hC_anc j hj
            generalize ha : mOf i hi = a at hanc_ij hji
            generalize hb : mOf j hj = b at hanc_ij hji
            cases hanc_ij with
            | refl => exact hji rfl
            | @tail p _ hip hpj =>
              subst ha; subst hb
              have hretp : retained p := hret_anc_down _ p hip (hmOf_max i hi).1
              exact (hmOf_max j hj).2 p hpj hretp
          have hC_not_ret : ¬ retained C_high := by
            intro hretC
            have hanc0 := hC_anc 0 (by omega)
            cases hanc0 with
            | refl => exact hC_ne 0 (by omega) rfl
            | @tail p _ hCp hp0 =>
              exact (hmOf_max 0 (by omega)).2 p hp0 (hret_anc_down C_high p hCp hretC)
          have hC_int : H0.isInternal C_high = true := by
            cases hi : H0.isInternal C_high
            · exact absurd (Or.inl hi) hC_not_ret
            · rfl
          have hC_ht : c ≤ H0.height C_high := by
            by_contra hlt; push Not at hlt; exact hC_not_ret (Or.inr hlt)
          let chOf : (i : ℕ) → (hi : i < l.length) → Fin H0.K := fun i hi =>
            (child_of_strict_anc H0 (hC_anc i hi) (hC_ne i hi)).choose
          have hch_spec : ∀ i (hi : i < l.length),
              H0.parent (chOf i hi) = some C_high ∧ ParentAnc H0.parent (chOf i hi) (mOf i hi) :=
            fun i hi => (child_of_strict_anc H0 (hC_anc i hi) (hC_ne i hi)).choose_spec
          have hch_closed : chOf 0 (by omega) = chOf (l.length - 1) (by omega) := by
            have h1 := hch_spec 0 (by omega)
            have h2 := hch_spec (l.length - 1) (by omega)
            have hd1 := H0.depth_child _ _ h1.1
            have hd2 := H0.depth_child _ _ h2.1
            rw [← hmOf_closed] at h2
            exact parentAnc_unique_of_depth H0 h1.2 h2.2 (by omega)
          have hch_diff : ∃ (i : ℕ) (hi : i + 1 < l.length), chOf i (by omega) ≠ chOf (i + 1) hi := by
            by_contra hall
            push Not at hall
            have hsame_ch : ∀ i (hi : i < l.length), chOf i hi = chOf 0 (by omega) := by
              intro i
              induction i with
              | zero => intro _; rfl
              | succ i ih => intro hi; exact (hall i hi).symm.trans (ih (by omega))
            have hmem0 : chOf 0 (by omega) ∈ commonAncs := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun i hi => by rw [← hsame_ch i hi]; exact (hch_spec i hi).2⟩
            have hle := hC_max _ hmem0
            have hdep := H0.depth_child _ _ (hch_spec 0 (by omega)).1
            omega
          obtain ⟨i0, hi0, hne0⟩ := hch_diff
          have hstep_ch : ∀ i (hi : i + 1 < l.length),
              H0.childRank C_high (chOf i (by omega)) ≤ H0.childRank C_high (chOf (i + 1) hi) ∧
              (chOf i (by omega) ≠ chOf (i + 1) hi →
                H0.childRank C_high (chOf i (by omega)) < H0.childRank C_high (chOf (i + 1) hi)) := by
            intro i hi
            by_cases heq : chOf i (by omega) = chOf (i + 1) hi
            · exact ⟨by rw [heq], fun h => absurd heq h⟩
            · obtain ⟨e, hlt_c, ha1, ha2⟩ := hstep_arc i hi
              have hanc1 : H0.isAnc (chOf i (by omega)) (H0.leaf (res.D.src e)) :=
                parentAnc_implies_isAnc H0 (Relation.ReflTransGen.trans (hch_spec i (by omega)).2 ha1)
              have hanc2 : H0.isAnc (chOf (i + 1) hi) (H0.leaf (res.D.dst e)) :=
                parentAnc_implies_isAnc H0 (Relation.ReflTransGen.trans (hch_spec (i + 1) hi).2 ha2)
              have hlt := H0.light_acyclic C_high (chOf i (by omega)) (chOf (i + 1) hi) e
                hC_int (hch_spec i (by omega)).1 (hch_spec (i + 1) hi).1 heq hanc1 hanc2
                (lt_of_lt_of_le hlt_c hC_ht)
              exact ⟨le_of_lt hlt, fun _ => hlt⟩
          exact closed_seq_mono_no_strict hl2
            (fun i hi => H0.childRank C_high (chOf i hi))
            (fun i hi => (hstep_ch i hi).1)
            (by rw [hch_closed])
            hi0 ((hstep_ch i0 hi0).2 hne0)
      let childRankN : Fin K' → Fin K' → ℕ := fun C ch =>
        match fromN C with
        | Sum.inr () => dagRank rootChildRel ch
        | Sum.inl y =>
          match fromN ch with
          | Sum.inr () => 0
          | Sum.inl c0 => H0.childRank y.1 c0.1
      let allLinks : List (PhysLink Dp) := addedLinks ++ liftedOldLinks
      let H_cap : OrderedHierarchy Dp :=
        { K := K'
          parent := parentN
          depth := depthN
          depth_root := hdepth_rootN
          depth_child := hdepth_childN
          leaf := leafN
          leaf_inj := hleaf_injN
          leaf_is_leaf := hleaf_is_leafN
          isInternal := isIntN
          isInternal_iff := hisInt_iffN
          internal_deg_ge_two := hdeg2N
          height := heightN
          height_pos := hheight_posN
          height_mono := hheight_monoN
          c0 := 2
          c0_ge_one := by norm_num
          links := allLinks
          rootRank := fun _ => 0
          childRank := childRankN
          isAnc := isAncN
          isAnc_refl := hisAnc_reflN
          isAnc_parent := hisAnc_parentN
          rootOf := fun _ => newRoot
          rootOf_isRoot := fun _ => hparent_newRoot
          rootOf_anc := hisAncN_newRoot
          root_acyclic := fun _ hne => absurd rfl hne
          light_acyclic := fun C c1 c2 e hInt hc1 hc2 hne ha1 ha2 hlt => by
            cases hC : fromN C with
            | inr _ =>
              have hCeq : C = newRoot := eqvN.symm.injective (by simp [fromN, toN, newRoot, hC])
              subst hCeq
              have hht : heightN newRoot = c := by simp [heightN, newRoot, fromN, toN]
              rw [hht] at hlt
              have hrel : rootChildRel c1 c2 := ⟨hc1, hc2, hne, e, hlt, ha1, ha2⟩
              have hcr := dagRank_lt_of_rel hrootChildRel_acyc hrel
              simpa [childRankN, newRoot, fromN, toN] using hcr
            | inl y =>
              have hy_int : H0.isInternal y.1 = true := by simpa [isIntN, hC] using hInt
              have hCeq : C = toN (Sum.inl y) := eqvN.symm.injective (by simp [fromN, toN, hC])
              have hch_H0 : ∀ ch : Fin K', parentN ch = some C →
                  ∃ u : RetNode, ch = toN (Sum.inl u) ∧ H0.parent u.1 = some y.1 := by
                intro ch hch; dsimp only [parentN] at hch
                cases hf : fromN ch with
                | inr _ => rw [hf] at hch; cases hch
                | inl u =>
                  have hcheq : ch = toN (Sum.inl u) := eqvN.symm.injective (by simp [fromN, toN, hf])
                  rw [hf] at hch; dsimp only at hch
                  cases hp : H0.parent u.1 with
                  | none =>
                    rw [hp] at hch; dsimp only at hch
                    have := eqvN.injective ((Option.some.inj hch).trans hCeq); cases this
                  | some p =>
                    rw [hp] at hch; dsimp only at hch; split_ifs at hch with hretp
                    · have h1 := eqvN.injective ((Option.some.inj hch).trans hCeq)
                      cases h1; exact ⟨u, hcheq, hp⟩
                    · have := eqvN.injective ((Option.some.inj hch).trans hCeq); cases this
              obtain ⟨u1, hu1_eq, hu1_p⟩ := hch_H0 c1 hc1
              obtain ⟨u2, hu2_eq, hu2_p⟩ := hch_H0 c2 hc2
              have hu12_ne : u1.1 ≠ u2.1 := fun he => hne (by rw [hu1_eq, hu2_eq]; congr 2; exact Subtype.ext he)
              have ha1' : H0.isAnc u1.1 (H0.leaf (res.D.src e)) :=
                parentAnc_implies_isAnc H0 (hisAncN_to_H0 u1 _ (hu1_eq ▸ ha1))
              have ha2' : H0.isAnc u2.1 (H0.leaf (res.D.dst e)) :=
                parentAnc_implies_isAnc H0 (hisAncN_to_H0 u2 _ (hu2_eq ▸ ha2))
              have hht : heightN C = H0.height y.1 := by simp [heightN, hC]
              rw [hht] at hlt
              have hcr := H0.light_acyclic y.1 u1.1 u2.1 e hy_int hu1_p hu2_p hu12_ne ha1' ha2' hlt
              simpa [childRankN, hC, hu1_eq, hu2_eq, fromN, toN] using hcr
          children_connected := fun C hInt c1 c2 hc1 hc2 => by
            cases hC : fromN C with
            | inr _ =>
              have hCeq : C = newRoot := eqvN.symm.injective (by simp [fromN, toN, newRoot, hC])
              subst hCeq
              let chOfState : Fin Dp.N → Fin K' := fun x =>
                toN (Sum.inl ⟨maxRetAnc (H0.leaf x), (hmaxRetAnc_spec (H0.leaf x) (hleaf_ret x)).1.1⟩)
              have hch_par : ∀ x : Fin Dp.N, parentN (chOfState x) = some newRoot := by
                intro x; dsimp only [parentN, chOfState, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only
                have hm := (hmaxRetAnc_spec (H0.leaf x) (hleaf_ret x)).1
                cases hp : H0.parent (maxRetAnc (H0.leaf x)) with
                | none => rfl
                | some p => simp [hm.2 p hp]
              have hch_anc : ∀ x : Fin Dp.N, isAncN (chOfState x) (leafN x) := fun x =>
                hH0_to_isAncN _ _ (hmaxRetAnc_spec (H0.leaf x) (hleaf_ret x)).2
              let ConnRel : Fin K' → Fin K' → Prop := fun a b =>
                parentN a = some newRoot ∧ parentN b = some newRoot ∧
                ∃ lk ∈ allLinks, lk.weight ≤ 2 * heightN newRoot ∧
                  ((isAncN a (leafN lk.x) ∧ isAncN b (leafN lk.y)) ∨
                   (isAncN b (leafN lk.x) ∧ isAncN a (leafN lk.y)))
              have hstep_link : ∀ lk ∈ addedLinks,
                  Relation.ReflTransGen ConnRel (chOfState lk.x) (chOfState lk.y) ∧
                  Relation.ReflTransGen ConnRel (chOfState lk.y) (chOfState lk.x) := by
                intro lk hlk
                have hw : lk.weight ≤ 2 * heightN newRoot := by
                  have h1 := le_of_lt (hadded_lt lk hlk)
                  simpa [heightN, newRoot, fromN, toN] using h1
                have hmem : lk ∈ allLinks := List.mem_append_left _ hlk
                exact ⟨Relation.ReflTransGen.single
                    ⟨hch_par lk.x, hch_par lk.y, lk, hmem, hw, Or.inl ⟨hch_anc lk.x, hch_anc lk.y⟩⟩,
                  Relation.ReflTransGen.single
                    ⟨hch_par lk.y, hch_par lk.x, lk, hmem, hw, Or.inr ⟨hch_anc lk.x, hch_anc lk.y⟩⟩⟩
              have htree_conn : ∀ {u v : Fin atom.graph.n} (w : atom.graph.toMultigraph.Walk u v),
                  WalkUsesOnly atom.spanTree.edges w →
                  Relation.ReflTransGen ConnRel
                    (chOfState (res.nativeEntry u)) (chOfState (res.nativeEntry v)) := by
                intro u v w hw
                induction w with
                | nil _ => exact Relation.ReflTransGen.refl
                | @cons a b d e hstep rest ih =>
                  have heT : e ∈ atom.spanTree.edges.toList := Finset.mem_toList.mpr hw.1
                  let lk : PhysLink Dp :=
                    { x := res.nativeEntry (atom.graph.u e)
                      y := res.nativeEntry (atom.graph.v e)
                      weight := atom.graph.w e
                      weight_nonneg := atom.graph.w_nonneg e
                      certified := by
                        change phys.dist (atom.proj (res.D.proj (res.nativeEntry _)))
                          (atom.proj (res.D.proj (res.nativeEntry _))) ≤ _
                        rw [res.nativeEntry_proj, res.nativeEntry_proj]
                        exact atom.edge_feasible e }
                  have hlk : lk ∈ addedLinks :=
                    List.mem_append_right _ (List.mem_map.mpr ⟨e, heT, rfl⟩)
                  have h12 := hstep_link lk hlk
                  rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Relation.ReflTransGen.trans h12.1 (ih hw.2)
                  · exact Relation.ReflTransGen.trans h12.2 (ih hw.2)
              obtain ⟨m1, hm1_eq, hm1_max⟩ := hchild_is_maxRet c1 hc1
              obtain ⟨m2, hm2_eq, hm2_max⟩ := hchild_is_maxRet c2 hc2
              obtain ⟨x1, hx1⟩ := exists_leaf_desc H0 m1.1
              obtain ⟨x2, hx2⟩ := exists_leaf_desc H0 m2.1
              have hch1 : chOfState x1 = c1 := by
                rw [hm1_eq]; dsimp only [chOfState]; congr 2; exact Subtype.ext (hmaxRetAnc_eq_of_anc hm1_max hx1)
              have hch2 : chOfState x2 = c2 := by
                rw [hm2_eq]; dsimp only [chOfState]; congr 2; exact Subtype.ext (hmaxRetAnc_eq_of_anc hm2_max hx2)
              have hz1 : Relation.ReflTransGen ConnRel (chOfState x1) (chOfState (res.nativeEntry (res.D.proj x1))) := by
                let lk1 : PhysLink Dp :=
                  { x := x1
                    y := res.nativeEntry (res.D.proj x1)
                    weight := 0
                    weight_nonneg := le_refl 0
                    certified := by
                      change phys.dist (atom.proj (res.D.proj x1))
                        (atom.proj (res.D.proj (res.nativeEntry (res.D.proj x1)))) ≤ _
                      rw [res.nativeEntry_proj, phys.dist_self] }
                exact (hstep_link lk1 (List.mem_append_left _ (List.mem_map.mpr ⟨x1, List.mem_finRange x1, rfl⟩))).1
              have hz2 : Relation.ReflTransGen ConnRel (chOfState (res.nativeEntry (res.D.proj x2))) (chOfState x2) := by
                let lk2 : PhysLink Dp :=
                  { x := x2
                    y := res.nativeEntry (res.D.proj x2)
                    weight := 0
                    weight_nonneg := le_refl 0
                    certified := by
                      change phys.dist (atom.proj (res.D.proj x2))
                        (atom.proj (res.D.proj (res.nativeEntry (res.D.proj x2)))) ≤ _
                      rw [res.nativeEntry_proj, phys.dist_self] }
                exact (hstep_link lk2 (List.mem_append_left _ (List.mem_map.mpr ⟨x2, List.mem_finRange x2, rfl⟩))).2
              have hmid := htree_conn (treePath atom.spanTree (res.D.proj x1) (res.D.proj x2))
                (treePath_usesOnly atom.spanTree _ _)
              rw [← hch1, ← hch2]
              exact Relation.ReflTransGen.trans hz1 (Relation.ReflTransGen.trans hmid hz2)
            | inl y =>
              have hy_int : H0.isInternal y.1 = true := by simpa [isIntN, hC] using hInt
              have hCeq : C = toN (Sum.inl y) := eqvN.symm.injective (by simp [fromN, toN, hC])
              have hch_H0 : ∀ ch : Fin K', parentN ch = some C →
                  ∃ u : RetNode, ch = toN (Sum.inl u) ∧ H0.parent u.1 = some y.1 := by
                intro ch hch; dsimp only [parentN] at hch
                cases hf : fromN ch with
                | inr _ => rw [hf] at hch; cases hch
                | inl u =>
                  have hcheq : ch = toN (Sum.inl u) := eqvN.symm.injective (by simp [fromN, toN, hf])
                  rw [hf] at hch; dsimp only at hch
                  cases hp : H0.parent u.1 with
                  | none =>
                    rw [hp] at hch; dsimp only at hch
                    have := eqvN.injective ((Option.some.inj hch).trans hCeq); cases this
                  | some p =>
                    rw [hp] at hch; dsimp only at hch; split_ifs at hch with hretp
                    · have h1 := eqvN.injective ((Option.some.inj hch).trans hCeq)
                      cases h1; exact ⟨u, hcheq, hp⟩
                    · have := eqvN.injective ((Option.some.inj hch).trans hCeq); cases this
              obtain ⟨u1, hu1_eq, hu1_p⟩ := hch_H0 c1 hc1
              obtain ⟨u2, hu2_eq, hu2_p⟩ := hch_H0 c2 hc2
              have hconn0 := H0.children_connected y.1 hy_int u1.1 u2.1 hu1_p hu2_p
              have hht : heightN C = H0.height y.1 := by simp [heightN, hC]
              have hgen : ∀ a b : Fin H0.K,
                  Relation.ReflTransGen
                    (fun a b : Fin H0.K =>
                      H0.parent a = some y.1 ∧ H0.parent b = some y.1 ∧
                      ∃ lk ∈ H0.links, lk.weight ≤ H0.c0 * H0.height y.1 ∧
                        ((H0.isAnc a (H0.leaf lk.x) ∧ H0.isAnc b (H0.leaf lk.y)) ∨
                         (H0.isAnc b (H0.leaf lk.x) ∧ H0.isAnc a (H0.leaf lk.y)))) a b →
                  ∀ (ha : retained a) (hb : retained b),
                  Relation.ReflTransGen
                    (fun a' b' : Fin K' =>
                      parentN a' = some C ∧ parentN b' = some C ∧
                      ∃ lk ∈ allLinks, lk.weight ≤ 2 * heightN C ∧
                        ((isAncN a' (leafN lk.x) ∧ isAncN b' (leafN lk.y)) ∨
                         (isAncN b' (leafN lk.x) ∧ isAncN a' (leafN lk.y))))
                    (toN (Sum.inl ⟨a, ha⟩)) (toN (Sum.inl ⟨b, hb⟩)) := by
                intro a b h
                induction h with
                | refl => intro _ _; exact Relation.ReflTransGen.refl
                | @tail d e _ hde ih =>
                  intro ha he
                  obtain ⟨hd_p, he_p, lk, hlk_mem, hlk_w, hor⟩ := hde
                  have hd : retained d := hret_down d y.1 hd_p y.2
                  refine Relation.ReflTransGen.tail (ih ha hd) ⟨?_, ?_, liftAtomPhysLink atom res lk,
                    List.mem_append_right _ (List.mem_map.mpr ⟨lk, hlk_mem, rfl⟩), ?_, ?_⟩
                  · dsimp only [parentN, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hd_p]; dsimp only; rw [dif_pos y.2, hCeq]
                  · dsimp only [parentN, fromN, toN]; rw [Equiv.symm_apply_apply]; dsimp only; rw [he_p]; dsimp only; rw [dif_pos y.2, hCeq]
                  · rw [hht, ← res.c0_eq]; exact hlk_w
                  · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · left
                      exact ⟨hH0_to_isAncN ⟨d, hd⟩ _ ((isAnc_iff_parentAnc H0 res.isAnc_root _ _).mp h1),
                        hH0_to_isAncN ⟨e, he⟩ _ ((isAnc_iff_parentAnc H0 res.isAnc_root _ _).mp h2)⟩
                    · right
                      exact ⟨hH0_to_isAncN ⟨e, he⟩ _ ((isAnc_iff_parentAnc H0 res.isAnc_root _ _).mp h1),
                        hH0_to_isAncN ⟨d, hd⟩ _ ((isAnc_iff_parentAnc H0 res.isAnc_root _ _).mp h2)⟩
              rw [hu1_eq, hu2_eq]
              exact hgen u1.1 u2.1 hconn0 u1.2 u2.2 }
      exact ⟨H_cap, rfl, hisAnc_rootN, newRoot, hparent_newRoot, fun _ => rfl, hheight_le_cN,
        fun lk hlk => List.mem_append_left _ hlk⟩
    · -- Case 1: `maxRetSet.card ≤ 1` → every node of `H0` is retained and `H0` has a single root!
      have hall_ret : ∀ u : Fin H0.K, retained u := by
        by_contra hnot
        push Not at hnot
        let bad := Finset.univ.filter fun u : Fin H0.K => ¬ retained u
        obtain ⟨u0, hu0⟩ := hnot
        have hbad_ne : bad.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
        obtain ⟨u, hu_mem, hu_max⟩ := bad.exists_max_image H0.depth hbad_ne
        have hu_nret : ¬ retained u := (Finset.mem_filter.mp hu_mem).2
        have hu_int : H0.isInternal u = true := by
          cases hi : H0.isInternal u
          · exact absurd (Or.inl hi) hu_nret
          · rfl
        have hdeg := H0.internal_deg_ge_two u hu_int
        obtain ⟨c1, hc1, c2, hc2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun c : Fin H0.K => H0.parent c = some u).card)
        have hpc1 : H0.parent c1 = some u := (Finset.mem_filter.mp hc1).2
        have hpc2 : H0.parent c2 = some u := (Finset.mem_filter.mp hc2).2
        have hret1 : retained c1 := by
          by_contra h1
          have hle := hu_max c1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          have := H0.depth_child c1 u hpc1; omega
        have hret2 : retained c2 := by
          by_contra h2
          have hle := hu_max c2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          have := H0.depth_child c2 u hpc2; omega
        have hm1 : c1 ∈ maxRetSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hret1, fun p hp => by rw [hpc1] at hp; cases hp; exact hu_nret⟩
        have hm2 : c2 ∈ maxRetSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hret2, fun p hp => by rw [hpc2] at hp; cases hp; exact hu_nret⟩
        have := Finset.one_lt_card.mpr ⟨c1, hm1, c2, hm2, hne⟩
        omega
      let r0 := hmaxRet_ne.choose
      have hr0_mem : r0 ∈ maxRetSet := hmaxRet_ne.choose_spec
      have hr0_unique : ∀ m ∈ maxRetSet, m = r0 := fun m hm => by
        by_contra hne
        have := Finset.one_lt_card.mpr ⟨m, hm, r0, hr0_mem, hne⟩; omega
      have hroot_eq : ∀ r : Fin H0.K, H0.parent r = none → r = r0 := fun r hr =>
        hr0_unique r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_ret r, fun _ h => by rw [hr] at h; cases h⟩)
      have hr0_isRoot : H0.parent r0 = none := by
        cases hp : H0.parent r0 with
        | none => rfl
        | some p => exact absurd (hall_ret p) ((Finset.mem_filter.mp hr0_mem).2.2 p hp)
      let allLinks : List (PhysLink Dp) := addedLinks ++ liftedOldLinks
      let H_lift : OrderedHierarchy Dp :=
        { K := H0.K
          parent := H0.parent
          depth := H0.depth
          depth_root := H0.depth_root
          depth_child := H0.depth_child
          leaf := H0.leaf
          leaf_inj := H0.leaf_inj
          leaf_is_leaf := H0.leaf_is_leaf
          isInternal := H0.isInternal
          isInternal_iff := H0.isInternal_iff
          internal_deg_ge_two := H0.internal_deg_ge_two
          height := H0.height
          height_pos := H0.height_pos
          height_mono := H0.height_mono
          c0 := H0.c0
          c0_ge_one := H0.c0_ge_one
          links := allLinks
          rootRank := H0.rootRank
          childRank := H0.childRank
          isAnc := H0.isAnc
          isAnc_refl := H0.isAnc_refl
          isAnc_parent := H0.isAnc_parent
          rootOf := H0.rootOf
          rootOf_isRoot := H0.rootOf_isRoot
          rootOf_anc := H0.rootOf_anc
          root_acyclic := H0.root_acyclic
          light_acyclic := H0.light_acyclic
          children_connected := fun C hInt c1 c2 hc1 hc2 => by
            have hconn := H0.children_connected C hInt c1 c2 hc1 hc2
            clear hc1 hc2
            induction hconn with
            | refl => exact Relation.ReflTransGen.refl
            | @tail a b _ hab ih =>
              obtain ⟨ha, hb, lk, hlk, hw, hor⟩ := hab
              exact Relation.ReflTransGen.tail ih
                ⟨ha, hb, liftAtomPhysLink atom res lk,
                 List.mem_append_right _ (List.mem_map.mpr ⟨lk, hlk, rfl⟩), hw, hor⟩ }
      refine ⟨H_lift, res.c0_eq, res.isAnc_root, r0, hr0_isRoot,
        fun u => hroot_eq (H0.rootOf u) (H0.rootOf_isRoot u), fun u hu => ?_,
        fun lk hlk => List.mem_append_left _ hlk⟩
      rcases hall_ret u with hf | hlt
      · change H0.isInternal u = true at hu; rw [hu] at hf; cases hf
      · exact le_of_lt hlt
  exact Comp.bind (Comp.emitN .arrayWrite (4 * atom.graph.m + 12 * atom.graph.n) ()) fun _ =>
    Comp.pure
      { D := Dp
        N_le := res.N_le
        copies_per_vertex_le := res.copies_per_vertex_le
        M_le := res.M_le
        H := cappedData.1
        c0_eq := cappedData.2.1
        isAnc_root := cappedData.2.2.1
        singleRoot := cappedData.2.2.2.choose
        singleRoot_isRoot := cappedData.2.2.2.choose_spec.1
        all_rootOf_eq := cappedData.2.2.2.choose_spec.2.1
        height_le_c := cappedData.2.2.2.choose_spec.2.2.1
        newRootLinks := addedLinks
        newRootLinks_lt := hadded_lt
        newRootLinks_mem := cappedData.2.2.2.choose_spec.2.2.2
        localProj := res.D.proj
        proj_eq := fun _ => rfl
        nativeEntry := res.nativeEntry
        nativeEntry_localProj := res.nativeEntry_proj
        geodesic_realized := fun s t p hgeo => by
          obtain ⟨x, hxt, q, hqlen⟩ := res.geodesic_realized s t p hgeo
          exact ⟨x, hxt, liftAtomWalk atom res q, (liftAtomWalk_len atom res q).trans hqlen⟩
        walk_local_dist_le := fun q => by
          have h1 := (unliftAtomWalk atom res q).phys_dist_le
          rw [unliftAtomWalk_len atom res q] at h1
          exact h1 }

theorem capLocalHierarchy_cost_le {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) (res : LocalHierarchyResult atom.graph) :
    ((capLocalHierarchy atom res).cost : ℝ) ≤ 4 * (atom.graph.m : ℝ) + 12 * (atom.graph.n : ℝ) := by
  unfold capLocalHierarchy
  dsimp only
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  push_cast; linarith

end CapLocalHierarchy

/-! ## Section 3: Definition 5.12 (`PartitionHierarchy`) -/

/-- **Definition 5.12 (`def:partition`)**: A partition hierarchy on a state graph `D`:
a rooted forest whose leaves partition `Fin D.N` into singletons and disjoint replaceable atoms,
with each replaceable atom having cutoff `≤` its parent's height (when it has a parent) and
satisfying Definition 4.1 on parts. -/
structure PartitionHierarchy {phys : Multigraph} (D : StateGraph phys) where
  /-- Number of parts in the partition of `Fin D.N`. -/
  numParts : ℕ
  /-- Part containing each state of `D`. -/
  partOf : Fin D.N → Fin numParts
  partOf_surj : Function.Surjective partOf
  /-- Whether part `p` is a replaceable atom (`true`) or a singleton (`false`). -/
  isAtom : Fin numParts → Bool
  singleton_unique : ∀ p : Fin numParts, isAtom p = false →
    ∀ x y : Fin D.N, partOf x = p → partOf y = p → x = y
  /-- Cutoff `c_p > 0` for each replaceable atom part `p`. -/
  atomCutoff : (p : Fin numParts) → isAtom p = true → ℝ
  /-- Replaceable atom structure on each atom part `p`. -/
  atom : (p : Fin numParts) → (hp : isAtom p = true) → ReplaceableAtom phys (atomCutoff p hp)
  /-- Bijection between states of `D` in part `p` and vertices of `(atom p hp).graph`. -/
  atomEquiv : (p : Fin numParts) → (hp : isAtom p = true) →
    { x : Fin D.N // partOf x = p } ≃ Fin (atom p hp).graph.n
  /-- Every state keeps its own physical image. -/
  atom_proj_eq : ∀ (p : Fin numParts) (hp : isAtom p = true) (x : { x : Fin D.N // partOf x = p }),
    D.proj x.1 = (atom p hp).proj (atomEquiv p hp x)
  /-- Every internal arc of `D` inside atom `p` has length `≥` internal distance in `(atom p hp).graph`. -/
  atom_internal_arc_ge : ∀ (p : Fin numParts) (hp : isAtom p = true) (e : Fin D.M)
      (hs : partOf (D.src e) = p) (hd : partOf (D.dst e) = p),
    (atom p hp).graph.toMultigraph.dist
      (atomEquiv p hp ⟨D.src e, hs⟩) (atomEquiv p hp ⟨D.dst e, hd⟩) ≤ (D.len e : WithTop ℝ)
  /-- Total internal edge count across disjoint atoms is at most `D.M`. -/
  atom_edges_sum_le :
    (∑ p : { p : Fin numParts // isAtom p = true }, (atom p.1 p.2).graph.m) ≤ D.M
  /-- Hierarchy forest over the `numParts` parts (Definition 4.1 on parts). -/
  K : ℕ
  parent : Fin K → Option (Fin K)
  depth : Fin K → ℕ
  depth_root : ∀ u, parent u = none → depth u = 0
  depth_child : ∀ u p, parent u = some p → depth u = depth p + 1
  partLeaf : Fin numParts → Fin K
  partLeaf_inj : Function.Injective partLeaf
  partLeaf_is_leaf : ∀ p u, parent u ≠ some (partLeaf p)
  isInternal : Fin K → Bool
  isInternal_iff : ∀ u, isInternal u = true ↔ u ∉ Set.range partLeaf
  internal_deg_ge_two : ∀ u, isInternal u = true →
    2 ≤ (Finset.univ.filter fun c : Fin K => parent c = some u).card
  height : Fin K → ℝ
  height_pos : ∀ u, isInternal u = true → 0 < height u
  height_mono : ∀ u p, isInternal u = true → parent u = some p → height u ≤ height p
  c0 : ℝ
  c0_ge_two : 2 ≤ c0
  links : List (PhysLink D)
  rootRank : Fin K → ℕ
  childRank : Fin K → Fin K → ℕ
  isAnc : Fin K → Fin K → Prop
  isAnc_refl : ∀ u, isAnc u u
  isAnc_parent : ∀ u p, parent u = some p → ∀ a, isAnc a u ↔ a = u ∨ isAnc a p
  isAnc_root : ∀ r a, parent r = none → isAnc a r → a = r
  rootOf : Fin K → Fin K
  rootOf_isRoot : ∀ u, parent (rootOf u) = none
  rootOf_anc : ∀ u, isAnc (rootOf u) u
  root_acyclic : ∀ e : Fin D.M,
    rootOf (partLeaf (partOf (D.src e))) ≠ rootOf (partLeaf (partOf (D.dst e))) →
    rootRank (rootOf (partLeaf (partOf (D.src e)))) < rootRank (rootOf (partLeaf (partOf (D.dst e))))
  light_acyclic : ∀ (C c1 c2 : Fin K) (e : Fin D.M),
    isInternal C = true →
    parent c1 = some C → parent c2 = some C → c1 ≠ c2 →
    isAnc c1 (partLeaf (partOf (D.src e))) → isAnc c2 (partLeaf (partOf (D.dst e))) →
    D.len e < height C →
    childRank C c1 < childRank C c2
  children_connected : ∀ (C : Fin K), isInternal C = true →
    ∀ (c1 c2 : Fin K), parent c1 = some C → parent c2 = some C →
      Relation.ReflTransGen
        (fun a b : Fin K =>
          parent a = some C ∧ parent b = some C ∧
          ∃ lk ∈ links, lk.weight ≤ c0 * height C ∧
            ((isAnc a (partLeaf (partOf lk.x)) ∧ isAnc b (partLeaf (partOf lk.y))) ∨
             (isAnc b (partLeaf (partOf lk.x)) ∧ isAnc a (partLeaf (partOf lk.y)))))
        c1 c2
  /-- Every replaceable atom with a parent has cutoff `≤` its parent's height. -/
  atom_cutoff_le_parent : ∀ (p : Fin numParts) (hp : isAtom p = true) (par : Fin K),
    parent (partLeaf p) = some par → atomCutoff p hp ≤ height par

/-! ## Section 4: Lemmas 5.14 (`lem:splice`) & 5.15 (`lem:substitution`) -/

section Substitution

/-- Output of Lemma 5.15 (`lem:substitution`): the substituted state graph `D'` and ordered
hierarchy `H'`, together with `oldState`, `nativeCopy`, size bounds, and Lemma 5.14 (`lem:splice`)
tight-witness preservation (with any number of visits) and no underestimates. -/
structure SubstitutedHierarchy {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) where
  D' : StateGraph phys
  N_le : D'.N ≤ 4 * D.N
  M_le : D'.M ≤ 12 * D.M + 2 * D.N
  H' : OrderedHierarchy D'
  c0_eq : H'.c0 = PH.c0
  isAnc_root : ∀ r a : Fin H'.K, H'.parent r = none → H'.isAnc a r → a = r
  oldState : Fin D'.N → Fin D.N
  proj_eq : ∀ x' : Fin D'.N, D'.proj x' = D.proj (oldState x')
  nativeCopy : Fin D.N → Fin D'.N
  oldState_nativeCopy : ∀ x : Fin D.N, oldState (nativeCopy x) = x
  /-- **Lemma 5.14 (`lem:splice`)**: Any tight walk in `D` (passing through any number of atoms
  any number of times) lifts from `nativeCopy x0` to some copy `y'` of `y` with exact length! -/
  splice_tight_walk : ∀ (sources : List (Fin phys.n × ℝ)) {x0 y : Fin D.N} {d0 : ℝ}
      (w : D.Walk x0 y),
    (d0 : WithTop ℝ) = targetDist phys sources (D.proj x0) →
    ((d0 + w.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) →
    ∃ y' : Fin D'.N, oldState y' = y ∧ ∃ w' : D'.Walk (nativeCopy x0) y', w'.len = w.len
  /-- No underestimates: every walk in `D'` respects physical distance. -/
  no_underestimates : ∀ {x' y' : Fin D'.N} (q' : D'.Walk x' y'),
    phys.dist (D'.proj x') (D'.proj y') ≤ (q'.len : WithTop ℝ)

/-- Redirect initial offers of a seeded problem on `D` to `nativeCopy` in `sub.D'`,
yielding a `SeededOrderedHierarchy sub.D'` in which every protected state of `D` retains
a protected copy! -/
def SubstitutedHierarchy.toSeeded {phys : Multigraph} {D : StateGraph phys}
    {PH : PartitionHierarchy D} (sub : SubstitutedHierarchy PH)
    (sources : List (Fin phys.n × ℝ))
    (initOffer : Fin D.N → WithTop ℝ)
    (hfeas : ∀ x : Fin D.N, targetDist phys sources (D.proj x) ≤ initOffer x) :
    SeededOrderedHierarchy sub.D' where
  toOrderedHierarchy := sub.H'
  sources := sources
  initOffer := fun x' =>
    if x' = sub.nativeCopy (sub.oldState x') then initOffer (sub.oldState x') else ⊤
  init_feasible := fun x' => by
    split_ifs
    · rw [sub.proj_eq x']; exact hfeas (sub.oldState x')
    · exact le_top

/-- **Corollary of Lemma 5.14 (`lem:splice`)**: If state `y` of `D` has a tight witness under
`(sources, initOffer)`, then there is a copy `y'` of `y` (`sub.oldState y' = y`) that is
`Protected` in `sub.toSeeded sources initOffer hfeas`! -/
theorem SubstitutedHierarchy.protected_preserved {phys : Multigraph} {D : StateGraph phys}
    {PH : PartitionHierarchy D} (sub : SubstitutedHierarchy PH)
    (sources : List (Fin phys.n × ℝ))
    (initOffer : Fin D.N → WithTop ℝ)
    (hfeas : ∀ x : Fin D.N, targetDist phys sources (D.proj x) ≤ initOffer x)
    {x0 y : Fin D.N} {d0 : ℝ} (hinit : initOffer x0 = (d0 : WithTop ℝ))
    (w : D.Walk x0 y)
    (htight : ((d0 + w.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y)) :
    ∃ y' : Fin sub.D'.N, sub.oldState y' = y ∧
      (sub.toSeeded sources initOffer hfeas).Protected y' := by
  have hd0_eq : (d0 : WithTop ℝ) = targetDist phys sources (D.proj x0) := by
    apply le_antisymm
    · have htri := targetDist_le_add_dist phys sources (D.proj x0) (D.proj y)
      have hle := htri.trans (add_le_add_right w.phys_dist_le _)
      rw [← htight] at hle
      cases hdx : targetDist phys sources (D.proj x0) with
      | top => exact le_top
      | coe dx =>
        rw [hdx, ← WithTop.coe_add] at hle
        exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hle])
    · rw [← hinit]; exact hfeas x0
  obtain ⟨y', hy', w', hw'⟩ := sub.splice_tight_walk sources w hd0_eq htight
  refine ⟨y', hy', ⟨{
    start := sub.nativeCopy x0
    walk := w'
    startVal := d0
    init_eq := by
      classical
      change (if sub.nativeCopy x0 = sub.nativeCopy (sub.oldState (sub.nativeCopy x0))
        then initOffer (sub.oldState (sub.nativeCopy x0)) else ⊤) = (d0 : WithTop ℝ)
      rw [sub.oldState_nativeCopy x0, if_pos rfl, hinit]
    tight := by rw [hw', sub.proj_eq y', hy']; exact htight }⟩⟩

/-- Helper: split a walk starting in part `p` into its maximal prefix staying inside part `p`
and the remaining suffix (either empty or starting with an arc exiting part `p`). -/
private theorem splitWalkInPart {phys : Multigraph} {D : StateGraph phys}
    {numParts : ℕ} (partOf : Fin D.N → Fin numParts) (p : Fin numParts) :
    ∀ {a b : Fin D.N} (w : D.Walk a b), partOf a = p →
      ∃ (u : Fin D.N) (w_in : D.Walk a u) (w_out : D.Walk u b),
        partOf u = p ∧
        w.len = w_in.len + w_out.len ∧
        w.edges = w_in.edges + w_out.edges ∧
        StateWalkAllArcs (fun e => partOf (D.src e) = p ∧ partOf (D.dst e) = p) w_in ∧
        (w_out.edges = 0 ∧ u = b ∨
          ∃ (v : Fin D.N) (e_ex : Fin D.M) (hs : D.src e_ex = u) (hd : D.dst e_ex = v)
            (rest : D.Walk v b),
            partOf v ≠ p ∧ w_out.len = D.len e_ex + rest.len ∧ rest.edges + 1 = w_out.edges)
  | a, _, .nil _, ha =>
    ⟨a, .nil a, .nil a, ha, by simp [StateGraph.Walk.len], rfl, trivial, Or.inl ⟨rfl, rfl⟩⟩
  | a, b, @StateGraph.Walk.cons _ _ _ c _ e hs hd rest, ha => by
    by_cases hc : partOf c = p
    · obtain ⟨u, w_in, w_out, hu, hlen, hed, hall, htail⟩ := splitWalkInPart partOf p rest hc
      refine ⟨u, .cons e hs hd w_in, w_out, hu, ?_, ?_, ?_, htail⟩
      · simp only [StateGraph.Walk.len, hlen, add_assoc]
      · simp only [StateGraph.Walk.edges, hed]; omega
      · exact ⟨⟨hs ▸ ha, hd ▸ hc⟩, hall⟩
    · refine ⟨a, .nil a, .cons e hs hd rest, ha, by simp [StateGraph.Walk.len],
        by simp [StateGraph.Walk.edges], trivial, Or.inr ⟨c, e, hs, hd, rest, hc, rfl, rfl⟩⟩

/-- Prefix tightness for a walk decomposition `w.len = w1.len + w2.len`. -/
private theorem prefix_tight_of_split {phys : Multigraph} {D : StateGraph phys}
    (sources : List (Fin phys.n × ℝ)) {x y z : Fin D.N} {d0 : ℝ}
    (w1 : D.Walk x y) (w2 : D.Walk y z)
    (hx : (d0 : WithTop ℝ) = targetDist phys sources (D.proj x))
    (hz : ((d0 + (w1.len + w2.len) : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj z)) :
    ((d0 + w1.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) := by
  apply le_antisymm
  · have htri := targetDist_le_add_dist phys sources (D.proj y) (D.proj z)
    have hle := htri.trans (add_le_add_right w2.phys_dist_le _)
    rw [← hz] at hle
    cases hdy : targetDist phys sources (D.proj y) with
    | top => exact le_top
    | coe dy =>
      rw [hdy, ← WithTop.coe_add] at hle
      exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hle])
  · have htri := targetDist_le_add_dist phys sources (D.proj x) (D.proj y)
    calc targetDist phys sources (D.proj y)
        ≤ targetDist phys sources (D.proj x) + phys.dist (D.proj x) (D.proj y) := htri
      _ ≤ (d0 : WithTop ℝ) + (w1.len : WithTop ℝ) := add_le_add (le_of_eq hx.symm) w1.phys_dist_le
      _ = ((d0 + w1.len : ℝ) : WithTop ℝ) := (WithTop.coe_add _ _).symm

/-- Pure structural assembly of `SubstitutedHierarchy PH` given the capped local hierarchy for each
atom part of `PH`. -/
private noncomputable def assembleSubstitution {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D)
    (cap : (p : Fin PH.numParts) → (hp : PH.isAtom p = true) → CappedAtomHierarchy (PH.atom p hp)) :
    SubstitutedHierarchy PH := by
  classical
  -- 1. Substituted state set `NewState` (cast-free sum of singleton parts and atom local states!):
  let AtomPart := { p : Fin PH.numParts // PH.isAtom p = true }
  let SingPart := { p : Fin PH.numParts // PH.isAtom p = false }
  let IntPH := { u : Fin PH.K // PH.isInternal u = true }
  let NewState := SingPart ⊕ (Σ p : AtomPart, Fin (cap p.1 p.2).D.N)
  let N' : ℕ := Fintype.card NewState
  let eqvS : NewState ≃ Fin N' := Fintype.equivFin NewState
  let toS : NewState → Fin N' := eqvS
  let fromS : Fin N' → NewState := eqvS.symm
  let inAtomState : (p : Fin PH.numParts) → (hp : PH.isAtom p = true) → Fin (cap p hp).D.N → Fin N' :=
    fun p hp x => toS (Sum.inr ⟨⟨p, hp⟩, x⟩)
  let inSingState : (p : Fin PH.numParts) → (hp : PH.isAtom p = false) → Fin N' :=
    fun p hp => toS (Sum.inl ⟨p, hp⟩)
  let oldState : Fin N' → Fin D.N := fun x' =>
    match fromS x' with
    | Sum.inl sp => (PH.partOf_surj sp.1).choose
    | Sum.inr px => ((PH.atomEquiv px.1.1 px.1.2).symm ((cap px.1.1 px.1.2).localProj px.2)).1
  have holdState_inAtom : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true) (xloc : Fin (cap p hp).D.N),
      oldState (inAtomState p hp xloc) = ((PH.atomEquiv p hp).symm ((cap p hp).localProj xloc)).1 := by
    intro p hp xloc; dsimp only [oldState, inAtomState, fromS, toS]; rw [Equiv.symm_apply_apply]
  have holdState_inSing : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = false),
      PH.partOf (oldState (inSingState p hp)) = p := by
    intro p hp; dsimp only [oldState, inSingState, fromS, toS]; rw [Equiv.symm_apply_apply]
    exact (PH.partOf_surj p).choose_spec
  let partOfNew : Fin N' → Fin PH.numParts := fun x' =>
    match fromS x' with
    | Sum.inl sp => sp.1
    | Sum.inr px => px.1.1
  have holdState_partOf : ∀ x' : Fin N', PH.partOf (oldState x') = partOfNew x' := by
    intro x'; dsimp only [oldState, partOfNew]
    cases fromS x' with
    | inl sp => exact (PH.partOf_surj sp.1).choose_spec
    | inr px => exact ((PH.atomEquiv px.1.1 px.1.2).symm _).2
  let nativeCopy : Fin D.N → Fin N' := fun x =>
    if hp : PH.isAtom (PH.partOf x) = true then
      inAtomState (PH.partOf x) hp ((cap (PH.partOf x) hp).nativeEntry (PH.atomEquiv (PH.partOf x) hp ⟨x, rfl⟩))
    else
      inSingState (PH.partOf x) (Bool.eq_false_iff.mpr hp)
  have holdState_nativeCopy : ∀ x : Fin D.N, oldState (nativeCopy x) = x := by
    intro x; dsimp only [nativeCopy]
    split_ifs with hp
    · rw [holdState_inAtom, (cap _ hp).nativeEntry_localProj, Equiv.symm_apply_apply]
    · exact PH.singleton_unique (PH.partOf x) (Bool.eq_false_iff.mpr hp) _ x
        (holdState_inSing _ _) rfl
  -- Size bounds on `N'` and copies per old state:
  have hcopies_le : ∀ x : Fin D.N, (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card ≤ 4 := by
    intro x
    set p := PH.partOf x
    by_cases hp : PH.isAtom p = true
    · let f : Fin (cap p hp).D.N → Fin N' := inAtomState p hp
      have hfinj : Function.Injective f := fun a b hab => by
        have h1 := eqvS.injective hab; cases h1; rfl
      have hsub : (Finset.univ.filter fun x' : Fin N' => oldState x' = x) ⊆
          (Finset.univ.filter fun y : Fin (cap p hp).D.N =>
            (cap p hp).localProj y = PH.atomEquiv p hp ⟨x, rfl⟩).image f := by
        intro x' hx'
        have hold : oldState x' = x := (Finset.mem_filter.mp hx').2
        have hpn : partOfNew x' = p := by rw [← holdState_partOf x', hold]
        cases hfx : fromS x' with
        | inl sp =>
          have hsp : sp.1 = p := by simpa [partOfNew, hfx] using hpn
          have hsp2 := sp.2; rw [hsp, hp] at hsp2; cases hsp2
        | inr qy =>
          rcases qy with ⟨⟨q, hq⟩, y⟩
          have hqp : q = p := by simpa [partOfNew, hfx] using hpn
          subst q
          have hx'eq : x' = inAtomState p hq y := eqvS.symm.injective (by simp [inAtomState, fromS, toS, hfx])
          refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx'eq.symm⟩
          rw [hx'eq, holdState_inAtom] at hold
          have hsub' : (PH.atomEquiv p hq).symm ((cap p hq).localProj y) = ⟨x, rfl⟩ := Subtype.ext hold
          have := congrArg (PH.atomEquiv p hq) hsub'
          simpa using this
      calc (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card
          ≤ ((Finset.univ.filter fun y : Fin (cap p hp).D.N =>
              (cap p hp).localProj y = PH.atomEquiv p hp ⟨x, rfl⟩).image f).card := Finset.card_le_card hsub
        _ = (Finset.univ.filter fun y : Fin (cap p hp).D.N =>
              (cap p hp).localProj y = PH.atomEquiv p hp ⟨x, rfl⟩).card := Finset.card_image_of_injective _ hfinj
        _ ≤ 4 := (cap p hp).copies_per_vertex_le _
    · have hna : PH.isAtom p = false := Bool.eq_false_iff.mpr hp
      have hsub : (Finset.univ.filter fun x' : Fin N' => oldState x' = x) ⊆ {inSingState p hna} := by
        intro x' hx'
        have hold : oldState x' = x := (Finset.mem_filter.mp hx').2
        have hpn : partOfNew x' = p := by rw [← holdState_partOf x', hold]
        rw [Finset.mem_singleton]
        cases hfx : fromS x' with
        | inl sp =>
          have hsp : sp.1 = p := by simpa [partOfNew, hfx] using hpn
          apply eqvS.symm.injective
          simp only [inSingState, fromS, toS, Equiv.symm_apply_apply, hfx]
          congr 1; exact Subtype.ext hsp
        | inr qy =>
          have hqp : qy.1.1 = p := by simpa [partOfNew, hfx] using hpn
          exact absurd (hqp ▸ qy.1.2) hp
      calc (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card
          ≤ ({inSingState p hna} : Finset (Fin N')).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ 4 := by norm_num
  have hN'_le : N' ≤ 4 * D.N := by
    have hsum : ∑ x : Fin D.N, (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card = N' := by
      rw [← Finset.card_biUnion]
      · have heq : (Finset.univ : Finset (Fin D.N)).biUnion
            (fun x => Finset.univ.filter fun x' : Fin N' => oldState x' = x) = Finset.univ := by
          ext x'; simp
        rw [heq, Finset.card_univ, Fintype.card_fin]
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x' hx' hy'
        exact hxy ((Finset.mem_filter.mp hx').2.symm.trans (Finset.mem_filter.mp hy').2)
    rw [← hsum]
    calc ∑ x : Fin D.N, (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card
        ≤ ∑ _x : Fin D.N, 4 := Finset.sum_le_sum fun x _ => hcopies_le x
      _ = 4 * D.N := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
  -- 2. Substituted arcs: internal local arcs + replicated outside arcs!
  let isOutsideArc : Fin D.M → Bool := fun e =>
    !(PH.isAtom (PH.partOf (D.src e)) && decide (PH.partOf (D.src e) = PH.partOf (D.dst e)))
  let intArcList : List (Fin N' × Fin N' × ℝ) :=
    (List.finRange PH.numParts).flatMap fun p =>
      if hp : PH.isAtom p = true then
        (List.finRange (cap p hp).D.M).map fun e =>
          (inAtomState p hp ((cap p hp).D.src e), inAtomState p hp ((cap p hp).D.dst e), (cap p hp).D.len e)
      else []
  let outArcList : List (Fin N' × Fin N' × ℝ) :=
    (List.finRange D.M).flatMap fun e =>
      if isOutsideArc e = true then
        ((List.finRange N').filter fun x' => decide (oldState x' = D.src e)).map fun x' =>
          (x', nativeCopy (D.dst e), D.len e)
      else []
  let allArcs : List (Fin N' × Fin N' × ℝ) := intArcList ++ outArcList
  have hintArc_len : intArcList.length ≤ 8 * D.M + 2 * D.N := by
    have h1 : intArcList.length =
        ∑ p : Fin PH.numParts, if hp : PH.isAtom p = true then (cap p hp).D.M else 0 := by
      dsimp only [intArcList]
      rw [List.length_flatMap]
      have hmap : ∀ (l : List (Fin PH.numParts)),
          (l.map fun p => (if hp : PH.isAtom p = true then
            (List.finRange (cap p hp).D.M).map (fun e =>
              (inAtomState p hp ((cap p hp).D.src e), inAtomState p hp ((cap p hp).D.dst e), (cap p hp).D.len e))
            else []).length).sum =
          (l.map fun p => if hp : PH.isAtom p = true then (cap p hp).D.M else 0).sum := by
        intro l; congr 1; congr 1; funext p; split_ifs <;> simp
      rw [hmap, ← Fin.sum_univ_def]
    have hsum_n : (∑ p : AtomPart, (PH.atom p.1 p.2).graph.n) ≤ D.N := by
      have hcard_eq : ∀ p : AtomPart,
          (PH.atom p.1 p.2).graph.n = (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p.1).card := by
        intro p
        rw [← Fintype.card_fin (PH.atom p.1 p.2).graph.n, ← Fintype.card_congr (PH.atomEquiv p.1 p.2), Fintype.card_subtype]
      simp_rw [hcard_eq]
      calc ∑ p : AtomPart, (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p.1).card
          = ∑ p ∈ Finset.univ.filter (fun p : Fin PH.numParts => PH.isAtom p = true),
              (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p).card := by
            refine Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
              (fun a _ b _ h => Subtype.ext h)
              (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
        _ ≤ ∑ p : Fin PH.numParts, (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = D.N := by
            rw [← Finset.card_biUnion]
            · have : (Finset.univ : Finset (Fin PH.numParts)).biUnion
                (fun p => Finset.univ.filter fun x : Fin D.N => PH.partOf x = p) = Finset.univ := by
                ext x; simp
              rw [this, Finset.card_univ, Fintype.card_fin]
            · intro p _ q _ hpq; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx hy
              exact hpq ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have hsplit : (∑ p : Fin PH.numParts, if hp : PH.isAtom p = true then (cap p hp).D.M else 0) =
        ∑ p : AtomPart, (cap p.1 p.2).D.M := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun p : Fin PH.numParts => PH.isAtom p = true) Finset.univ)]
      · refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun p hp => by rw [dif_pos (Finset.mem_filter.mp hp).2])
      · intro p _ hp
        rw [Finset.mem_filter] at hp
        have hne : ¬ PH.isAtom p = true := fun h => hp ⟨Finset.mem_univ _, h⟩
        exact dif_neg hne
    rw [h1, hsplit]
    calc ∑ p : AtomPart, (cap p.1 p.2).D.M
        ≤ ∑ p : AtomPart, (8 * (PH.atom p.1 p.2).graph.m + 2 * (PH.atom p.1 p.2).graph.n) :=
          Finset.sum_le_sum fun p _ => (cap p.1 p.2).M_le
      _ = 8 * (∑ p : AtomPart, (PH.atom p.1 p.2).graph.m) +
          2 * (∑ p : AtomPart, (PH.atom p.1 p.2).graph.n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 8 * D.M + 2 * D.N := by
          have hm_le : (∑ p : AtomPart, (PH.atom p.1 p.2).graph.m) ≤ D.M := PH.atom_edges_sum_le
          omega
  have houtArc_len : outArcList.length ≤ 4 * D.M := by
    dsimp only [outArcList]
    rw [List.length_flatMap]
    have hle_each : ∀ e : Fin D.M,
        (if isOutsideArc e = true then
          ((List.finRange N').filter fun x' => decide (oldState x' = D.src e)).map (fun x' =>
            (x', nativeCopy (D.dst e), D.len e))
        else []).length ≤ 4 := by
      intro e
      split_ifs
      · rw [List.length_map]
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        rw [show ((List.finRange N').filter fun x' => decide (oldState x' = D.src e)).toFinset =
          Finset.univ.filter fun x' : Fin N' => oldState x' = D.src e by ext x'; simp]
        exact hcopies_le (D.src e)
      · simp
    calc ((List.finRange D.M).map fun e => (if isOutsideArc e = true then
            ((List.finRange N').filter fun x' => decide (oldState x' = D.src e)).map (fun x' =>
              (x', nativeCopy (D.dst e), D.len e))
          else []).length).sum
        ≤ ((List.finRange D.M).map fun _ => 4).sum := by
          clear hN'_le hintArc_len
          generalize List.finRange D.M = l
          induction l with
          | nil => simp
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hle_each hd) ih
      _ = 4 * D.M := by simp [List.sum_replicate, mul_comm]
  have hallArcs_spec : ∀ a ∈ allArcs,
      0 ≤ a.2.2 ∧
      phys.dist (D.proj (oldState a.1)) (D.proj (oldState a.2.1)) ≤ (a.2.2 : WithTop ℝ) ∧
      ((∃ (p : Fin PH.numParts) (hp : PH.isAtom p = true) (e : Fin (cap p hp).D.M),
          a.1 = inAtomState p hp ((cap p hp).D.src e) ∧
          a.2.1 = inAtomState p hp ((cap p hp).D.dst e) ∧
          a.2.2 = (cap p hp).D.len e) ∨
       (∃ e : Fin D.M, isOutsideArc e = true ∧
          oldState a.1 = D.src e ∧ a.2.1 = nativeCopy (D.dst e) ∧ a.2.2 = D.len e)) := by
    intro a ha
    rcases List.mem_append.mp ha with hi | ho
    · obtain ⟨p, _, hp_mem⟩ := List.mem_flatMap.mp hi
      split_ifs at hp_mem with hp
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp_mem
        refine ⟨(cap p hp).D.len_nonneg e, ?_, Or.inl ⟨p, hp, e, rfl, rfl, rfl⟩⟩
        rw [holdState_inAtom, holdState_inAtom]
        have h1 := PH.atom_proj_eq p hp ((PH.atomEquiv p hp).symm ((cap p hp).localProj ((cap p hp).D.src e)))
        have h2 := PH.atom_proj_eq p hp ((PH.atomEquiv p hp).symm ((cap p hp).localProj ((cap p hp).D.dst e)))
        rw [Equiv.apply_symm_apply] at h1 h2
        rw [h1, h2, ← (cap p hp).proj_eq, ← (cap p hp).proj_eq]
        exact (cap p hp).D.arc_feasible e
      · cases hp_mem
    · obtain ⟨e, _, he_mem⟩ := List.mem_flatMap.mp ho
      split_ifs at he_mem with hout
      · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp he_mem
        have hold : oldState x' = D.src e := of_decide_eq_true (List.mem_filter.mp hx').2
        refine ⟨D.len_nonneg e, ?_, Or.inr ⟨e, hout, hold, rfl, rfl⟩⟩
        rw [hold, holdState_nativeCopy]; exact D.arc_feasible e
      · cases he_mem
  let D' : StateGraph phys :=
    { N := N'
      M := allArcs.length
      src := fun i => (allArcs[i.1]'i.isLt).1
      dst := fun i => (allArcs[i.1]'i.isLt).2.1
      len := fun i => (allArcs[i.1]'i.isLt).2.2
      len_nonneg := fun i => (hallArcs_spec _ (List.getElem_mem i.isLt)).1
      proj := fun x' => D.proj (oldState x')
      arc_feasible := fun i => (hallArcs_spec _ (List.getElem_mem i.isLt)).2.1
      outAdj := fun u => (List.finRange allArcs.length).filter fun i => decide ((allArcs[i.1]'i.isLt).1 = u)
      outAdj_mem := fun _ _ => by simp
      outAdj_nodup := fun _ => (List.nodup_finRange _).filter _
      outAdj_sum_len := by
        have hcount : ∀ u : Fin N',
            ((List.finRange allArcs.length).filter fun i => decide ((allArcs[i.1]'i.isLt).1 = u)).length =
            ∑ i : Fin allArcs.length, if (allArcs[i.1]'i.isLt).1 = u then 1 else 0 := by
          intro u
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          rw [show ((List.finRange _).filter _).toFinset =
            Finset.univ.filter (fun i : Fin allArcs.length => (allArcs[i.1]'i.isLt).1 = u) by ext i; simp]
          rw [Finset.card_filter]
        simp_rw [hcount]; rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_fin allArcs.length }
  -- 3. Substituted ordered hierarchy `H' : OrderedHierarchy D'`:
  let NewNode := IntPH ⊕ (SingPart ⊕ (Σ p : AtomPart, Fin (cap p.1 p.2).H.K))
  let K' : ℕ := Fintype.card NewNode
  let eqvK : NewNode ≃ Fin K' := Fintype.equivFin NewNode
  let toK : NewNode → Fin K' := eqvK
  let fromK : Fin K' → NewNode := eqvK.symm
  let liftPHNode : Fin PH.K → Fin K' := fun u =>
    if hu : PH.isInternal u = true then
      toK (Sum.inl ⟨u, hu⟩)
    else
      have hmem : u ∈ Set.range PH.partLeaf := by
        by_contra hnot; exact hu ((PH.isInternal_iff u).mpr hnot)
      let p := hmem.choose
      if hp : PH.isAtom p = true then
        toK (Sum.inr (Sum.inr ⟨⟨p, hp⟩, (cap p hp).singleRoot⟩))
      else
        toK (Sum.inr (Sum.inl ⟨p, Bool.eq_false_iff.mpr hp⟩))
  let toPHNode : Fin K' → Fin PH.K := fun w =>
    match fromK w with
    | Sum.inl u => u.1
    | Sum.inr (Sum.inl sp) => PH.partLeaf sp.1
    | Sum.inr (Sum.inr pv) => PH.partLeaf pv.1.1
  have hliff_int : ∀ (u : Fin PH.K) (hu : PH.isInternal u = true),
      liftPHNode u = toK (Sum.inl ⟨u, hu⟩) := fun u hu => dif_pos hu
  have hliff_part : ∀ (p : Fin PH.numParts),
      liftPHNode (PH.partLeaf p) =
        if hp : PH.isAtom p = true then toK (Sum.inr (Sum.inr ⟨⟨p, hp⟩, (cap p hp).singleRoot⟩))
        else toK (Sum.inr (Sum.inl ⟨p, Bool.eq_false_iff.mpr hp⟩)) := by
    intro p
    have hnot : PH.isInternal (PH.partLeaf p) ≠ true := fun h => ((PH.isInternal_iff _).mp h) ⟨p, rfl⟩
    dsimp only [liftPHNode]; rw [dif_neg hnot]
    have hchoose : (show PH.partLeaf p ∈ Set.range PH.partLeaf from ⟨p, rfl⟩).choose = p :=
      PH.partLeaf_inj (show PH.partLeaf p ∈ Set.range PH.partLeaf from ⟨p, rfl⟩).choose_spec
    have hfn : ∀ q : Fin PH.numParts, q = p →
        (if hp : PH.isAtom q = true then toK (Sum.inr (Sum.inr ⟨⟨q, hp⟩, (cap q hp).singleRoot⟩))
         else toK (Sum.inr (Sum.inl ⟨q, Bool.eq_false_iff.mpr hp⟩))) =
        (if hp : PH.isAtom p = true then toK (Sum.inr (Sum.inr ⟨⟨p, hp⟩, (cap p hp).singleRoot⟩))
         else toK (Sum.inr (Sum.inl ⟨p, Bool.eq_false_iff.mpr hp⟩))) := by
      rintro q rfl; rfl
    exact hfn _ hchoose
  have htoPH_lift : ∀ u : Fin PH.K, toPHNode (liftPHNode u) = u := by
    intro u
    by_cases hu : PH.isInternal u = true
    · rw [hliff_int u hu]; simp [toPHNode, fromK, toK]
    · obtain ⟨p, rfl⟩ : u ∈ Set.range PH.partLeaf := by
        by_contra hnot; exact hu ((PH.isInternal_iff u).mpr hnot)
      rw [hliff_part p]; split_ifs <;> simp [toPHNode, fromK, toK]
  have hlift_inj : Function.Injective liftPHNode := fun a b hab => by
    have := congrArg toPHNode hab; rwa [htoPH_lift, htoPH_lift] at this
  have hparent_isInt : ∀ u par : Fin PH.K, PH.parent u = some par → PH.isInternal par = true := by
    intro u par hpar; rw [PH.isInternal_iff]; rintro ⟨p, rfl⟩; exact PH.partLeaf_is_leaf p u hpar
  let parentK : Fin K' → Option (Fin K') := fun w =>
    match fromK w with
    | Sum.inl u => (PH.parent u.1).map liftPHNode
    | Sum.inr (Sum.inl sp) => (PH.parent (PH.partLeaf sp.1)).map liftPHNode
    | Sum.inr (Sum.inr pv) =>
      match (cap pv.1.1 pv.1.2).H.parent pv.2 with
      | none => (PH.parent (PH.partLeaf pv.1.1)).map liftPHNode
      | some q => some (toK (Sum.inr (Sum.inr ⟨pv.1, q⟩)))
  have hparent_lift : ∀ u : Fin PH.K, parentK (liftPHNode u) = (PH.parent u).map liftPHNode := by
    intro u
    by_cases hu : PH.isInternal u = true
    · rw [hliff_int u hu]; simp [parentK, fromK, toK]
    · obtain ⟨p, rfl⟩ : u ∈ Set.range PH.partLeaf := by
        by_contra hnot; exact hu ((PH.isInternal_iff u).mpr hnot)
      rw [hliff_part p]; split_ifs with hp
      · dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]; dsimp only
        rw [(cap p hp).singleRoot_isRoot]
      · dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]
  have hcap_root_eq : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true) (v : Fin (cap p hp).H.K),
      (cap p hp).H.parent v = none → v = (cap p hp).singleRoot := by
    intro p hp v hv
    have h1 := (cap p hp).all_rootOf_eq v
    have h2 := rootOf_eq_parentRoot (cap p hp).H (cap p hp).isAnc_root v
    rw [parentRoot] at h2
    split at h2
    · exact h2.symm.trans h1
    · next q hq => rw [hv] at hq; cases hq
  let depthK : Fin K' → ℕ := fun w =>
    match fromK w with
    | Sum.inl u => PH.depth u.1
    | Sum.inr (Sum.inl sp) => PH.depth (PH.partLeaf sp.1)
    | Sum.inr (Sum.inr pv) => PH.depth (PH.partLeaf pv.1.1) + (cap pv.1.1 pv.1.2).H.depth pv.2
  have hdepth_rootK : ∀ w, parentK w = none → depthK w = 0 := by
    intro w hw; dsimp only [parentK, depthK] at hw ⊢
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hw; cases hp : PH.parent u.1 with
      | none => exact PH.depth_root u.1 hp
      | some _ => simp [hp] at hw
    | inr r =>
      cases r with
      | inl p =>
        rw [hf] at hw; cases hp : PH.parent (PH.partLeaf p.1) with
        | none => exact PH.depth_root _ hp
        | some _ => simp [hp] at hw
      | inr pv =>
        rw [hf] at hw; dsimp only at hw
        cases hv : (cap pv.1.1 pv.1.2).H.parent pv.2 with
        | none =>
          rw [hv] at hw; dsimp only at hw
          have hd0 := (cap pv.1.1 pv.1.2).H.depth_root pv.2 hv
          cases hp : PH.parent (PH.partLeaf pv.1.1) with
          | none => dsimp only; rw [PH.depth_root _ hp, hd0]
          | some _ => simp [hp] at hw
        | some _ => rw [hv] at hw; cases hw
  have hdepth_childK : ∀ w par, parentK w = some par → depthK w = depthK par + 1 := by
    intro w par hw; dsimp only [parentK, depthK] at hw ⊢
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hw; cases hp : PH.parent u.1 with
      | none => simp [hp] at hw
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq] at hw
        subst hw
        rw [hliff_int p (hparent_isInt u.1 p hp)]
        simp only [fromK, toK, Equiv.symm_apply_apply]
        exact PH.depth_child u.1 p hp
    | inr r =>
      cases r with
      | inl p =>
        rw [hf] at hw; cases hp : PH.parent (PH.partLeaf p.1) with
        | none => simp [hp] at hw
        | some par0 =>
          simp only [hp, Option.map_some, Option.some.injEq] at hw
          subst hw
          rw [hliff_int par0 (hparent_isInt _ par0 hp)]
          simp only [fromK, toK, Equiv.symm_apply_apply]
          exact PH.depth_child _ par0 hp
      | inr pv =>
        rw [hf] at hw; dsimp only at hw
        cases hv : (cap pv.1.1 pv.1.2).H.parent pv.2 with
        | none =>
          rw [hv] at hw
          have hd0 := (cap pv.1.1 pv.1.2).H.depth_root pv.2 hv
          cases hp : PH.parent (PH.partLeaf pv.1.1) with
          | none => simp [hp] at hw
          | some par0 =>
            simp only [hp, Option.map_some, Option.some.injEq] at hw
            subst hw
            rw [hliff_int par0 (hparent_isInt _ par0 hp)]
            simp only [fromK, toK, Equiv.symm_apply_apply, hd0, add_zero]
            exact PH.depth_child _ par0 hp
        | some q =>
          rw [hv] at hw
          have hpar : par = toK (Sum.inr (Sum.inr ⟨pv.1, q⟩)) := (Option.some.inj hw).symm
          subst hpar
          simp only [fromK, toK, Equiv.symm_apply_apply]
          have hdq := (cap pv.1.1 pv.1.2).H.depth_child pv.2 q hv
          omega
  let leafK : Fin D'.N → Fin K' := fun x' =>
    match fromS x' with
    | Sum.inl sp => toK (Sum.inr (Sum.inl sp))
    | Sum.inr ax => toK (Sum.inr (Sum.inr ⟨ax.1, (cap ax.1.1 ax.1.2).H.leaf ax.2⟩))
  have hleaf_inAtom : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true) (xloc : Fin (cap p hp).D.N),
      leafK (inAtomState p hp xloc) = toK (Sum.inr (Sum.inr ⟨⟨p, hp⟩, (cap p hp).H.leaf xloc⟩)) := by
    intro p hp xloc; dsimp only [leafK, inAtomState, fromS, toS]; rw [Equiv.symm_apply_apply]
  have hleaf_inSing : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = false),
      leafK (inSingState p hp) = toK (Sum.inr (Sum.inl ⟨p, hp⟩)) := by
    intro p hp; dsimp only [leafK, inSingState, fromS, toS]; rw [Equiv.symm_apply_apply]
  have hleaf_injK : Function.Injective leafK := by
    intro a b hab
    dsimp only [leafK] at hab
    apply eqvS.symm.injective
    change fromS a = fromS b
    cases hfa : fromS a with
    | inl sa =>
      cases hfb : fromS b with
      | inl sb =>
        rw [hfa, hfb] at hab
        have h1 := eqvK.injective hab; cases h1; rfl
      | inr pb => rw [hfa, hfb] at hab; cases eqvK.injective hab
    | inr pa =>
      cases hfb : fromS b with
      | inl sb => rw [hfa, hfb] at hab; cases eqvK.injective hab
      | inr pb =>
        rw [hfa, hfb] at hab
        rcases pa with ⟨ap1, x1⟩; rcases pb with ⟨ap2, x2⟩
        have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective hab))
        have hap : ap1 = ap2 := congrArg Sigma.fst h2
        subst hap
        have hl : (cap ap1.1 ap1.2).H.leaf x1 = (cap ap1.1 ap1.2).H.leaf x2 :=
          eq_of_heq (Sigma.mk.inj h2).2
        rw [(cap ap1.1 ap1.2).H.leaf_inj hl]
  have hleaf_is_leafK : ∀ x' w, parentK w ≠ some (leafK x') := by
    intro x' w hw
    have hnot_int : ∀ (u : Fin PH.K) (hu : PH.isInternal u = true), toK (Sum.inl ⟨u, hu⟩) ≠ leafK x' := by
      intro u hu h; dsimp only [leafK] at h
      cases hfx : fromS x' <;> (rw [hfx] at h; dsimp only at h; cases eqvK.injective h)
    dsimp only [parentK] at hw
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hw; dsimp only at hw; cases hp : PH.parent u.1 with
      | none => simp [hp] at hw
      | some par =>
        simp only [hp, Option.map_some, Option.some.injEq] at hw
        rw [hliff_int par (hparent_isInt u.1 par hp)] at hw
        exact hnot_int par _ hw
    | inr r =>
      cases r with
      | inl sp =>
        rw [hf] at hw; dsimp only at hw; cases hp : PH.parent (PH.partLeaf sp.1) with
        | none => simp [hp] at hw
        | some par =>
          simp only [hp, Option.map_some, Option.some.injEq] at hw
          rw [hliff_int par (hparent_isInt _ par hp)] at hw
          exact hnot_int par _ hw
      | inr pv =>
        rw [hf] at hw; dsimp only at hw
        cases hv : (cap pv.1.1 pv.1.2).H.parent pv.2 with
        | none =>
          rw [hv] at hw; cases hp : PH.parent (PH.partLeaf pv.1.1) with
          | none => simp [hp] at hw
          | some par =>
            simp only [hp, Option.map_some, Option.some.injEq] at hw
            rw [hliff_int par (hparent_isInt _ par hp)] at hw
            exact hnot_int par _ hw
        | some q =>
          rw [hv] at hw; have h1 := Option.some.inj hw
          dsimp only [leafK] at h1
          cases hfx : fromS x' with
          | inl sp => rw [hfx] at h1; cases eqvK.injective h1
          | inr ax =>
            rw [hfx] at h1
            rcases pv with ⟨ap1, v1⟩; rcases ax with ⟨ap2, x2⟩
            have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective h1))
            have hap : ap1 = ap2 := congrArg Sigma.fst h2
            subst hap
            have hql : q = (cap ap1.1 ap1.2).H.leaf x2 := eq_of_heq (Sigma.mk.inj h2).2
            rw [hql] at hv
            exact (cap ap1.1 ap1.2).H.leaf_is_leaf x2 v1 hv
  let isIntK : Fin K' → Bool := fun w =>
    match fromK w with
    | Sum.inl _ => true
    | Sum.inr (Sum.inl _) => false
    | Sum.inr (Sum.inr pv) => (cap pv.1.1 pv.1.2).H.isInternal pv.2
  have hisInt_iffK : ∀ w, isIntK w = true ↔ w ∉ Set.range leafK := by
    intro w; dsimp only [isIntK]
    cases hf : fromK w with
    | inl u =>
      simp only [true_iff, Set.mem_range, not_exists]
      intro x' hx'; have h1 := congrArg fromK hx'; rw [hf] at h1
      dsimp only [leafK, fromK, toK] at h1
      cases hfx : fromS x' <;> (rw [hfx] at h1; dsimp only at h1; rw [Equiv.symm_apply_apply] at h1; cases h1)
    | inr r =>
      cases r with
      | inl sp =>
        simp only [Bool.false_eq_true, false_iff, not_not, Set.mem_range]
        refine ⟨inSingState sp.1 sp.2, ?_⟩
        rw [hleaf_inSing]; exact eqvK.symm.injective (by simp [fromK, toK, hf])
      | inr pv =>
        rcases pv with ⟨ap, v⟩
        rw [(cap ap.1 ap.2).H.isInternal_iff]
        simp only [Set.mem_range, not_exists]
        constructor
        · intro hnot x' hx'
          have h1 := congrArg fromK hx'; rw [hf] at h1
          dsimp only [leafK, fromK, toK] at h1
          cases hfx : fromS x' with
          | inl _ => rw [hfx] at h1; dsimp only at h1; rw [Equiv.symm_apply_apply] at h1; cases h1
          | inr ax =>
            rw [hfx] at h1; dsimp only at h1; rw [Equiv.symm_apply_apply] at h1
            rcases ax with ⟨ap2, xloc⟩
            have h2 := Sum.inr.inj (Sum.inr.inj h1)
            have hap : ap2 = ap := congrArg Sigma.fst h2
            subst hap
            have hlv : (cap ap2.1 ap2.2).H.leaf xloc = v := eq_of_heq (Sigma.mk.inj h2).2
            exact hnot xloc hlv
        · intro hnot xloc hxloc
          apply hnot (inAtomState ap.1 ap.2 xloc)
          rw [hleaf_inAtom, hxloc]
          exact eqvK.symm.injective (by dsimp only [fromK, toK] at hf ⊢; rw [Equiv.symm_apply_apply, hf])
  have hdeg2K : ∀ w, isIntK w = true →
      2 ≤ (Finset.univ.filter fun ch : Fin K' => parentK ch = some w).card := by
    intro w hw
    cases hf : fromK w with
    | inl u =>
      have hw_eq : w = liftPHNode u.1 := by
        rw [hliff_int u.1 u.2]; exact eqvK.symm.injective (by simp [fromK, toK, hf])
      subst hw_eq
      have hsub : (Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u.1).image liftPHNode ⊆
          Finset.univ.filter fun ch : Fin K' => parentK ch = some (liftPHNode u.1) := by
        intro ch hch
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hch
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hparent_lift c, (Finset.mem_filter.mp hc).2]; rfl
      calc 2 ≤ (Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u.1).card :=
            PH.internal_deg_ge_two u.1 u.2
        _ = ((Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u.1).image liftPHNode).card :=
            (Finset.card_image_of_injective _ hlift_inj).symm
        _ ≤ _ := Finset.card_le_card hsub
    | inr r =>
      cases r with
      | inl sp => simp [isIntK, hf] at hw
      | inr pv =>
        rcases pv with ⟨ap, v⟩
        have hv_int : (cap ap.1 ap.2).H.isInternal v = true := by simpa [isIntK, hf] using hw
        have hw_eq : w = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) :=
          eqvK.symm.injective (by simp [fromK, toK, hf])
        subst hw_eq
        let f : Fin (cap ap.1 ap.2).H.K → Fin K' := fun q => toK (Sum.inr (Sum.inr ⟨ap, q⟩))
        have hfinj : Function.Injective f := fun a b hab => by
          have := eqvK.injective hab; cases this; rfl
        have hsub : (Finset.univ.filter fun q : Fin (cap ap.1 ap.2).H.K =>
            (cap ap.1 ap.2).H.parent q = some v).image f ⊆
            Finset.univ.filter fun ch : Fin K' => parentK ch = some (toK (Sum.inr (Sum.inr ⟨ap, v⟩))) := by
          intro ch hch
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hch
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [parentK, f, fromK, toK]
          rw [Equiv.symm_apply_apply]; dsimp only
          rw [(Finset.mem_filter.mp hq).2]
        calc 2 ≤ (Finset.univ.filter fun q : Fin (cap ap.1 ap.2).H.K =>
              (cap ap.1 ap.2).H.parent q = some v).card :=
            (cap ap.1 ap.2).H.internal_deg_ge_two v hv_int
          _ = ((Finset.univ.filter fun q : Fin (cap ap.1 ap.2).H.K =>
              (cap ap.1 ap.2).H.parent q = some v).image f).card :=
            (Finset.card_image_of_injective _ hfinj).symm
          _ ≤ _ := Finset.card_le_card hsub
  let heightK : Fin K' → ℝ := fun w =>
    match fromK w with
    | Sum.inl u => PH.height u.1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr pv) => (cap pv.1.1 pv.1.2).H.height pv.2
  have hheight_posK : ∀ w, isIntK w = true → 0 < heightK w := by
    intro w hw; dsimp only [isIntK, heightK] at hw ⊢
    cases hf : fromK w with
    | inl u => exact PH.height_pos u.1 u.2
    | inr r =>
      cases r with
      | inl _ => rw [hf] at hw; cases hw
      | inr pv => rw [hf] at hw; dsimp only at hw; exact (cap pv.1.1 pv.1.2).H.height_pos pv.2 hw
  have hheight_monoK : ∀ w par, isIntK w = true → parentK w = some par → heightK w ≤ heightK par := by
    intro w par hw hpar; dsimp only [parentK] at hpar
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hpar; cases hp : PH.parent u.1 with
      | none => simp [hp] at hpar
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq] at hpar
        subst hpar
        rw [hliff_int p (hparent_isInt u.1 p hp)]
        dsimp only [heightK]; rw [hf]; simp only [fromK, toK, Equiv.symm_apply_apply]
        exact PH.height_mono u.1 p u.2 hp
    | inr r =>
      cases r with
      | inl _ => simp [isIntK, hf] at hw
      | inr pv =>
        rcases pv with ⟨ap, v⟩
        have hv_int : (cap ap.1 ap.2).H.isInternal v = true := by simpa [isIntK, hf] using hw
        rw [hf] at hpar; dsimp only at hpar
        cases hv : (cap ap.1 ap.2).H.parent v with
        | none =>
          rw [hv] at hpar
          cases hp : PH.parent (PH.partLeaf ap.1) with
          | none => simp [hp] at hpar
          | some p =>
            simp only [hp, Option.map_some, Option.some.injEq] at hpar
            subst hpar
            rw [hliff_int p (hparent_isInt _ p hp)]
            dsimp only [heightK]; rw [hf]; simp only [fromK, toK, Equiv.symm_apply_apply]
            exact ((cap ap.1 ap.2).height_le_c v hv_int).trans (PH.atom_cutoff_le_parent ap.1 ap.2 p hp)
        | some q =>
          rw [hv] at hpar
          have hpeq : par = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) := (Option.some.inj hpar).symm
          subst hpeq
          dsimp only [heightK]; rw [hf]; simp only [fromK, toK, Equiv.symm_apply_apply]
          exact (cap ap.1 ap.2).H.height_mono v q hv_int hv
  -- Ancestor & root helpers for `parentK`:
  let isAncK : Fin K' → Fin K' → Prop := ParentAnc parentK
  have hisAnc_reflK : ∀ w, isAncK w w := fun _ => Relation.ReflTransGen.refl
  have hisAnc_parentK : ∀ w par, parentK w = some par → ∀ a, isAncK a w ↔ a = w ∨ isAncK a par := by
    intro w par hpar a
    constructor
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | @tail b _ hab hbw => rw [hpar] at hbw; exact Or.inr ((Option.some.inj hbw.symm) ▸ hab)
    · rintro (rfl | hap)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail hap hpar
  have hisAnc_rootK : ∀ r a : Fin K', parentK r = none → isAncK a r → a = r := by
    intro r a hr h; cases h with | refl => rfl | @tail _ _ _ h' => rw [hr] at h'; cases h'
  -- Key structural transport lemmas between `PH`, `(cap p hp).H`, and `parentK`!
  have htoPH_leaf : ∀ x' : Fin D'.N, toPHNode (leafK x') = PH.partLeaf (PH.partOf (oldState x')) := by
    intro x'; rw [holdState_partOf x']; dsimp only [leafK, toPHNode, partOfNew, fromK, toK]
    cases fromS x' <;> simp
  have htoPH_step : ∀ w par : Fin K', parentK w = some par →
      toPHNode w = toPHNode par ∨ PH.parent (toPHNode w) = some (toPHNode par) := by
    intro w par hpar; dsimp only [parentK] at hpar
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hpar; dsimp only at hpar; cases hp : PH.parent u.1 with
      | none => simp [hp] at hpar
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq] at hpar
        subst hpar; right; rw [htoPH_lift]; dsimp only [toPHNode]; rw [hf]; exact hp
    | inr r =>
      cases r with
      | inl sp =>
        rw [hf] at hpar; dsimp only at hpar; cases hp : PH.parent (PH.partLeaf sp.1) with
        | none => simp [hp] at hpar
        | some p =>
          simp only [hp, Option.map_some, Option.some.injEq] at hpar
          subst hpar; right; rw [htoPH_lift]; dsimp only [toPHNode]; rw [hf]; exact hp
      | inr pv =>
        rw [hf] at hpar; dsimp only at hpar
        cases hv : (cap pv.1.1 pv.1.2).H.parent pv.2 with
        | none =>
          rw [hv] at hpar; dsimp only at hpar; cases hp : PH.parent (PH.partLeaf pv.1.1) with
          | none => simp [hp] at hpar
          | some p =>
            simp only [hp, Option.map_some, Option.some.injEq] at hpar
            subst hpar; right; rw [htoPH_lift]; dsimp only [toPHNode]; rw [hf]; exact hp
        | some q =>
          rw [hv] at hpar; dsimp only at hpar
          have hpeq : par = toK (Sum.inr (Sum.inr ⟨pv.1, q⟩)) := (Option.some.inj hpar).symm
          subst hpeq; left; dsimp only [toPHNode, fromK, toK] at hf ⊢; rw [hf, Equiv.symm_apply_apply]
  have htoPH_anc : ∀ a w : Fin K', isAncK a w → PH.isAnc (toPHNode a) (toPHNode w) := by
    intro a w h
    induction h with
    | refl => exact PH.isAnc_refl _
    | @tail b c _ hbc ih =>
      rcases htoPH_step c b hbc with heq | hpar
      · rwa [heq]
      · exact (PH.isAnc_parent _ _ hpar _).mpr (Or.inr ih)
  have hPH_anc_to_K : ∀ a u : Fin PH.K, PH.isAnc a u → isAncK (liftPHNode a) (liftPHNode u) := by
    intro a u h
    have hgen : ∀ d (v : Fin PH.K), PH.depth v = d → PH.isAnc a v → isAncK (liftPHNode a) (liftPHNode v) := by
      intro d
      induction d with
      | zero =>
        intro v hd hav
        cases hp : PH.parent v with
        | none => rw [PH.isAnc_root v a hp hav]; exact Relation.ReflTransGen.refl
        | some p => have := PH.depth_child v p hp; omega
      | succ d ih =>
        intro v hd hav
        cases hp : PH.parent v with
        | none => have := PH.depth_root v hp; omega
        | some p =>
          rcases (PH.isAnc_parent v p hp a).mp hav with rfl | hap
          · exact Relation.ReflTransGen.refl
          · have hpar : parentK (liftPHNode v) = some (liftPHNode p) := by rw [hparent_lift v, hp]; rfl
            exact Relation.ReflTransGen.tail (ih p (by have := PH.depth_child v p hp; omega) hap) hpar
    exact hgen _ u rfl h
  have hcap_anc_to_K : ∀ (ap : AtomPart) (a v : Fin (cap ap.1 ap.2).H.K),
      (cap ap.1 ap.2).H.isAnc a v →
      isAncK (toK (Sum.inr (Sum.inr ⟨ap, a⟩))) (toK (Sum.inr (Sum.inr ⟨ap, v⟩))) := by
    intro ap a v h
    have hpa := (isAnc_iff_parentAnc (cap ap.1 ap.2).H (cap ap.1 ap.2).isAnc_root a v).mp h
    clear h
    induction hpa with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      have hpar : parentK (toK (Sum.inr (Sum.inr ⟨ap, c⟩))) = some (toK (Sum.inr (Sum.inr ⟨ap, b⟩))) := by
        dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hbc]
      exact Relation.ReflTransGen.tail ih hpar
  have hlift_part_anc_leaf : ∀ x' : Fin D'.N, isAncK (liftPHNode (PH.partLeaf (PH.partOf (oldState x')))) (leafK x') := by
    intro x'
    rw [holdState_partOf x']
    cases hfx : fromS x' with
    | inl sp =>
      have hpn : partOfNew x' = sp.1 := by simp [partOfNew, hfx]
      rw [hpn, hliff_part sp.1, dif_neg (by rw [sp.2]; decide)]
      have hlf : leafK x' = toK (Sum.inr (Sum.inl sp)) := by simp [leafK, hfx]
      rw [hlf]; exact Relation.ReflTransGen.refl
    | inr ax =>
      rcases ax with ⟨ap, xloc⟩
      have hpn : partOfNew x' = ap.1 := by simp [partOfNew, hfx]
      rw [hpn, hliff_part ap.1, dif_pos ap.2]
      have hlf : leafK x' = toK (Sum.inr (Sum.inr ⟨ap, (cap ap.1 ap.2).H.leaf xloc⟩)) := by simp [leafK, hfx]
      rw [hlf]
      have hroot_anc : (cap ap.1 ap.2).H.isAnc (cap ap.1 ap.2).singleRoot ((cap ap.1 ap.2).H.leaf xloc) := by
        rw [← (cap ap.1 ap.2).all_rootOf_eq ((cap ap.1 ap.2).H.leaf xloc)]
        exact (cap ap.1 ap.2).H.rootOf_anc _
      exact hcap_anc_to_K ap _ _ hroot_anc
  have hatom_anc_implies : ∀ (ap : AtomPart) (v : Fin (cap ap.1 ap.2).H.K) (w : Fin K'),
      isAncK (toK (Sum.inr (Sum.inr ⟨ap, v⟩))) w →
      ∃ q : Fin (cap ap.1 ap.2).H.K, w = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) ∧ (cap ap.1 ap.2).H.isAnc v q := by
    intro ap v w h
    have hgen : ∀ a b : Fin K', ParentAnc parentK a b →
        a = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) →
        ∃ q : Fin (cap ap.1 ap.2).H.K, b = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) ∧ (cap ap.1 ap.2).H.isAnc v q := by
      intro a b hab
      induction hab with
      | refl => intro ha; exact ⟨v, ha, (cap ap.1 ap.2).H.isAnc_refl v⟩
      | @tail c d _ hcd ih =>
        intro ha
        obtain ⟨qc, hceq, hvc⟩ := ih ha
        subst hceq
        dsimp only [parentK] at hcd
        cases hf : fromK d with
        | inl u =>
          rw [hf] at hcd; cases hp : PH.parent u.1 with
          | none => simp [hp] at hcd
          | some par =>
            simp only [hp, Option.map_some, Option.some.injEq] at hcd
            rw [hliff_int par (hparent_isInt u.1 par hp)] at hcd; cases eqvK.injective hcd
        | inr r =>
          cases r with
          | inl sp =>
            rw [hf] at hcd; cases hp : PH.parent (PH.partLeaf sp.1) with
            | none => simp [hp] at hcd
            | some par =>
              simp only [hp, Option.map_some, Option.some.injEq] at hcd
              rw [hliff_int par (hparent_isInt _ par hp)] at hcd; cases eqvK.injective hcd
          | inr pq =>
            rcases pq with ⟨ap2, qd⟩
            rw [hf] at hcd; dsimp only at hcd
            cases hv : (cap ap2.1 ap2.2).H.parent qd with
            | none =>
              rw [hv] at hcd; cases hp : PH.parent (PH.partLeaf ap2.1) with
              | none => simp [hp] at hcd
              | some par =>
                simp only [hp, Option.map_some, Option.some.injEq] at hcd
                rw [hliff_int par (hparent_isInt _ par hp)] at hcd; cases eqvK.injective hcd
            | some qpar =>
              rw [hv] at hcd
              have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective (Option.some.inj hcd)))
              have hap : ap2 = ap := congrArg Sigma.fst h2
              subst hap
              have hqq : qpar = qc := eq_of_heq (Sigma.mk.inj h2).2
              subst hqq
              refine ⟨qd, eqvK.symm.injective (by simp [fromK, toK, hf]), ?_⟩
              exact ((cap ap2.1 ap2.2).H.isAnc_parent qd qpar hv v).mpr (Or.inr hvc)
    exact hgen _ w h rfl
  let rootOfK : Fin K' → Fin K' := fun w => liftPHNode (PH.rootOf (toPHNode w))
  have hrootOf_isRootK : ∀ w, parentK (rootOfK w) = none := fun w => by
    dsimp only [rootOfK]; rw [hparent_lift, PH.rootOf_isRoot]; rfl
  have hrootOf_ancK : ∀ w, isAncK (rootOfK w) w := by
    intro w
    have h1 : isAncK (liftPHNode (PH.rootOf (toPHNode w))) (liftPHNode (toPHNode w)) :=
      hPH_anc_to_K _ _ (PH.rootOf_anc _)
    have h2 : isAncK (liftPHNode (toPHNode w)) w := by
      cases hf : fromK w with
      | inl u =>
        have hw : w = toK (Sum.inl u) := eqvK.symm.injective (by simp [fromK, toK, hf])
        have hto : toPHNode w = u.1 := by simp [toPHNode, hf]
        rw [hto, hliff_int u.1 u.2, ← hw]; exact Relation.ReflTransGen.refl
      | inr r =>
        cases r with
        | inl sp =>
          have hw : w = toK (Sum.inr (Sum.inl sp)) := eqvK.symm.injective (by simp [fromK, toK, hf])
          have hto : toPHNode w = PH.partLeaf sp.1 := by simp [toPHNode, hf]
          rw [hto, hliff_part sp.1, dif_neg (by rw [sp.2]; decide), ← hw]; exact Relation.ReflTransGen.refl
        | inr pv =>
          rcases pv with ⟨ap, v⟩
          have hw : w = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) := eqvK.symm.injective (by simp [fromK, toK, hf])
          have hto : toPHNode w = PH.partLeaf ap.1 := by simp [toPHNode, hf]
          rw [hto, hliff_part ap.1, dif_pos ap.2, hw]
          have hanc : (cap ap.1 ap.2).H.isAnc (cap ap.1 ap.2).singleRoot v := by
            rw [← (cap ap.1 ap.2).all_rootOf_eq v]; exact (cap ap.1 ap.2).H.rootOf_anc v
          exact hcap_anc_to_K ap _ v hanc
    exact Relation.ReflTransGen.trans h1 h2
  -- Links of `H'`: redirected `PH.links` ++ embedded local links of all capped atoms!
  let liftPHLink : PhysLink D → PhysLink D' := fun lk =>
    { x := nativeCopy lk.x
      y := nativeCopy lk.y
      weight := lk.weight
      weight_nonneg := lk.weight_nonneg
      certified := by
        change phys.dist (D.proj (oldState (nativeCopy lk.x))) (D.proj (oldState (nativeCopy lk.y))) ≤ _
        rw [holdState_nativeCopy, holdState_nativeCopy]; exact lk.certified }
  let liftAtomLink : (ap : AtomPart) → PhysLink (cap ap.1 ap.2).D → PhysLink D' := fun ap lk =>
    { x := inAtomState ap.1 ap.2 lk.x
      y := inAtomState ap.1 ap.2 lk.y
      weight := lk.weight
      weight_nonneg := lk.weight_nonneg
      certified := by
        change phys.dist (D.proj (oldState (inAtomState ap.1 ap.2 lk.x)))
          (D.proj (oldState (inAtomState ap.1 ap.2 lk.y))) ≤ _
        rw [holdState_inAtom, holdState_inAtom]
        have h1 := PH.atom_proj_eq ap.1 ap.2 ((PH.atomEquiv ap.1 ap.2).symm ((cap ap.1 ap.2).localProj lk.x))
        have h2 := PH.atom_proj_eq ap.1 ap.2 ((PH.atomEquiv ap.1 ap.2).symm ((cap ap.1 ap.2).localProj lk.y))
        rw [Equiv.apply_symm_apply] at h1 h2
        rw [h1, h2, ← (cap ap.1 ap.2).proj_eq, ← (cap ap.1 ap.2).proj_eq]
        exact lk.certified }
  let oldLinksLifted : List (PhysLink D') := PH.links.map liftPHLink
  let atomLinksLifted : List (PhysLink D') :=
    (List.finRange PH.numParts).flatMap fun p =>
      if hp : PH.isAtom p = true then
        (cap p hp).H.links.map (liftAtomLink ⟨p, hp⟩)
      else []
  let allLinksK : List (PhysLink D') := oldLinksLifted ++ atomLinksLifted
  let childRankK : Fin K' → Fin K' → ℕ := fun C ch =>
    match fromK C with
    | Sum.inl u => PH.childRank u.1 (toPHNode ch)
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr pv) =>
      match fromK ch with
      | Sum.inr (Sum.inr pq) =>
        if h : pq.1 = pv.1 then (cap pv.1.1 pv.1.2).H.childRank pv.2 (h ▸ pq.2) else 0
      | _ => 0
  let H' : OrderedHierarchy D' :=
    { K := K'
      parent := parentK
      depth := depthK
      depth_root := hdepth_rootK
      depth_child := hdepth_childK
      leaf := leafK
      leaf_inj := hleaf_injK
      leaf_is_leaf := hleaf_is_leafK
      isInternal := isIntK
      isInternal_iff := hisInt_iffK
      internal_deg_ge_two := hdeg2K
      height := heightK
      height_pos := hheight_posK
      height_mono := hheight_monoK
      c0 := PH.c0
      c0_ge_one := by linarith [PH.c0_ge_two]
      links := allLinksK
      rootRank := fun w => PH.rootRank (toPHNode w)
      childRank := childRankK
      isAnc := isAncK
      isAnc_refl := hisAnc_reflK
      isAnc_parent := hisAnc_parentK
      rootOf := rootOfK
      rootOf_isRoot := hrootOf_isRootK
      rootOf_anc := hrootOf_ancK
      root_acyclic := fun i hne => by
        have hsp := (hallArcs_spec _ (List.getElem_mem i.isLt)).2.2
        rcases hsp with ⟨p, hp, e, hsrc, hdst, _⟩ | ⟨e, _, hsrc, hdst, _⟩
        · exfalso; apply hne
          change rootOfK (leafK (allArcs[i.1]'i.isLt).1) = rootOfK (leafK (allArcs[i.1]'i.isLt).2.1)
          dsimp only [rootOfK]; rw [htoPH_leaf, htoPH_leaf, hsrc, hdst, holdState_inAtom, holdState_inAtom]
          rw [((PH.atomEquiv p hp).symm _).2, ((PH.atomEquiv p hp).symm _).2]
        · have hr1 : toPHNode (rootOfK (leafK (D'.src i))) = PH.rootOf (PH.partLeaf (PH.partOf (D.src e))) := by
            dsimp only [rootOfK]; rw [htoPH_lift, htoPH_leaf]
            change PH.rootOf (PH.partLeaf (PH.partOf (oldState (allArcs[i.1]'i.isLt).1))) = _
            rw [hsrc]
          have hr2 : toPHNode (rootOfK (leafK (D'.dst i))) = PH.rootOf (PH.partLeaf (PH.partOf (D.dst e))) := by
            dsimp only [rootOfK]; rw [htoPH_lift, htoPH_leaf]
            change PH.rootOf (PH.partLeaf (PH.partOf (oldState (allArcs[i.1]'i.isLt).2.1))) = _
            rw [hdst, holdState_nativeCopy]
          have hne_ph : PH.rootOf (PH.partLeaf (PH.partOf (D.src e))) ≠ PH.rootOf (PH.partLeaf (PH.partOf (D.dst e))) := by
            intro he; apply hne; dsimp only [rootOfK]; rw [htoPH_leaf, htoPH_leaf]
            change liftPHNode (PH.rootOf (PH.partLeaf (PH.partOf (oldState (allArcs[i.1]'i.isLt).1)))) =
              liftPHNode (PH.rootOf (PH.partLeaf (PH.partOf (oldState (allArcs[i.1]'i.isLt).2.1))))
            rw [hsrc, hdst, holdState_nativeCopy, he]
          change PH.rootRank (toPHNode (rootOfK (leafK (D'.src i)))) < PH.rootRank (toPHNode (rootOfK (leafK (D'.dst i))))
          rw [hr1, hr2]
          exact PH.root_acyclic e hne_ph
      light_acyclic := fun C c1 c2 i hInt hc1 hc2 hne ha1 ha2 hlt => by
        cases hC : fromK C with
        | inl u =>
          have hCeq : C = liftPHNode u.1 := by
            rw [hliff_int u.1 u.2]; exact eqvK.symm.injective (by simp [fromK, toK, hC])
          have hch_ph : ∀ ch : Fin K', parentK ch = some C →
              PH.parent (toPHNode ch) = some u.1 ∧ ch = liftPHNode (toPHNode ch) := by
            intro ch hch; dsimp only [parentK] at hch
            cases hfc : fromK ch with
            | inl v =>
              rw [hfc] at hch; cases hp : PH.parent v.1 with
              | none => simp [hp] at hch
              | some p =>
                simp only [hp, Option.map_some, Option.some.injEq] at hch
                have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                simp only [toPHNode, hfc]; rw [hliff_int v.1 v.2]
                exact eqvK.symm.injective (by simp [fromK, toK, hfc])
            | inr r =>
              cases r with
              | inl sp =>
                rw [hfc] at hch; cases hp : PH.parent (PH.partLeaf sp.1) with
                | none => simp [hp] at hch
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hch
                  have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                  refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                  simp only [toPHNode, hfc]; rw [hliff_part sp.1, dif_neg (by rw [sp.2]; decide)]
                  exact eqvK.symm.injective (by simp [fromK, toK, hfc])
              | inr pv =>
                rcases pv with ⟨ap, v⟩
                rw [hfc] at hch; dsimp only at hch
                cases hv : (cap ap.1 ap.2).H.parent v with
                | none =>
                  rw [hv] at hch; cases hp : PH.parent (PH.partLeaf ap.1) with
                  | none => simp [hp] at hch
                  | some p =>
                    simp only [hp, Option.map_some, Option.some.injEq] at hch
                    have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                    have hvr := hcap_root_eq ap.1 ap.2 v hv
                    refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                    simp only [toPHNode, hfc]; rw [hliff_part ap.1, dif_pos ap.2, ← hvr]
                    exact eqvK.symm.injective (by dsimp only [fromK, toK] at hfc ⊢; rw [hfc, Equiv.symm_apply_apply])
                | some q =>
                  rw [hv] at hch; have := eqvK.injective ((Option.some.inj hch).trans (by rw [hCeq, hliff_int u.1 u.2]))
                  cases this
          obtain ⟨hp1, h1eq⟩ := hch_ph c1 hc1
          obtain ⟨hp2, h2eq⟩ := hch_ph c2 hc2
          have hne_ph : toPHNode c1 ≠ toPHNode c2 := fun he => hne (by rw [h1eq, h2eq, he])
          have ha1' : PH.isAnc (toPHNode c1) (PH.partLeaf (PH.partOf (oldState (D'.src i)))) := by
            rw [← htoPH_leaf]; exact htoPH_anc c1 _ ha1
          have ha2' : PH.isAnc (toPHNode c2) (PH.partLeaf (PH.partOf (oldState (D'.dst i)))) := by
            rw [← htoPH_leaf]; exact htoPH_anc c2 _ ha2
          have hht : heightK C = PH.height u.1 := by simp [heightK, hC]
          rw [hht] at hlt
          have hsp := (hallArcs_spec _ (List.getElem_mem i.isLt)).2.2
          rcases hsp with ⟨p, hp, e, hsrc, hdst, _⟩ | ⟨e, _, hsrc, hdst, hlen⟩
          · exfalso
            have hp_eq : PH.partOf (oldState (D'.src i)) = PH.partOf (oldState (D'.dst i)) := by
              change PH.partOf (oldState (allArcs[i.1]'i.isLt).1) = PH.partOf (oldState (allArcs[i.1]'i.isLt).2.1)
              rw [hsrc, hdst, holdState_inAtom, holdState_inAtom,
                ((PH.atomEquiv p hp).symm _).2, ((PH.atomEquiv p hp).symm _).2]
            rw [hp_eq] at ha1'
            -- Both `toPHNode c1` and `toPHNode c2` are children of `u.1` and ancestors of the SAME `partLeaf`: impossible!
            have hd1 := PH.depth_child _ _ hp1
            have hd2 := PH.depth_child _ _ hp2
            -- Build a tiny `ParentAnc` proof on `PH`:
            have hpa : ∀ a w : Fin PH.K, PH.isAnc a w → ParentAnc PH.parent a w := by
              intro a w h
              have hgen : ∀ d (v : Fin PH.K), PH.depth v = d → PH.isAnc a v → ParentAnc PH.parent a v := by
                intro d; induction d with
                | zero =>
                  intro v hv hav; cases hpv : PH.parent v with
                  | none => rw [PH.isAnc_root v a hpv hav]; exact Relation.ReflTransGen.refl
                  | some q => have := PH.depth_child v q hpv; omega
                | succ d ih =>
                  intro v hv hav; cases hpv : PH.parent v with
                  | none => have := PH.depth_root v hpv; omega
                  | some q =>
                    rcases (PH.isAnc_parent v q hpv a).mp hav with rfl | haq
                    · exact Relation.ReflTransGen.refl
                    · exact Relation.ReflTransGen.tail (ih q (by have := PH.depth_child v q hpv; omega) haq) hpv
              exact hgen _ w rfl h
            have huniq : ∀ (a b w : Fin PH.K), ParentAnc PH.parent a w → ParentAnc PH.parent b w →
                PH.depth a = PH.depth b → a = b := by
              intro a b w h1 h2 hdeq
              have hgen : ∀ k (x y z : Fin PH.K), ParentAnc PH.parent x z → ParentAnc PH.parent y z →
                  PH.depth x = PH.depth y → PH.depth z - PH.depth x = k → x = y := by
                intro k; induction k with
                | zero =>
                  intro x y z hx hy hxy hk
                  have hdx : PH.depth x ≤ PH.depth z := by
                    clear hy hxy hk; induction hx with
                    | refl => exact le_refl _
                    | @tail r s _ hrs ih => have := PH.depth_child s r hrs; omega
                  have hxeq : x = z := by
                    cases hx with
                    | refl => rfl
                    | @tail r _ hxr hrz =>
                      have : PH.depth x ≤ PH.depth r := by
                        clear hrz hdx hy hxy hk; induction hxr with
                        | refl => exact le_refl _
                        | @tail p q _ hpq ih => have := PH.depth_child q p hpq; omega
                      have := PH.depth_child z r hrz; omega
                  have hyeq : y = z := by
                    cases hy with
                    | refl => rfl
                    | @tail r _ hyr hrz =>
                      have : PH.depth y ≤ PH.depth r := by
                        clear hrz hdx hx hxy hk hxeq; induction hyr with
                        | refl => exact le_refl _
                        | @tail p q _ hpq ih => have := PH.depth_child q p hpq; omega
                      have := PH.depth_child z r hrz; omega
                  exact hxeq.trans hyeq.symm
                | succ k ih =>
                  intro x y z hx hy hxy hk
                  cases hx with
                  | refl => omega
                  | @tail r1 _ hxr1 hr1z =>
                    cases hy with
                    | refl => omega
                    | @tail r2 _ hyr2 hr2z =>
                      rw [hr1z] at hr2z; cases hr2z
                      have := PH.depth_child z r1 hr1z
                      exact ih x y r1 hxr1 hyr2 hxy (by omega)
              exact hgen _ a b w h1 h2 hdeq rfl
            exact hne_ph (huniq _ _ _ (hpa _ _ ha1') (hpa _ _ ha2') (by omega))
          · change oldState (D'.src i) = D.src e at hsrc
            have hdst' : oldState (D'.dst i) = D.dst e := by
              change oldState (allArcs[i.1]'i.isLt).2.1 = D.dst e; rw [hdst, holdState_nativeCopy]
            rw [hsrc] at ha1'; rw [hdst'] at ha2'
            have hlt' : D.len e < PH.height u.1 := by
              change (allArcs[i.1]'i.isLt).2.2 < PH.height u.1 at hlt; rwa [hlen] at hlt
            have hcr := PH.light_acyclic u.1 (toPHNode c1) (toPHNode c2) e u.2 hp1 hp2 hne_ph ha1' ha2' hlt'
            simpa [childRankK, hC] using hcr
        | inr r =>
          cases r with
          | inl _ => simp [isIntK, hC] at hInt
          | inr pv =>
            rcases pv with ⟨ap, v⟩
            have hv_int : (cap ap.1 ap.2).H.isInternal v = true := by simpa [isIntK, hC] using hInt
            have hCeq : C = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) :=
              eqvK.symm.injective (by simp [fromK, toK, hC])
            have hch_cap : ∀ ch : Fin K', parentK ch = some C →
                ∃ q : Fin (cap ap.1 ap.2).H.K, ch = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) ∧
                  (cap ap.1 ap.2).H.parent q = some v := by
              intro ch hch; dsimp only [parentK] at hch
              cases hfc : fromK ch with
              | inl u =>
                rw [hfc] at hch; cases hp : PH.parent u.1 with
                | none => simp [hp] at hch
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hch
                  rw [hliff_int p (hparent_isInt u.1 p hp)] at hch
                  cases eqvK.injective (hch.trans hCeq)
              | inr r2 =>
                cases r2 with
                | inl sp =>
                  rw [hfc] at hch; cases hp : PH.parent (PH.partLeaf sp.1) with
                  | none => simp [hp] at hch
                  | some p =>
                    simp only [hp, Option.map_some, Option.some.injEq] at hch
                    rw [hliff_int p (hparent_isInt _ p hp)] at hch
                    cases eqvK.injective (hch.trans hCeq)
                | inr pq =>
                  rcases pq with ⟨ap2, q⟩
                  rw [hfc] at hch; dsimp only at hch
                  cases hq : (cap ap2.1 ap2.2).H.parent q with
                  | none =>
                    rw [hq] at hch; cases hp : PH.parent (PH.partLeaf ap2.1) with
                    | none => simp [hp] at hch
                    | some p =>
                      simp only [hp, Option.map_some, Option.some.injEq] at hch
                      rw [hliff_int p (hparent_isInt _ p hp)] at hch
                      cases eqvK.injective (hch.trans hCeq)
                  | some qpar =>
                    rw [hq] at hch
                    have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective ((Option.some.inj hch).trans hCeq)))
                    have hap : ap2 = ap := congrArg Sigma.fst h2
                    subst hap
                    have hqv : qpar = v := eq_of_heq (Sigma.mk.inj h2).2
                    subst hqv
                    exact ⟨q, eqvK.symm.injective (by simp [fromK, toK, hfc]), hq⟩
            obtain ⟨q1, hq1_eq, hq1_p⟩ := hch_cap c1 hc1
            obtain ⟨q2, hq2_eq, hq2_p⟩ := hch_cap c2 hc2
            have hq12_ne : q1 ≠ q2 := fun he => hne (by rw [hq1_eq, hq2_eq, he])
            obtain ⟨l1, hl1_eq, hq1_anc⟩ := hatom_anc_implies ap q1 (leafK (D'.src i)) (hq1_eq ▸ ha1)
            obtain ⟨l2, hl2_eq, hq2_anc⟩ := hatom_anc_implies ap q2 (leafK (D'.dst i)) (hq2_eq ▸ ha2)
            have hht : heightK C = (cap ap.1 ap.2).H.height v := by simp [heightK, hC]
            rw [hht] at hlt
            have hsp := (hallArcs_spec _ (List.getElem_mem i.isLt)).2.2
            rcases hsp with ⟨p, hp, e, hsrc, hdst, hlen⟩ | ⟨e, hout, hsrc, hdst, _⟩
            · have hsrc' : D'.src i = inAtomState p hp ((cap p hp).D.src e) := hsrc
              have hdst' : D'.dst i = inAtomState p hp ((cap p hp).D.dst e) := hdst
              rw [hsrc', hleaf_inAtom] at hl1_eq
              rw [hdst', hleaf_inAtom] at hl2_eq
              have h1 := Sum.inr.inj (Sum.inr.inj (eqvK.injective hl1_eq))
              have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective hl2_eq))
              have hap : (⟨p, hp⟩ : AtomPart) = ap := congrArg Sigma.fst h1
              subst hap
              have hl1' : (cap p hp).H.leaf ((cap p hp).D.src e) = l1 := eq_of_heq (Sigma.mk.inj h1).2
              have hl2' : (cap p hp).H.leaf ((cap p hp).D.dst e) = l2 := eq_of_heq (Sigma.mk.inj h2).2
              rw [← hl1'] at hq1_anc; rw [← hl2'] at hq2_anc
              have hlt' : (cap p hp).D.len e < (cap p hp).H.height v := by
                change (allArcs[i.1]'i.isLt).2.2 < _ at hlt; rwa [hlen] at hlt
              have hcr := (cap p hp).H.light_acyclic v q1 q2 e hv_int hq1_p hq2_p hq12_ne hq1_anc hq2_anc hlt'
              simpa [childRankK, hC, hq1_eq, hq2_eq, fromK, toK] using hcr
            · exfalso
              -- Both endpoints of `i` are in atom `ap.1`, contradicting `isOutsideArc e = true`!
              have hp1 : PH.partOf (D.src e) = ap.1 := by
                rw [← hsrc]
                have h1 : toPHNode (leafK (D'.src i)) = PH.partLeaf (PH.partOf (oldState (D'.src i))) := htoPH_leaf _
                rw [hl1_eq] at h1; simp only [toPHNode, fromK, toK, Equiv.symm_apply_apply] at h1
                exact (PH.partLeaf_inj h1).symm
              have hp2 : PH.partOf (D.dst e) = ap.1 := by
                have hdst' : oldState (D'.dst i) = D.dst e := by
                  change oldState (allArcs[i.1]'i.isLt).2.1 = D.dst e; rw [hdst, holdState_nativeCopy]
                rw [← hdst']
                have h1 : toPHNode (leafK (D'.dst i)) = PH.partLeaf (PH.partOf (oldState (D'.dst i))) := htoPH_leaf _
                rw [hl2_eq] at h1; simp only [toPHNode, fromK, toK, Equiv.symm_apply_apply] at h1
                exact (PH.partLeaf_inj h1).symm
              simp [isOutsideArc, hp1, hp2, ap.2] at hout
      children_connected := fun C hInt c1 c2 hc1 hc2 => by
        cases hC : fromK C with
        | inl u =>
          have hCeq : C = liftPHNode u.1 := by
            rw [hliff_int u.1 u.2]; exact eqvK.symm.injective (by simp [fromK, toK, hC])
          have hch_ph : ∀ ch : Fin K', parentK ch = some C →
              PH.parent (toPHNode ch) = some u.1 ∧ ch = liftPHNode (toPHNode ch) := by
            intro ch hch; dsimp only [parentK] at hch
            cases hfc : fromK ch with
            | inl v =>
              rw [hfc] at hch; cases hp : PH.parent v.1 with
              | none => simp [hp] at hch
              | some p =>
                simp only [hp, Option.map_some, Option.some.injEq] at hch
                have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                simp only [toPHNode, hfc]; rw [hliff_int v.1 v.2]
                exact eqvK.symm.injective (by simp [fromK, toK, hfc])
            | inr r =>
              cases r with
              | inl sp =>
                rw [hfc] at hch; cases hp : PH.parent (PH.partLeaf sp.1) with
                | none => simp [hp] at hch
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hch
                  have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                  refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                  simp only [toPHNode, hfc]; rw [hliff_part sp.1, dif_neg (by rw [sp.2]; decide)]
                  exact eqvK.symm.injective (by simp [fromK, toK, hfc])
              | inr pv =>
                rcases pv with ⟨ap, v⟩
                rw [hfc] at hch; dsimp only at hch
                cases hv : (cap ap.1 ap.2).H.parent v with
                | none =>
                  rw [hv] at hch; cases hp : PH.parent (PH.partLeaf ap.1) with
                  | none => simp [hp] at hch
                  | some p =>
                    simp only [hp, Option.map_some, Option.some.injEq] at hch
                    have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                    have hvr := hcap_root_eq ap.1 ap.2 v hv
                    refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                    simp only [toPHNode, hfc]; rw [hliff_part ap.1, dif_pos ap.2, ← hvr]
                    exact eqvK.symm.injective (by dsimp only [fromK, toK] at hfc ⊢; rw [hfc, Equiv.symm_apply_apply])
                | some q =>
                  rw [hv] at hch; have := eqvK.injective ((Option.some.inj hch).trans (by rw [hCeq, hliff_int u.1 u.2]))
                  cases this
          obtain ⟨hp1, h1eq⟩ := hch_ph c1 hc1
          obtain ⟨hp2, h2eq⟩ := hch_ph c2 hc2
          have hconn := PH.children_connected u.1 u.2 (toPHNode c1) (toPHNode c2) hp1 hp2
          have hht : heightK C = PH.height u.1 := by simp [heightK, hC]
          have hgen : ∀ a b : Fin PH.K,
              Relation.ReflTransGen
                (fun a b : Fin PH.K =>
                  PH.parent a = some u.1 ∧ PH.parent b = some u.1 ∧
                  ∃ lk ∈ PH.links, lk.weight ≤ PH.c0 * PH.height u.1 ∧
                    ((PH.isAnc a (PH.partLeaf (PH.partOf lk.x)) ∧ PH.isAnc b (PH.partLeaf (PH.partOf lk.y))) ∨
                     (PH.isAnc b (PH.partLeaf (PH.partOf lk.x)) ∧ PH.isAnc a (PH.partLeaf (PH.partOf lk.y))))) a b →
              Relation.ReflTransGen
                (fun a b : Fin K' =>
                  parentK a = some C ∧ parentK b = some C ∧
                  ∃ lk ∈ allLinksK, lk.weight ≤ PH.c0 * heightK C ∧
                    ((isAncK a (leafK lk.x) ∧ isAncK b (leafK lk.y)) ∨
                     (isAncK b (leafK lk.x) ∧ isAncK a (leafK lk.y))))
                (liftPHNode a) (liftPHNode b) := by
            intro a b h
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | @tail a b _ hab ih =>
              obtain ⟨ha_p, hb_p, lk, hlk_mem, hlk_w, hor⟩ := hab
              refine Relation.ReflTransGen.tail ih ⟨?_, ?_, liftPHLink lk,
                List.mem_append_left _ (List.mem_map.mpr ⟨lk, hlk_mem, rfl⟩), ?_, ?_⟩
              · rw [hparent_lift, ha_p]; simp only [Option.map_some, hCeq]
              · rw [hparent_lift, hb_p]; simp only [Option.map_some, hCeq]
              · rw [hht]; exact hlk_w
              · have hlift_anc : ∀ (c : Fin PH.K) (x : Fin D.N),
                    PH.isAnc c (PH.partLeaf (PH.partOf x)) → isAncK (liftPHNode c) (leafK (nativeCopy x)) := by
                  intro c x hanc
                  have h1 := hPH_anc_to_K c _ hanc
                  have h2 := hlift_part_anc_leaf (nativeCopy x)
                  rw [holdState_nativeCopy x] at h2
                  exact Relation.ReflTransGen.trans h1 h2
                rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨hlift_anc a lk.x h1, hlift_anc b lk.y h2⟩
                · exact Or.inr ⟨hlift_anc b lk.x h1, hlift_anc a lk.y h2⟩
          rw [h1eq, h2eq]
          exact hgen _ _ hconn
        | inr r =>
          cases r with
          | inl _ => simp [isIntK, hC] at hInt
          | inr pv =>
            rcases pv with ⟨ap, v⟩
            have hv_int : (cap ap.1 ap.2).H.isInternal v = true := by simpa [isIntK, hC] using hInt
            have hCeq : C = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) :=
              eqvK.symm.injective (by simp [fromK, toK, hC])
            have hch_cap : ∀ ch : Fin K', parentK ch = some C →
                ∃ q : Fin (cap ap.1 ap.2).H.K, ch = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) ∧
                  (cap ap.1 ap.2).H.parent q = some v := by
              intro ch hch; dsimp only [parentK] at hch
              cases hfc : fromK ch with
              | inl u =>
                rw [hfc] at hch; cases hp : PH.parent u.1 with
                | none => simp [hp] at hch
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hch
                  rw [hliff_int p (hparent_isInt u.1 p hp)] at hch
                  cases eqvK.injective (hch.trans hCeq)
              | inr r2 =>
                cases r2 with
                | inl sp =>
                  rw [hfc] at hch; cases hp : PH.parent (PH.partLeaf sp.1) with
                  | none => simp [hp] at hch
                  | some p =>
                    simp only [hp, Option.map_some, Option.some.injEq] at hch
                    rw [hliff_int p (hparent_isInt _ p hp)] at hch
                    cases eqvK.injective (hch.trans hCeq)
                | inr pq =>
                  rcases pq with ⟨ap2, q⟩
                  rw [hfc] at hch; dsimp only at hch
                  cases hq : (cap ap2.1 ap2.2).H.parent q with
                  | none =>
                    rw [hq] at hch; cases hp : PH.parent (PH.partLeaf ap2.1) with
                    | none => simp [hp] at hch
                    | some p =>
                      simp only [hp, Option.map_some, Option.some.injEq] at hch
                      rw [hliff_int p (hparent_isInt _ p hp)] at hch
                      cases eqvK.injective (hch.trans hCeq)
                  | some qpar =>
                    rw [hq] at hch
                    have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective ((Option.some.inj hch).trans hCeq)))
                    have hap : ap2 = ap := congrArg Sigma.fst h2
                    subst hap
                    have hqv : qpar = v := eq_of_heq (Sigma.mk.inj h2).2
                    subst hqv
                    exact ⟨q, eqvK.symm.injective (by simp [fromK, toK, hfc]), hq⟩
            obtain ⟨q1, hq1_eq, hq1_p⟩ := hch_cap c1 hc1
            obtain ⟨q2, hq2_eq, hq2_p⟩ := hch_cap c2 hc2
            have hconn := (cap ap.1 ap.2).H.children_connected v hv_int q1 q2 hq1_p hq2_p
            have hht : heightK C = (cap ap.1 ap.2).H.height v := by simp [heightK, hC]
            rw [hq1_eq, hq2_eq]
            clear hc1 hc2 hq1_eq hq2_eq hq1_p hq2_p
            induction hconn with
            | refl => exact Relation.ReflTransGen.refl
            | @tail a b _ hab ih =>
              obtain ⟨ha_p, hb_p, lk, hlk_mem, hlk_w, hor⟩ := hab
              refine Relation.ReflTransGen.tail ih ⟨?_, ?_, liftAtomLink ap lk,
                List.mem_append_right _ (List.mem_flatMap.mpr ⟨ap.1, List.mem_finRange ap.1,
                  by rw [dif_pos ap.2]; exact List.mem_map.mpr ⟨lk, hlk_mem, rfl⟩⟩), ?_, ?_⟩
              · dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]; dsimp only; rw [ha_p]; dsimp only; rw [hCeq]
              · dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hb_p]; dsimp only; rw [hCeq]
              · rw [hht]
                have hpos := (cap ap.1 ap.2).H.height_pos v hv_int
                rw [(cap ap.1 ap.2).c0_eq] at hlk_w
                exact hlk_w.trans (mul_le_mul_of_nonneg_right PH.c0_ge_two (le_of_lt hpos))
              · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left
                  change isAncK _ (leafK (inAtomState ap.1 ap.2 lk.x)) ∧ isAncK _ (leafK (inAtomState ap.1 ap.2 lk.y))
                  rw [hleaf_inAtom, hleaf_inAtom]
                  exact ⟨hcap_anc_to_K ap a _ h1, hcap_anc_to_K ap b _ h2⟩
                · right
                  change isAncK _ (leafK (inAtomState ap.1 ap.2 lk.x)) ∧ isAncK _ (leafK (inAtomState ap.1 ap.2 lk.y))
                  rw [hleaf_inAtom, hleaf_inAtom]
                  exact ⟨hcap_anc_to_K ap b _ h1, hcap_anc_to_K ap a _ h2⟩ }
  -- 4. **Lemma 5.14 (`lem:splice`)**: tight walk splicing through any number of atoms!
  have hlift_atom_walk : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true)
      {a b : Fin (cap p hp).D.N} (q : (cap p hp).D.Walk a b),
      ∃ q' : D'.Walk (inAtomState p hp a) (inAtomState p hp b), q'.len = q.len := by
    intro p hp a b q
    induction q with
    | nil _ => exact ⟨.nil _, rfl⟩
    | @cons x y z e hs hd rest ih =>
      obtain ⟨q', hq'⟩ := ih
      have hmem : (inAtomState p hp x, inAtomState p hp y, (cap p hp).D.len e) ∈ allArcs := by
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩)
        rw [dif_pos hp]
        exact List.mem_map.mpr ⟨e, List.mem_finRange e, by rw [hs, hd]⟩
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      let e' : Fin D'.M := ⟨idx, hidx⟩
      have hsrc' : D'.src e' = inAtomState p hp x := by change (allArcs[idx]'hidx).1 = _; rw [heq]
      have hdst' : D'.dst e' = inAtomState p hp y := by change (allArcs[idx]'hidx).2.1 = _; rw [heq]
      have hlen' : D'.len e' = (cap p hp).D.len e := by change (allArcs[idx]'hidx).2.2 = _; rw [heq]
      exact ⟨.cons e' hsrc' hdst' q', by simp only [StateGraph.Walk.len, hlen', hq']⟩
  have hlift_out_arc : ∀ (e : Fin D.M) (hout : isOutsideArc e = true) (x' : Fin D'.N)
      (hx' : oldState x' = D.src e),
      ∃ e' : Fin D'.M, D'.src e' = x' ∧ D'.dst e' = nativeCopy (D.dst e) ∧ D'.len e' = D.len e := by
    intro e hout x' hx'
    have hmem : (x', nativeCopy (D.dst e), D.len e) ∈ allArcs := by
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, ?_⟩)
      rw [if_pos hout]
      exact List.mem_map.mpr ⟨x', List.mem_filter.mpr ⟨List.mem_finRange x', decide_eq_true hx'⟩, rfl⟩
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, hidx⟩, ?_, ?_, ?_⟩
    · change (allArcs[idx]'hidx).1 = _; rw [heq]
    · change (allArcs[idx]'hidx).2.1 = _; rw [heq]
    · change (allArcs[idx]'hidx).2.2 = _; rw [heq]
  have hinternal_dist_le : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true)
      {a b : Fin D.N} (w : D.Walk a b) (ha : PH.partOf a = p) (hb : PH.partOf b = p),
      StateWalkAllArcs (fun e => PH.partOf (D.src e) = p ∧ PH.partOf (D.dst e) = p) w →
      (PH.atom p hp).graph.toMultigraph.dist (PH.atomEquiv p hp ⟨a, ha⟩) (PH.atomEquiv p hp ⟨b, hb⟩) ≤
        (w.len : WithTop ℝ) := by
    intro p hp a b w
    induction w with
    | nil a =>
      intro ha hb _
      have heq : (⟨a, ha⟩ : { x : Fin D.N // PH.partOf x = p }) = ⟨a, hb⟩ := rfl
      rw [heq]; simp only [StateGraph.Walk.len]; rw [(PH.atom p hp).graph.toMultigraph.dist_self]
    | @cons x y z e hs hd rest ih =>
      intro hx hz ⟨⟨hse, hde⟩, hrest⟩
      have hy : PH.partOf y = p := hd ▸ hde
      simp only [StateGraph.Walk.len, WithTop.coe_add]
      have h1 : (PH.atom p hp).graph.toMultigraph.dist
          (PH.atomEquiv p hp ⟨x, hx⟩) (PH.atomEquiv p hp ⟨y, hy⟩) ≤ (D.len e : WithTop ℝ) := by
        have hstep := PH.atom_internal_arc_ge p hp e hse hde
        have hxs : (⟨D.src e, hse⟩ : { v : Fin D.N // PH.partOf v = p }) = ⟨x, hx⟩ := Subtype.ext hs
        have hyd : (⟨D.dst e, hde⟩ : { v : Fin D.N // PH.partOf v = p }) = ⟨y, hy⟩ := Subtype.ext hd
        rwa [hxs, hyd] at hstep
      exact ((PH.atom p hp).graph.toMultigraph.dist_triangle _ _ _).trans (add_le_add h1 (ih hy hz hrest))
  have hsplice_walk : ∀ (sources : List (Fin phys.n × ℝ)) {x0 y : Fin D.N} {d0 : ℝ}
      (w : D.Walk x0 y),
      (d0 : WithTop ℝ) = targetDist phys sources (D.proj x0) →
      ((d0 + w.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) →
      ∃ y' : Fin D'.N, oldState y' = y ∧ ∃ w' : D'.Walk (nativeCopy x0) y', w'.len = w.len := by
    intro sources
    have hgen : ∀ (m : ℕ) {x0 y : Fin D.N} {d0 : ℝ} (w : D.Walk x0 y),
        w.edges ≤ m →
        (d0 : WithTop ℝ) = targetDist phys sources (D.proj x0) →
        ((d0 + w.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) →
        ∃ y' : Fin D'.N, oldState y' = y ∧ ∃ w' : D'.Walk (nativeCopy x0) y', w'.len = w.len := by
      intro m
      induction m with
      | zero =>
        intro x0 y d0 w hm _ _
        cases w with
        | nil _ => exact ⟨nativeCopy x0, holdState_nativeCopy x0, .nil _, rfl⟩
        | cons _ _ _ _ => simp [StateGraph.Walk.edges] at hm
      | succ m ih =>
        intro x0 y d0 w hm hx0 hy
        cases w with
        | nil _ => exact ⟨nativeCopy x0, holdState_nativeCopy x0, .nil _, rfl⟩
        | @cons _ b _ e hs hd rest =>
          set p := PH.partOf x0
          by_cases hp : PH.isAtom p = true
          · -- `x0` lies in replaceable atom `p`: split at maximal prefix inside `p`!
            obtain ⟨u, w_in, w_out, hu_p, hlen_sp, hed_sp, hall_in, htail⟩ :=
              splitWalkInPart PH.partOf p (StateGraph.Walk.cons e hs hd rest) rfl
            -- Prefix tightness at `u`:
            have hu_tight : ((d0 + w_in.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj u) := by
              apply prefix_tight_of_split sources w_in w_out hx0
              rwa [← hlen_sp]
            -- Internal piece `w_in` from `x0` to `u` must have length = internal distance in `atom p hp`!
            let sH := PH.atomEquiv p hp ⟨x0, rfl⟩
            let tH := PH.atomEquiv p hp ⟨u, hu_p⟩
            have hdist_le : (PH.atom p hp).graph.toMultigraph.dist sH tH ≤ (w_in.len : WithTop ℝ) :=
              hinternal_dist_le p hp w_in rfl hu_p hall_in
            obtain ⟨dg, hdg, _, ⟨g, hglen⟩, hg_geo⟩ :=
              (PH.atom p hp).graph.toMultigraph.dist_eq_coe_of_reachable ((PH.atom p hp).graph.connected sH tH)
            have hglen_le : g.len ≤ w_in.len := by
              rw [hdg, ← hglen] at hdist_le; exact WithTop.coe_le_coe.mp hdist_le
            have hw_in_le : w_in.len ≤ g.len := by
              have hphys_g : phys.dist (D.proj x0) (D.proj u) ≤ (g.len : WithTop ℝ) := by
                have h1 := PH.atom_proj_eq p hp ⟨x0, rfl⟩
                have h2 := PH.atom_proj_eq p hp ⟨u, hu_p⟩
                rw [h1, h2]; exact (PH.atom p hp).walk_phys_dist_le g
              have htri := targetDist_le_add_dist phys sources (D.proj x0) (D.proj u)
              have hle : targetDist phys sources (D.proj u) ≤ (d0 : WithTop ℝ) + (g.len : WithTop ℝ) :=
                htri.trans (add_le_add (le_of_eq hx0.symm) hphys_g)
              rw [← hu_tight, ← WithTop.coe_add] at hle
              linarith [WithTop.coe_le_coe.mp hle]
            have hglen_eq : g.len = w_in.len := le_antisymm hglen_le hw_in_le
            have hg_is_geo : ∀ q : (PH.atom p hp).graph.toMultigraph.Walk sH tH, g.len ≤ q.len := fun q => by
              have h1 := (PH.atom p hp).graph.toMultigraph.dist_le_walk q
              rw [hdg, ← hglen] at h1; exact WithTop.coe_le_coe.mp h1
            obtain ⟨u_loc, hu_loc_proj, q_loc, hq_loc_len⟩ := (cap p hp).geodesic_realized sH tH g hg_is_geo
            obtain ⟨w_in', hw_in'_len⟩ := hlift_atom_walk p hp q_loc
            have hnat_eq : nativeCopy x0 = inAtomState p hp ((cap p hp).nativeEntry sH) := by
              dsimp only [nativeCopy]; rw [dif_pos hp]
            have hu'_old : oldState (inAtomState p hp u_loc) = u := by
              rw [holdState_inAtom, hu_loc_proj, Equiv.symm_apply_apply]
            have hw_in'_len' : w_in'.len = w_in.len := hw_in'_len.trans (hq_loc_len.trans hglen_eq)
            have hcast_len : ∀ {a b c : Fin D'.N} (heq : a = b) (q : D'.Walk a c),
                (heq ▸ q : D'.Walk b c).len = q.len := by rintro _ _ _ rfl _; rfl
            rcases htail with ⟨hed0, rfl⟩ | ⟨v, e_ex, hs_ex, hd_ex, rest', hv_ne, hout_len, hrest'_ed⟩
            · -- Suffix is empty (`u = y`):
              have hw_out_len : w_out.len = 0 := by
                cases w_out with
                | nil _ => rfl
                | cons _ _ _ _ => simp [StateGraph.Walk.edges] at hed0
              refine ⟨inAtomState p hp u_loc, hu'_old, hnat_eq.symm ▸ w_in', ?_⟩
              rw [hcast_len hnat_eq.symm w_in', hw_in'_len', hlen_sp, hw_out_len, add_zero]
            · -- Suffix starts with exit arc `e_ex` from `u` to `v` (`PH.partOf v ≠ p`), then `rest'`:
              have hout_ex : isOutsideArc e_ex = true := by
                dsimp only [isOutsideArc]
                have hne : PH.partOf (D.src e_ex) ≠ PH.partOf (D.dst e_ex) := by
                  rw [hs_ex, hd_ex, hu_p]; exact Ne.symm hv_ne
                simp [hne]
              obtain ⟨e_ex', hs_ex', hd_ex', hlen_ex'⟩ := hlift_out_arc e_ex hout_ex (inAtomState p hp u_loc)
                (hu'_old.trans hs_ex.symm)
              have hv_tight : (((d0 + w_in.len) + D.len e_ex : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj v) := by
                have h1 : ((d0 + w_in.len + (D.len e_ex + rest'.len) : ℝ) : WithTop ℝ) =
                    targetDist phys sources (D.proj y) := by
                  rw [← hout_len, add_assoc, ← hlen_sp]; exact hy
                have h2 := prefix_tight_of_split sources (StateGraph.Walk.cons e_ex hs_ex hd_ex (.nil v)) rest' hu_tight
                  (by simpa [StateGraph.Walk.len] using h1)
                simpa [StateGraph.Walk.len] using h2
              have hy_rest : ((((d0 + w_in.len + D.len e_ex) + rest'.len : ℝ) : WithTop ℝ)) =
                  targetDist phys sources (D.proj y) := by
                have : (d0 + w_in.len + D.len e_ex) + rest'.len = d0 + (w_in.len + (D.len e_ex + rest'.len)) := by ring
                rw [this, ← hout_len, ← hlen_sp]; exact hy
              have hrest'_le : rest'.edges ≤ m := by
                have : (StateGraph.Walk.cons e hs hd rest).edges = rest.edges + 1 := rfl
                omega
              obtain ⟨y', hy'_old, w_rest', hw_rest'_len⟩ := ih rest' hrest'_le hv_tight hy_rest
              let w_all : D'.Walk (nativeCopy x0) y' :=
                (hnat_eq.symm ▸ w_in').append (.cons e_ex' hs_ex' (hd_ex'.trans (congrArg nativeCopy hd_ex)) w_rest')
              refine ⟨y', hy'_old, w_all, ?_⟩
              simp only [w_all, StateGraph.Walk.len_append, StateGraph.Walk.len, hcast_len hnat_eq.symm w_in',
                hw_in'_len', hlen_ex', hw_rest'_len]
              rw [← hout_len]; exact hlen_sp.symm
          · -- `x0` lies in a singleton part: first arc `e` is an outside arc!
            have hout_e : isOutsideArc e = true := by
              dsimp only [isOutsideArc]
              have hna : PH.isAtom (PH.partOf (D.src e)) = false := by rw [hs]; exact Bool.eq_false_iff.mpr hp
              simp [hna]
            obtain ⟨e', hs', hd', hlen'⟩ := hlift_out_arc e hout_e (nativeCopy x0)
              ((holdState_nativeCopy x0).trans hs.symm)
            have hb_tight : ((d0 + D.len e : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj b) := by
              have h2 := prefix_tight_of_split sources (.cons e hs hd (.nil b)) rest hx0
                (by simpa [StateGraph.Walk.len] using hy)
              simpa [StateGraph.Walk.len] using h2
            have hy_rest : (((d0 + D.len e) + rest.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) := by
              have : (d0 + D.len e) + rest.len = d0 + (D.len e + rest.len) := by ring
              rw [this]; exact hy
            have hrest_le : rest.edges ≤ m := by simp [StateGraph.Walk.edges] at hm; omega
            obtain ⟨y', hy'_old, w_rest', hw_rest'_len⟩ := ih rest hrest_le hb_tight hy_rest
            refine ⟨y', hy'_old, .cons e' hs' (hd'.trans (congrArg nativeCopy hd)) w_rest', ?_⟩
            simp only [StateGraph.Walk.len, hlen', hw_rest'_len]
    exact fun {x0 y d0} w hx hy => hgen w.edges w (le_refl _) hx hy
  exact
    { D' := D'
      N_le := hN'_le
      M_le := by
        change (intArcList ++ outArcList).length ≤ 12 * D.M + 2 * D.N
        rw [List.length_append]; omega
      H' := H'
      c0_eq := rfl
      isAnc_root := hisAnc_rootK
      oldState := oldState
      proj_eq := fun _ => rfl
      nativeCopy := nativeCopy
      oldState_nativeCopy := holdState_nativeCopy
      splice_tight_walk := hsplice_walk
      no_underestimates := fun q' => q'.phys_dist_le }

/-- Execute `constructLocal` + `capLocalHierarchy` across a list of atom parts, accumulating
their exact deterministic `Comp` cost. -/
private noncomputable def runAtomCapsAux {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) :
    List { p : Fin PH.numParts // PH.isAtom p = true } → Comp Unit
  | [] => Comp.pure ()
  | ap :: rest =>
    Comp.bind (constructLocal (PH.atom ap.1 ap.2).graph) fun res =>
      Comp.bind (capLocalHierarchy (PH.atom ap.1 ap.2) res) fun _ =>
        runAtomCapsAux PH rest

private theorem runAtomCapsAux_cost {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (l : List { p : Fin PH.numParts // PH.isAtom p = true }) :
    (runAtomCapsAux PH l).cost =
      (l.map fun ap =>
        let r := constructLocal (PH.atom ap.1 ap.2).graph
        r.cost + (capLocalHierarchy (PH.atom ap.1 ap.2) r.val).cost).sum := by
  induction l with
  | nil => simp [runAtomCapsAux]
  | cons ap rest ih =>
    simp only [runAtomCapsAux, Comp.bind_cost', List.map_cons, List.sum_cons, ih]
    omega

/-- **Lemma 5.15 (`lem:substitution`)**: Substitute the capped local hierarchy for every
replaceable atom in `PH : PartitionHierarchy D`. -/
noncomputable def substituteAtoms {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) : Comp (SubstitutedHierarchy PH) :=
  let atomParts : List { p : Fin PH.numParts // PH.isAtom p = true } :=
    (List.finRange PH.numParts).filterMap fun p =>
      if hp : PH.isAtom p = true then some ⟨p, hp⟩ else none
  Comp.bind (runAtomCapsAux PH atomParts) fun _ =>
    Comp.bind (Comp.emitN .arrayWrite (16 * D.M + 16 * D.N) ()) fun _ =>
      let cap : (p : Fin PH.numParts) → (hp : PH.isAtom p = true) → CappedAtomHierarchy (PH.atom p hp) :=
        fun p hp => (capLocalHierarchy (PH.atom p hp) (constructLocal (PH.atom p hp).graph).val).val
      Comp.pure (assembleSubstitution PH cap)

/-- Explicit absolute constant for Lemma 5.15 (`lem:substitution`). -/
def C_sub : ℝ := C_loc + 40

/-- **Lemma 5.15 (`lem:substitution`) cost bound**: If every replaceable atom has `< b` states
(`b ≥ 1`), then `substituteAtoms PH` runs in deterministic cost
`O(m + N * (1 + log₂ log₂ (b + 4)))` with explicit constant `C_sub`. -/
theorem substituteAtoms_cost_le {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) {b : ℕ} (_hb : 1 ≤ b)
    (hatom_lt : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true), (PH.atom p hp).graph.n < b) :
    ((substituteAtoms PH).cost : ℝ) ≤
      C_sub * ((D.M : ℝ) + (D.N : ℝ) * (1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4)))) := by
  classical
  set llb := 1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4))
  have hllb_ge2 : (2 : ℝ) ≤ llb := one_add_loglog_ge_two b
  have hll_mono : ∀ n : ℕ, n ≤ b →
      1 + Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ≤ llb := by
    intro n hn
    have hnR : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hn
    have hlog1 : Real.logb 2 ((n : ℝ) + 4) ≤ Real.logb 2 ((b : ℝ) + 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hpos1 : 0 < Real.logb 2 ((n : ℝ) + 4) := by
      have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) + 4 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      have hge2 : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
          _ ≤ Real.logb 2 ((n : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
      linarith
    have hlog2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos1 hlog1
    dsimp only [llb]; linarith
  let atomParts : List { p : Fin PH.numParts // PH.isAtom p = true } :=
    (List.finRange PH.numParts).filterMap fun p =>
      if hp : PH.isAtom p = true then some ⟨p, hp⟩ else none
  have hatom_cost_each : ∀ ap : { p : Fin PH.numParts // PH.isAtom p = true },
      (((constructLocal (PH.atom ap.1 ap.2).graph).cost +
        (capLocalHierarchy (PH.atom ap.1 ap.2) (constructLocal (PH.atom ap.1 ap.2).graph).val).cost : ℕ) : ℝ) ≤
      (C_loc + 12) * (((PH.atom ap.1 ap.2).graph.m : ℝ) + ((PH.atom ap.1 ap.2).graph.n : ℝ) * llb) := by
    intro ap
    have h1 := constructLocal_cost_le (PH.atom ap.1 ap.2).graph
    have h2 := capLocalHierarchy_cost_le (PH.atom ap.1 ap.2) (constructLocal (PH.atom ap.1 ap.2).graph).val
    have h3 := hll_mono (PH.atom ap.1 ap.2).graph.n (le_of_lt (hatom_lt ap.1 ap.2))
    have hn0 : (0 : ℝ) ≤ ((PH.atom ap.1 ap.2).graph.n : ℝ) := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ ((PH.atom ap.1 ap.2).graph.m : ℝ) := Nat.cast_nonneg _
    have hC0 : (0 : ℝ) ≤ C_loc := by unfold C_loc; norm_num
    have hmul : ((PH.atom ap.1 ap.2).graph.n : ℝ) *
        (1 + Real.logb 2 (Real.logb 2 (((PH.atom ap.1 ap.2).graph.n : ℝ) + 4))) ≤
        ((PH.atom ap.1 ap.2).graph.n : ℝ) * llb := mul_le_mul_of_nonneg_left h3 hn0
    push_cast
    nlinarith only [h1, h2, hmul, hn0, hm0, hC0, hllb_ge2]
  have hatomParts_nodup : atomParts.Nodup := by
    dsimp only [atomParts]
    refine List.Nodup.filterMap ?_ (List.nodup_finRange PH.numParts)
    intro a b c ha hb
    split_ifs at ha with hpa <;> cases ha
    split_ifs at hb with hpb <;> cases hb
    rfl
  have hsum_atoms : ((runAtomCapsAux PH atomParts).cost : ℝ) ≤
      (C_loc + 12) * ((D.M : ℝ) + (D.N : ℝ) * llb) := by
    rw [runAtomCapsAux_cost]
    have hsum_le : ∀ l : List { p : Fin PH.numParts // PH.isAtom p = true },
        ((l.map fun ap =>
          let r := constructLocal (PH.atom ap.1 ap.2).graph
          r.cost + (capLocalHierarchy (PH.atom ap.1 ap.2) r.val).cost).sum : ℝ) ≤
        (C_loc + 12) * (((l.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum : ℝ) +
          ((l.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum : ℝ) * llb) := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have hhd := hatom_cost_each hd
        push_cast at hhd
        linarith
    have h1 := hsum_le atomParts
    have hm_sum : (atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum ≤ D.M := by
      have htoF : (atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum =
          ∑ ap ∈ atomParts.toFinset, (PH.atom ap.1 ap.2).graph.m :=
        (List.sum_toFinset _ hatomParts_nodup).symm
      rw [htoF]
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans PH.atom_edges_sum_le
    have hn_sum : (atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum ≤ D.N := by
      have htoF : (atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum =
          ∑ ap ∈ atomParts.toFinset, (PH.atom ap.1 ap.2).graph.n :=
        (List.sum_toFinset _ hatomParts_nodup).symm
      rw [htoF]
      have hall_le : ∑ ap : { p : Fin PH.numParts // PH.isAtom p = true }, (PH.atom ap.1 ap.2).graph.n ≤ D.N := by
        have hcard_eq : ∀ ap : { p : Fin PH.numParts // PH.isAtom p = true },
            (PH.atom ap.1 ap.2).graph.n = (Finset.univ.filter fun x : Fin D.N => PH.partOf x = ap.1).card := by
          intro ap
          rw [← Fintype.card_fin (PH.atom ap.1 ap.2).graph.n,
            ← Fintype.card_congr (PH.atomEquiv ap.1 ap.2), Fintype.card_subtype]
        simp_rw [hcard_eq]
        calc ∑ ap : { p : Fin PH.numParts // PH.isAtom p = true },
                (Finset.univ.filter fun x : Fin D.N => PH.partOf x = ap.1).card
            = ∑ p ∈ Finset.univ.filter (fun p : Fin PH.numParts => PH.isAtom p = true),
                (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p).card := by
              refine Finset.sum_bij (fun ap _ => ap.1)
                (fun ap _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ap.2⟩)
                (fun a _ b _ h => Subtype.ext h)
                (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
          _ ≤ ∑ p : Fin PH.numParts, (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = D.N := by
              rw [← Finset.card_biUnion]
              · have : (Finset.univ : Finset (Fin PH.numParts)).biUnion
                  (fun p => Finset.univ.filter fun x : Fin D.N => PH.partOf x = p) = Finset.univ := by
                  ext x; simp
                rw [this, Finset.card_univ, Fintype.card_fin]
              · intro p _ q _ hpq; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx hy
                exact hpq ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hall_le
    have hm_sumR : ((atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum : ℝ) ≤ (D.M : ℝ) := by
      exact_mod_cast hm_sum
    have hn_sumR : ((atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum : ℝ) ≤ (D.N : ℝ) := by
      exact_mod_cast hn_sum
    have hCpos : (0 : ℝ) ≤ C_loc + 12 := by unfold C_loc; norm_num
    have h2 : ((atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum : ℝ) +
        ((atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum : ℝ) * llb ≤
        (D.M : ℝ) + (D.N : ℝ) * llb := by
      nlinarith only [hm_sumR, hn_sumR, hllb_ge2]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCpos)
  unfold substituteAtoms
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  have hM0 : (0 : ℝ) ≤ (D.M : ℝ) := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg _
  unfold C_sub
  push_cast
  nlinarith

end Substitution

end SSSP.Local

