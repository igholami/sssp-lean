import SSSP.Auxiliary.OwnerCoordinate
import SSSP.Auxiliary.Calendars
import SSSP.Auxiliary.Chronology
import SSSP.Local.LocalHierarchy
import SSSP.Local.Substitution
import SSSP.Evaluation.Normalization
import SSSP.Evaluation.ChildOrder
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Auxiliary Atom Local Hierarchies: ReplaceableAtom, Capping, Normalization, and Ordering (Section 7.4)

Formalizes the per-atom local representation setup of Section 7.4:
1. For each non-root auxiliary atom `r ∈ atomReps D cert` (`Y = atomOf D cert r`, width
   `q = qVal D cert r`):
   - Packages `atomSubgraph D cert r` as a `PosGraph` (`atomPosGraph`) and pairs it with
     `atomSpanningTree D cert r` (every edge `< 2 * q` by Lemma 7.5) into a
     `ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert r)` (`atomReplaceable`).
2. Proves link-count bounds for `constructLocal` (`H.links.length = D.M`) and `capLocalHierarchy`
   (`H.links.length ≤ D.N + n + res.H.links.length ≤ 8 * m + 7 * n`).
3. Runs the 4-stage pipeline per atom in `Comp`:
   `constructLocal` → `capLocalHierarchy` → `normalizeHierarchy` → `orderChildren`,
   bounding:
   - Total local states across all atoms: `∑_r D_r.N ≤ 4 * G.n`.
   - Total local arcs across all atoms: `∑_r D_r.M ≤ 8 * G.m + 2 * G.n`.
   - Total deterministic construction cost: `O(G.m + G.n * (1 + log₂ log₂(b + 4)))`.
-/

set_option autoImplicit false

namespace SSSP.Auxiliary

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation

/-! ## Section 1: Packaging Each Auxiliary Atom as a `PosGraph` and `ReplaceableAtom` -/

section AtomReplaceable

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Positive connected induced subgraph on auxiliary atom `Y = atomOf D cert r`. -/
noncomputable def atomPosGraph (r : Fin (auxGraph D cert).n) : PosGraph where
  toMultigraph := atomSubgraph D cert r
  n_pos := by
    change 1 ≤ (atomVertList D cert r).length
    rw [atomVertList_length]
    exact Finset.card_pos.mpr (atomOf_nonempty D cert r)
  w_pos := fun j => (auxGraph D cert).w_pos _
  connected := atomSubgraph_connected D cert r

/-- Projection from local atom vertices `Fin (atomPosGraph r).n` to `Fin (auxGraph D cert).n`. -/
noncomputable def atomVertProj (r : Fin (auxGraph D cert).n)
    (a : Fin (atomPosGraph D cert r).n) : Fin (auxGraph D cert).n :=
  (atomVertList D cert r)[a.val]'a.isLt

theorem atomVertProj_mem (r : Fin (auxGraph D cert).n)
    (a : Fin (atomPosGraph D cert r).n) :
    atomVertProj D cert r a ∈ atomOf D cert r :=
  (mem_atomVertList_iff D cert r _).mp (List.getElem_mem a.isLt)

theorem atomVertProj_inj (r : Fin (auxGraph D cert).n) :
    Function.Injective (atomVertProj D cert r) := by
  intro a₁ a₂ h
  exact Fin.ext ((List.Nodup.getElem_inj_iff (atomVertList_nodup D cert r)).mp h)

/-- Inverse embedding of any `x ∈ atomOf D cert r` into `Fin (atomPosGraph r).n`. -/
noncomputable def atomVertIdx (r : Fin (auxGraph D cert).n)
    (x : Fin (auxGraph D cert).n) (hx : x ∈ atomOf D cert r) :
    Fin (atomPosGraph D cert r).n :=
  ⟨(atomVertList D cert r).idxOf x,
    List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert r x).mpr hx)⟩

@[simp] theorem atomVertProj_atomVertIdx (r : Fin (auxGraph D cert).n)
    (x : Fin (auxGraph D cert).n) (hx : x ∈ atomOf D cert r) :
    atomVertProj D cert r (atomVertIdx D cert r x hx) = x :=
  List.getElem_idxOf _

@[simp] theorem atomVertIdx_atomVertProj (r : Fin (auxGraph D cert).n)
    (a : Fin (atomPosGraph D cert r).n) :
    atomVertIdx D cert r (atomVertProj D cert r a) (atomVertProj_mem D cert r a) = a :=
  atomVertProj_inj D cert r (atomVertProj_atomVertIdx D cert r _ _)

/-- **Definition 5.11 (`ReplaceableAtom`) for each non-root auxiliary atom `r`** (Section 7.4):
internal defining edges of `Y = atomOf r` form a connected positive-weight graph whose spanning
tree `atomSpanningTree r` has every edge strictly shorter than `2 * q_r`. -/
noncomputable def atomReplaceable (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
    (hr : r ≠ auxRoot D cert) :
    ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert r) where
  c_pos := qVal_pos D cert hr
  graph := atomPosGraph D cert r
  proj := atomVertProj D cert r
  edge_feasible := fun j => by
    set i := (atomEdgeListOf D cert r)[j.val]'j.isLt
    have hi_sp := (mem_atomEdgeListOf_iff D cert r i).mp (List.getElem_mem j.isLt)
    have hu_eq : atomVertProj D cert r ((atomPosGraph D cert r).u j) = (auxGraph D cert).u i := by
      unfold atomVertProj; exact List.getElem_idxOf _
    have hv_eq : atomVertProj D cert r ((atomPosGraph D cert r).v j) = (auxGraph D cert).v i := by
      unfold atomVertProj; exact List.getElem_idxOf _
    rw [hu_eq, hv_eq]
    let hwalk : (auxGraph D cert).toMultigraph.Walk ((auxGraph D cert).u i) ((auxGraph D cert).v i) :=
      .cons i (Or.inl ⟨rfl, rfl⟩) (.nil _)
    have hdist := (auxGraph D cert).toMultigraph.dist_le_walk hwalk
    have hlen : hwalk.len = (atomPosGraph D cert r).w j := by
      change (auxGraph D cert).w i + 0 = (auxGraph D cert).w i
      ring
    rwa [hlen] at hdist
  spanTree := atomSpanningTree D cert r
  spanTree_lt_two_c := (atom_properties D cert hmst hr).2.2.1

theorem atomPosGraph_n_eq (r : Fin (auxGraph D cert).n) :
    (atomPosGraph D cert r).n = (atomOf D cert r).card :=
  atomVertList_length D cert r

theorem atomPosGraph_n_lt_b (hmst : T.IsMST) {r : Fin (auxGraph D cert).n}
    (hr : r ≠ auxRoot D cert) :
    (atomPosGraph D cert r).n < b := by
  rw [atomPosGraph_n_eq]
  exact (atom_properties D cert hmst hr).2.1

theorem sum_atomPosGraph_n_le (hmst : T.IsMST) :
    (∑ r ∈ atomReps D cert, (atomPosGraph D cert r).n) ≤ G.n := by
  simp_rw [atomPosGraph_n_eq]
  exact sum_atom_card_le D cert hmst

theorem sum_atomPosGraph_m_le :
    (∑ r ∈ atomReps D cert, (atomPosGraph D cert r).m) ≤ G.m := by
  have hcard : ∀ r : Fin (auxGraph D cert).n,
      (atomPosGraph D cert r).m =
        (Finset.univ.filter fun i : Fin (auxGraph D cert).m =>
          i ∈ atomEdgeSet D cert ∧ (auxGraph D cert).u i ∈ atomOf D cert r ∧
          (auxGraph D cert).v i ∈ atomOf D cert r).card := by
    intro r
    change (atomEdgeListOf D cert r).length = _
    have hnd : (atomEdgeListOf D cert r).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp [mem_atomEdgeListOf_iff]
  simp_rw [hcard]
  have hdisj : Set.PairwiseDisjoint (atomReps D cert : Set (Fin (auxGraph D cert).n))
      (fun r => Finset.univ.filter fun i : Fin (auxGraph D cert).m =>
        i ∈ atomEdgeSet D cert ∧ (auxGraph D cert).u i ∈ atomOf D cert r ∧
        (auxGraph D cert).v i ∈ atomOf D cert r) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    have hu₁ := (Finset.mem_filter.mp hi₁).2.2.1
    have hu₂ := (Finset.mem_filter.mp hi₂).2.2.1
    exact Finset.disjoint_left.mp (atomOf_pairwiseDisjoint D cert hr₁ hr₂ hne) hu₁ hu₂
  rw [← Finset.card_biUnion hdisj]
  calc ((atomReps D cert).biUnion _).card
      ≤ (Finset.univ : Finset (Fin (auxGraph D cert).m)).card := Finset.card_le_univ _
    _ = (auxGraph D cert).m := Fintype.card_fin _
    _ ≤ G.m := auxMultigraph_m_le D cert

end AtomReplaceable

/-! ## Section 2: Link-Count Bounds for `constructLocal` and `capLocalHierarchy` -/

section LinkBounds

/-- Every hierarchy built by `buildLaminarHierarchyWithRoot` uses `allArcLinks D`, hence has
`links.length = D.M`. -/
theorem buildLaminarHierarchyWithRoot_links_length {phys : Multigraph} {D : StateGraph phys}
    {c0 : ℝ} (L : LaminarSpec D c0) :
    (buildLaminarHierarchyWithRoot L).val.links.length = D.M := by
  unfold buildLaminarHierarchyWithRoot
  simp [allArcLinks]

/-- The local hierarchy produced by `constructLocal G` has `H.links.length = D.M`. -/
theorem constructLocal_links_length (G : PosGraph) :
    (constructLocal G).val.H.links.length = (constructLocal G).val.D.M := by
  by_cases hN : 2 * (L G.n) ^ 4 < G.n
  · have heq : constructLocal G = constructLocalGeneral G hN := by
      unfold constructLocal; rw [dif_pos hN]
    rw [heq]
    unfold constructLocalGeneral
    simp only [Comp.bindWith_val, Comp.bind_val', Comp.emitN_val, Comp.pure_val]
    unfold generalLocalHierarchyWithRoot
    dsimp only
    exact buildLaminarHierarchyWithRoot_links_length _
  · have heq : constructLocal G = constructLocalSmall G := by
      unfold constructLocal; rw [dif_neg hN]
    rw [heq]
    unfold constructLocalSmall
    simp only [Comp.bindWith_val, Comp.bind_val', Comp.emitN_val, Comp.pure_val]
    unfold exactMSTHierarchyWithRoot
    dsimp only
    exact buildLaminarHierarchyWithRoot_links_length _

/-- `capLocalHierarchy atom res` appends `zeroLinks` (`res.D.N`) and `treeLinks`
(`atom.spanTree.edges.card ≤ atom.graph.n`) to `res.H.links`. -/
theorem capLocalHierarchy_links_length_le {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) (res : LocalHierarchyResult atom.graph) :
    (capLocalHierarchy atom res).val.H.links.length ≤
      res.D.N + atom.graph.n + res.H.links.length := by
  have htree_card : atom.spanTree.edges.card ≤ atom.graph.n := by
    have h1 := atom.spanTree.card_edges atom.graph.n_pos
    omega
  unfold capLocalHierarchy
  simp only [Comp.bind_val', Comp.pure_val]
  split_ifs
  · simp only [List.length_append, List.length_map, List.length_finRange, Finset.length_toList]
    change res.D.N + atom.spanTree.edges.card + res.H.links.length ≤ _
    omega
  · simp only [List.length_append, List.length_map, List.length_finRange, Finset.length_toList]
    change res.D.N + atom.spanTree.edges.card + res.H.links.length ≤ _
    omega

/-- Combined link-count bound for `capLocalHierarchy atom (constructLocal atom.graph).val`. -/
theorem capLocalHierarchy_constructLocal_links_le {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) :
    (capLocalHierarchy atom (constructLocal atom.graph).val).val.H.links.length ≤
      8 * atom.graph.m + 7 * atom.graph.n := by
  set res := (constructLocal atom.graph).val
  have h1 := capLocalHierarchy_links_length_le atom res
  have h2 : res.H.links.length = res.D.M := constructLocal_links_length atom.graph
  have hN := res.N_le
  have hM := res.M_le
  omega

end LinkBounds

/-! ## Section 3: Per-Atom Local Pipeline (`constructLocal` → `cap` → `normalize` → `orderChildren`) -/

section AtomPipeline

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Bundled local representation of one auxiliary atom `r ≠ auxRoot`:
the `CappedAtomHierarchy` and its `OrderedNormalizedHierarchy`. -/
structure AtomLocalBundle (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
    (hr : r ≠ auxRoot D cert) where
  cap : CappedAtomHierarchy (atomReplaceable D cert hmst r hr)
  onh : OrderedNormalizedHierarchy cap.D

/-- Execute the 4-stage local construction pipeline for a single non-root auxiliary atom `r`:
1. `constructLocal` (Algorithm 3, Lemma 5.10)
2. `capLocalHierarchy` (Lemma 5.13)
3. `normalizeHierarchy` (Lemma 4.3)
4. `orderChildren` (Lemmas 4.4–4.5) -/
noncomputable def buildAtomLocal (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
    (hr : r ≠ auxRoot D cert) : Comp (AtomLocalBundle D cert hmst r hr) :=
  Comp.bind (constructLocal (atomReplaceable D cert hmst r hr).graph) fun res =>
  Comp.bind (capLocalHierarchy (atomReplaceable D cert hmst r hr) res) fun cap =>
  Comp.bind (normalizeHierarchy cap.H cap.isAnc_root) fun nh =>
  Comp.bind (orderChildren nh) fun onh =>
    Comp.pure { cap := cap, onh := onh }

/-- Explicit constant for per-atom and global local hierarchy construction. -/
def C_atom_setup : ℝ := C_loc + 200000

theorem C_atom_setup_pos : 0 < C_atom_setup := by
  unfold C_atom_setup C_loc; norm_num

private theorem one_add_loglog_mono {n b : ℕ} (h : n ≤ b) :
    1 + Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ≤
      1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4)) := by
  have hnR : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  have hlog1 : Real.logb 2 ((n : ℝ) + 4) ≤ Real.logb 2 ((b : ℝ) + 4) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hpos1 : 0 < Real.logb 2 ((n : ℝ) + 4) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) + 4 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    have hge2 : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
        _ ≤ Real.logb 2 ((n : ℝ) + 4) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
    linarith
  have hlog2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos1 hlog1
  linarith

/-- Per-atom construction cost bound: `O(m_r + n_r * (1 + log₂ log₂(b + 4)))`. -/
theorem buildAtomLocal_cost_le (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
    (hr : r ≠ auxRoot D cert) :
    ((buildAtomLocal D cert hmst r hr).cost : ℝ) ≤
      C_atom_setup * (((atomPosGraph D cert r).m : ℝ) +
        ((atomPosGraph D cert r).n : ℝ) * (1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4)))) := by
  unfold buildAtomLocal
  simp only [Comp.bind_cost', Comp.pure_cost, add_zero]
  set atom := atomReplaceable D cert hmst r hr
  set res := (constructLocal atom.graph).val
  set cap := (capLocalHierarchy atom res).val
  set nh := (normalizeHierarchy cap.H cap.isAnc_root).val
  have hc1 := constructLocal_cost_le atom.graph
  have hc2 := capLocalHierarchy_cost_le atom res
  have hc3 := normalizeHierarchy_cost_le cap.H cap.isAnc_root
  have hc4 : ((orderChildren nh).cost : ℝ) ≤ 6000 * ((cap.D.M : ℝ) + (cap.D.N : ℝ)) := by
    exact_mod_cast orderChildren_cost_le nh
  have hN : (cap.D.N : ℝ) ≤ 4 * (atom.graph.n : ℝ) := by exact_mod_cast cap.N_le
  have hM : (cap.D.M : ℝ) ≤ 8 * (atom.graph.m : ℝ) + 2 * (atom.graph.n : ℝ) := by
    exact_mod_cast cap.M_le
  have hL : (cap.H.links.length : ℝ) ≤ 8 * (atom.graph.m : ℝ) + 7 * (atom.graph.n : ℝ) := by
    exact_mod_cast capLocalHierarchy_constructLocal_links_le atom
  have hc0 : cap.H.c0 = 2 := cap.c0_eq
  rw [hc0] at hc3
  have hn_lt_b : atom.graph.n < b := atomPosGraph_n_lt_b D cert hmst hr
  have hll_mono := one_add_loglog_mono (le_of_lt hn_lt_b)
  have hll_ge2 := one_add_loglog_ge_two b
  have hn_nn : (0 : ℝ) ≤ (atom.graph.n : ℝ) := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ (atom.graph.m : ℝ) := Nat.cast_nonneg _
  have hC_loc_nn : (0 : ℝ) ≤ C_loc := by unfold C_loc; norm_num
  have hmul : (atom.graph.n : ℝ) * (1 + Real.logb 2 (Real.logb 2 ((atom.graph.n : ℝ) + 4))) ≤
      (atom.graph.n : ℝ) * (1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4))) :=
    mul_le_mul_of_nonneg_left hll_mono hn_nn
  change (((constructLocal atom.graph).cost +
    ((capLocalHierarchy atom res).cost +
    ((normalizeHierarchy cap.H cap.isAnc_root).cost +
     (orderChildren nh).cost)) : ℕ) : ℝ) ≤
    C_atom_setup * ((atom.graph.m : ℝ) +
      (atom.graph.n : ℝ) * (1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4))))
  push_cast
  unfold C_atom_setup
  nlinarith only [hc1, hc2, hc3, hc4, hN, hM, hL, hmul, hll_ge2, hn_nn, hm_nn, hC_loc_nn]

/-- Duplicate-free list of all atom representatives paired with their non-root proofs. -/
noncomputable def atomRepList (hmst : T.IsMST) :
    List { r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert } :=
  (List.finRange (auxGraph D cert).n).filterMap fun r =>
    if hr : r ∈ atomReps D cert then
      some ⟨r, atomRep_ne_root D cert hmst hr⟩
    else none

theorem atomRepList_nodup (hmst : T.IsMST) : (atomRepList D cert hmst).Nodup := by
  unfold atomRepList
  refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
  intro a b c ha hb
  split_ifs at ha with ha' <;> cases ha
  split_ifs at hb with hb' <;> cases hb
  rfl

theorem mem_atomRepList_iff (hmst : T.IsMST)
    (p : { r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert }) :
    p ∈ atomRepList D cert hmst ↔ p.1 ∈ atomReps D cert := by
  unfold atomRepList
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, h⟩
    split_ifs at h with hr
    · cases h; exact hr
  · intro hp
    exact ⟨p.1, by simp [hp]⟩

/-- Run `buildAtomLocal` across a list of non-root atoms, accumulating exact `Comp` cost. -/
noncomputable def buildAtomLocalsList (hmst : T.IsMST) :
    List { r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert } → Comp Unit
  | [] => Comp.pure ()
  | p :: rest =>
    Comp.bind (buildAtomLocal D cert hmst p.1 p.2) fun _ =>
      buildAtomLocalsList hmst rest

theorem buildAtomLocalsList_cost (hmst : T.IsMST)
    (l : List { r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert }) :
    (buildAtomLocalsList D cert hmst l).cost =
      (l.map fun p => (buildAtomLocal D cert hmst p.1 p.2).cost).sum := by
  induction l with
  | nil => simp [buildAtomLocalsList]
  | cons p rest ih =>
    simp only [buildAtomLocalsList, Comp.bind_cost', List.map_cons, List.sum_cons, ih]

/-- Build local hierarchies for all auxiliary atoms in `Comp`. -/
noncomputable def buildAllAtomLocals (hmst : T.IsMST) : Comp Unit :=
  buildAtomLocalsList D cert hmst (atomRepList D cert hmst)

/-- **Global Local State & Arc Count Bounds** (Section 7.4):
Across all auxiliary atoms combined, total local states `≤ 4 * N` and total local arcs
`≤ 8 * m + 2 * N`. -/
theorem total_atom_local_sizes_le (hmst : T.IsMST) :
    (∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
        (buildAtomLocal D cert hmst r.1 (atomRep_ne_root D cert hmst r.2)).val.cap.D.N) ≤ 4 * G.n ∧
    (∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
        (buildAtomLocal D cert hmst r.1 (atomRep_ne_root D cert hmst r.2)).val.cap.D.M) ≤
      8 * G.m + 2 * G.n := by
  have hsum_n : (∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
      (atomPosGraph D cert r.1).n) ≤ G.n := by
    rw [Finset.sum_coe_sort (atomReps D cert) (fun r => (atomPosGraph D cert r).n)]
    exact sum_atomPosGraph_n_le D cert hmst
  have hsum_m : (∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
      (atomPosGraph D cert r.1).m) ≤ G.m := by
    rw [Finset.sum_coe_sort (atomReps D cert) (fun r => (atomPosGraph D cert r).m)]
    exact sum_atomPosGraph_m_le D cert
  constructor
  · calc (∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
            (buildAtomLocal D cert hmst r.1 (atomRep_ne_root D cert hmst r.2)).val.cap.D.N)
        ≤ ∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
            4 * (atomPosGraph D cert r.1).n :=
          Finset.sum_le_sum fun r _ =>
            (buildAtomLocal D cert hmst r.1 (atomRep_ne_root D cert hmst r.2)).val.cap.N_le
      _ = 4 * ∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
            (atomPosGraph D cert r.1).n := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * G.n := Nat.mul_le_mul_left 4 hsum_n
  · calc (∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
            (buildAtomLocal D cert hmst r.1 (atomRep_ne_root D cert hmst r.2)).val.cap.D.M)
        ≤ ∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
            (8 * (atomPosGraph D cert r.1).m + 2 * (atomPosGraph D cert r.1).n) :=
          Finset.sum_le_sum fun r _ =>
            (buildAtomLocal D cert hmst r.1 (atomRep_ne_root D cert hmst r.2)).val.cap.M_le
      _ = 8 * (∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
              (atomPosGraph D cert r.1).m) +
          2 * (∑ r : { r : Fin (auxGraph D cert).n // r ∈ atomReps D cert },
              (atomPosGraph D cert r.1).n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 8 * G.m + 2 * G.n := by omega

/-- **Global Atom Local Construction Cost Bound** (Section 7.4):
Building, capping, normalizing, and child-ordering all auxiliary atom hierarchies runs in
deterministic `O(m + N * (1 + log₂ log₂(b + 4)))` operations. -/
theorem buildAllAtomLocals_cost_le (hmst : T.IsMST) :
    ((buildAllAtomLocals D cert hmst).cost : ℝ) ≤
      C_atom_setup * ((G.m : ℝ) + (G.n : ℝ) * (1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4)))) := by
  unfold buildAllAtomLocals
  rw [buildAtomLocalsList_cost]
  set llb := 1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4))
  have hsum_list : ∀ l : List { r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert },
      (((l.map fun p => (buildAtomLocal D cert hmst p.1 p.2).cost).sum : ℕ) : ℝ) ≤
        C_atom_setup * ((((l.map fun p => (atomPosGraph D cert p.1).m).sum : ℕ) : ℝ) +
          (((l.map fun p => (atomPosGraph D cert p.1).n).sum : ℕ) : ℝ) * llb) := by
    intro l
    induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hp := buildAtomLocal_cost_le D cert hmst p.1 p.2
      linarith
  have h1 := hsum_list (atomRepList D cert hmst)
  have hm_sum : ((atomRepList D cert hmst).map fun p => (atomPosGraph D cert p.1).m).sum ≤ G.m := by
    rw [← List.sum_toFinset _ (atomRepList_nodup D cert hmst)]
    have hbij : (∑ p ∈ (atomRepList D cert hmst).toFinset, (atomPosGraph D cert p.1).m) =
        ∑ r ∈ atomReps D cert, (atomPosGraph D cert r).m := by
      refine Finset.sum_bij (fun p _ => p.1)
        (fun p hp => (mem_atomRepList_iff D cert hmst p).mp (List.mem_toFinset.mp hp))
        (fun a _ b _ h => Subtype.ext h)
        (fun r hr => ⟨⟨r, atomRep_ne_root D cert hmst hr⟩,
          List.mem_toFinset.mpr ((mem_atomRepList_iff D cert hmst ⟨r, _⟩).mpr hr), rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact sum_atomPosGraph_m_le D cert
  have hn_sum : ((atomRepList D cert hmst).map fun p => (atomPosGraph D cert p.1).n).sum ≤ G.n := by
    rw [← List.sum_toFinset _ (atomRepList_nodup D cert hmst)]
    have hbij : (∑ p ∈ (atomRepList D cert hmst).toFinset, (atomPosGraph D cert p.1).n) =
        ∑ r ∈ atomReps D cert, (atomPosGraph D cert r).n := by
      refine Finset.sum_bij (fun p _ => p.1)
        (fun p hp => (mem_atomRepList_iff D cert hmst p).mp (List.mem_toFinset.mp hp))
        (fun a _ b _ h => Subtype.ext h)
        (fun r hr => ⟨⟨r, atomRep_ne_root D cert hmst hr⟩,
          List.mem_toFinset.mpr ((mem_atomRepList_iff D cert hmst ⟨r, _⟩).mpr hr), rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact sum_atomPosGraph_n_le D cert hmst
  have hmR : ((((atomRepList D cert hmst).map fun p => (atomPosGraph D cert p.1).m).sum : ℕ) : ℝ) ≤ (G.m : ℝ) := by
    exact_mod_cast hm_sum
  have hnR : ((((atomRepList D cert hmst).map fun p => (atomPosGraph D cert p.1).n).sum : ℕ) : ℝ) ≤ (G.n : ℝ) := by
    exact_mod_cast hn_sum
  have hllb_pos : 0 ≤ llb := by linarith [one_add_loglog_ge_two b]
  have hC_pos : 0 ≤ C_atom_setup := le_of_lt C_atom_setup_pos
  exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) hC_pos)

end AtomPipeline

end SSSP.Auxiliary
