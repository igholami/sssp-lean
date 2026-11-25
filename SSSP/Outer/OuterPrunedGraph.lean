import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Primitives.SearchSelect
import SSSP.Local.OwnerDecomposition
import SSSP.Local.StateGraph
import SSSP.Local.ThresholdComponents
import SSSP.Routing.CriticalEdges
import SSSP.Auxiliary.OwnerCoordinate
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Outer Pruned Graph and Radial State Parameters (Section 8.1)

Formalizes the first two stages of Section 8.1 of the SSSP paper:
1. **Radial deletion (`outerPrunedGraph`)**: deletes radial edges with `w(e) > J(u) + J(v) + d(e)`,
   proving exact preservation of shortest-path distances `dist`, survival of every MST edge
   (including every owner-tree edge `T.edges \ D.cutEdges`), the surviving radial weight bound
   `w(e) ≤ 2 * (J(u) + J(v))`, and that no surviving radial edge connects two pivots.
2. **Outer radial state graph (`outerRadialParams` with `K = 16`, `logK = 4`) & peak exclusion**:
   proves the outer peak exclusion (`outer_nopeak`), radial-run splitting at a minimum-`J` vertex
   into `InwardOscBound` and `OutwardOscBound` (`outer_radial_split`), and exact geodesic
   realization from native inward states (`outer_ordinary_lift`).
-/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ## Section 1: Radial Deletion (`outerPrunedGraph`) -/

section RadialDeletion

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Nonnegativity of the owner coordinate `J`. -/
theorem J_nonneg (v : Fin G.n) : 0 ≤ J D cert v :=
  J_aux_nonneg D cert (auxProj D v)

/-- `J v = 0 ↔ v ∈ D.A` whenever `T` is an MST. -/
theorem J_eq_zero_iff_mem_A (hmst : T.IsMST) (v : Fin G.n) :
    J D cert v = 0 ↔ v ∈ D.A := by
  constructor
  · intro h0
    have hle : D.r v ≤ 0 := h0 ▸ (J_sandwich D cert hmst v).1
    have hr0 : D.r v = 0 := le_antisymm hle (D.r_nonneg v)
    exact (D.r_eq_zero_iff v).mp hr0
  · exact J_eq_zero_of_mem_A D cert

/-- Radial deletion filter: keep every macro edge and every radial edge satisfying
`w(e) ≤ J(u) + J(v) + d(e)`. -/
noncomputable def keepOuterPrunedEdge (e : Fin G.m) : Bool :=
  isOuterMacro D cert e ||
    decide (G.w e ≤ J D cert (G.u e) + J D cert (G.v e) + dEdge D cert e)

theorem keepOuterPrunedEdge_iff (e : Fin G.m) :
    keepOuterPrunedEdge D cert e = true ↔
      isOuterMacro D cert e = true ∨
        G.w e ≤ J D cert (G.u e) + J D cert (G.v e) + dEdge D cert e := by
  simp [keepOuterPrunedEdge]

theorem keepOuterPrunedEdge_eq_false_iff (e : Fin G.m) :
    keepOuterPrunedEdge D cert e = false ↔
      isOuterRadial D cert e = true ∧
        J D cert (G.u e) + J D cert (G.v e) + dEdge D cert e < G.w e := by
  simp only [keepOuterPrunedEdge, isOuterRadial, Bool.or_eq_false_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le]

/-- Duplicate-free list of surviving edges after outer radial deletion. -/
noncomputable def outerPrunedEdgeList : List (Fin G.m) :=
  (List.finRange G.m).filter (keepOuterPrunedEdge D cert)

theorem outerPrunedEdgeList_nodup : (outerPrunedEdgeList D cert).Nodup :=
  (List.nodup_finRange G.m).filter _

theorem mem_outerPrunedEdgeList_iff (e : Fin G.m) :
    e ∈ outerPrunedEdgeList D cert ↔ keepOuterPrunedEdge D cert e = true := by
  simp [outerPrunedEdgeList]

/-- Original edge index in `G` of surviving edge `i`. -/
noncomputable def outerPrunedOrigEdge (i : Fin (outerPrunedEdgeList D cert).length) : Fin G.m :=
  (outerPrunedEdgeList D cert)[i.val]'i.isLt

theorem outerPrunedOrigEdge_inj : Function.Injective (outerPrunedOrigEdge D cert) := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff (outerPrunedEdgeList_nodup D cert)).mp hij)

theorem outerPrunedOrigEdge_keep (i : Fin (outerPrunedEdgeList D cert).length) :
    keepOuterPrunedEdge D cert (outerPrunedOrigEdge D cert i) = true :=
  (mem_outerPrunedEdgeList_iff D cert _).mp (List.getElem_mem i.isLt)

/-- Index in `outerPrunedEdgeList` of any kept edge `e`. -/
noncomputable def outerPrunedEdgeIdx (e : Fin G.m) (he : e ∈ outerPrunedEdgeList D cert) :
    Fin (outerPrunedEdgeList D cert).length :=
  ⟨(outerPrunedEdgeList D cert).idxOf e, List.idxOf_lt_length_iff.mpr he⟩

@[simp] theorem outerPrunedOrigEdge_idx (e : Fin G.m) (he : e ∈ outerPrunedEdgeList D cert) :
    outerPrunedOrigEdge D cert (outerPrunedEdgeIdx D cert e he) = e :=
  List.getElem_idxOf _

/-- Every owner-tree edge `e ∈ T.edges \ D.cutEdges` survives radial deletion (since on the
child endpoint `c`, `w(e) ≤ r_c ≤ J_c`, while `d_e = 0` and `J_p ≥ 0`). -/
theorem ownerForest_edge_mem_outerPrunedEdgeList (hmst : T.IsMST) {e : Fin G.m}
    (he : e ∈ T.edges \ D.cutEdges) :
    e ∈ outerPrunedEdgeList D cert := by
  rw [mem_outerPrunedEdgeList_iff, keepOuterPrunedEdge_iff]
  right
  have heT : e ∈ T.edges := (Finset.mem_sdiff.mp he).1
  have hsame : D.owner (G.u e) = D.owner (G.v e) :=
    (D.owner_eq_iff (G.u e) (G.v e)).mpr (reachableIn_of_edge he (Or.inl ⟨rfl, rfl⟩))
  let q := D.owner (G.u e)
  have hu_cut : G.u e ∈ fundamentalCut T e := u_mem_fundamentalCut T e
  have hv_cut : G.v e ∉ fundamentalCut T e := v_notMem_fundamentalCut T heT
  have hw_le_max : G.w e ≤ D.r (G.u e) ∨ G.w e ≤ D.r (G.v e) := by
    by_cases hq : q ∈ fundamentalCut T e
    · right
      have he_mem : e ∈ (treePath T (G.v e) (D.owner (G.v e))).edgeList := by
        rw [← hsame]
        exact (mem_treePath_edgeList_iff_separates T heT (G.v e) q).mpr (Or.inr ⟨hv_cut, hq⟩)
      rw [D.r_eq]
      exact walk_w_le_maxEdge_of_mem_edgeList (treePath T (G.v e) (D.owner (G.v e))) he_mem
    · left
      have he_mem : e ∈ (treePath T (G.u e) (D.owner (G.u e))).edgeList :=
        (mem_treePath_edgeList_iff_separates T heT (G.u e) q).mpr (Or.inl ⟨hu_cut, hq⟩)
      rw [D.r_eq]
      exact walk_w_le_maxEdge_of_mem_edgeList (treePath T (G.u e) (D.owner (G.u e))) he_mem
  have hJu := (J_sandwich D cert hmst (G.u e)).1
  have hJv := (J_sandwich D cert hmst (G.v e)).1
  have hJu_nn := J_nonneg D cert (G.u e)
  have hJv_nn := J_nonneg D cert (G.v e)
  have hd_nn := dEdge_nonneg D cert e
  rcases hw_le_max with h | h <;> linarith

/-- Every edge of `T` (both owner-tree edges and corridor cut edges) survives radial deletion. -/
theorem tree_edge_mem_outerPrunedEdgeList (hmst : T.IsMST) {e : Fin G.m} (he : e ∈ T.edges) :
    e ∈ outerPrunedEdgeList D cert := by
  by_cases hcut : e ∈ D.cutEdges
  · rw [mem_outerPrunedEdgeList_iff, keepOuterPrunedEdge_iff]
    exact Or.inl (cutEdge_isOuterMacro D cert hmst hcut)
  · exact ownerForest_edge_mem_outerPrunedEdgeList D cert hmst (Finset.mem_sdiff.mpr ⟨he, hcut⟩)

/-- Underlying `Multigraph` obtained by outer radial deletion. -/
noncomputable def outerPrunedMultigraph : Multigraph where
  n := G.n
  m := (outerPrunedEdgeList D cert).length
  u := fun i => G.u (outerPrunedOrigEdge D cert i)
  v := fun i => G.v (outerPrunedOrigEdge D cert i)
  w := fun i => G.w (outerPrunedOrigEdge D cert i)
  w_nonneg := fun i => G.w_nonneg (outerPrunedOrigEdge D cert i)
  adj := fun x =>
    (List.finRange (outerPrunedEdgeList D cert).length).filter fun i =>
      decide (G.u (outerPrunedOrigEdge D cert i) = x ∨ G.v (outerPrunedOrigEdge D cert i) = x)
  adj_mem := fun _ _ => by simp
  adj_nodup := fun _ => (List.nodup_finRange _).filter _
  adj_sum_len := by
    have hcount : ∀ x : Fin G.n,
        ((List.finRange (outerPrunedEdgeList D cert).length).filter fun i =>
          decide (G.u (outerPrunedOrigEdge D cert i) = x ∨
            G.v (outerPrunedOrigEdge D cert i) = x)).length =
        ∑ i : Fin (outerPrunedEdgeList D cert).length,
          if G.u (outerPrunedOrigEdge D cert i) = x ∨
            G.v (outerPrunedOrigEdge D cert i) = x then 1 else 0 := by
      intro x
      have hcard : ((List.finRange (outerPrunedEdgeList D cert).length).filter fun i =>
          decide (G.u (outerPrunedOrigEdge D cert i) = x ∨
            G.v (outerPrunedOrigEdge D cert i) = x)).length =
          (Finset.univ.filter fun i : Fin (outerPrunedEdgeList D cert).length =>
            G.u (outerPrunedOrigEdge D cert i) = x ∨
              G.v (outerPrunedOrigEdge D cert i) = x).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext i; simp
      rw [hcard, Finset.card_filter]
    simp_rw [hcount]
    rw [Finset.sum_comm]
    calc ∑ i : Fin (outerPrunedEdgeList D cert).length, ∑ x : Fin G.n,
            (if G.u (outerPrunedOrigEdge D cert i) = x ∨
              G.v (outerPrunedOrigEdge D cert i) = x then 1 else 0)
        ≤ ∑ _i : Fin (outerPrunedEdgeList D cert).length, 2 := by
          apply Finset.sum_le_sum; intro i _
          calc ∑ x : Fin G.n,
                (if G.u (outerPrunedOrigEdge D cert i) = x ∨
                  G.v (outerPrunedOrigEdge D cert i) = x then 1 else 0)
              ≤ ∑ x : Fin G.n,
                  ((if G.u (outerPrunedOrigEdge D cert i) = x then 1 else 0) +
                   (if G.v (outerPrunedOrigEdge D cert i) = x then 1 else 0)) := by
                apply Finset.sum_le_sum; intro x _; split_ifs <;> omega
            _ = 2 := by
                rw [Finset.sum_add_distrib]
                simp [Finset.sum_ite_eq, Finset.mem_univ]
      _ = 2 * (outerPrunedEdgeList D cert).length := by simp [mul_comm]

/-- The pruned positive connected graph after outer radial deletion (Section 8.1). -/
noncomputable def outerPrunedGraph (hmst : T.IsMST) : PosGraph where
  toMultigraph := outerPrunedMultigraph D cert
  n_pos := G.n_pos
  w_pos := fun i => G.w_pos (outerPrunedOrigEdge D cert i)
  connected := by
    intro x y
    have hlift : ∀ {a c : Fin G.n} (p : G.toMultigraph.Walk a c),
        WalkUsesOnly T.edges p → (outerPrunedMultigraph D cert).Reachable a c := by
      intro a c p hp
      induction p with
      | nil z => exact (outerPrunedMultigraph D cert).reachable_refl z
      | cons e hstep rest ih =>
        rename_i a₀ b₀ c₀
        obtain ⟨heT, hrest⟩ := hp
        obtain ⟨q⟩ := ih hrest
        let idx := outerPrunedEdgeIdx D cert e (tree_edge_mem_outerPrunedEdgeList D cert hmst heT)
        have heq : outerPrunedOrigEdge D cert idx = e := outerPrunedOrigEdge_idx D cert e _
        have hst' : (outerPrunedMultigraph D cert).EdgeStep a₀ b₀ idx := by
          change (G.u (outerPrunedOrigEdge D cert idx) = a₀ ∧ G.v (outerPrunedOrigEdge D cert idx) = b₀) ∨
            (G.u (outerPrunedOrigEdge D cert idx) = b₀ ∧ G.v (outerPrunedOrigEdge D cert idx) = a₀)
          rw [heq]; exact hstep
        exact ⟨Multigraph.Walk.cons idx hst' q⟩
    exact hlift (treePath T x y) (treePath_usesOnly T x y)

@[simp] theorem outerPrunedGraph_n (hmst : T.IsMST) : (outerPrunedGraph D cert hmst).n = G.n := rfl

theorem outerPrunedGraph_m_le (hmst : T.IsMST) : (outerPrunedGraph D cert hmst).m ≤ G.m := by
  change (outerPrunedEdgeList D cert).length ≤ G.m
  calc (outerPrunedEdgeList D cert).length
      ≤ (List.finRange G.m).length := List.length_filter_le _ _
    _ = G.m := List.length_finRange

/-- Embed a walk in `outerPrunedGraph` into `G` with the exact same length. -/
noncomputable def outerPrunedWalkToOrig (hmst : T.IsMST) :
    ∀ {x y : Fin (outerPrunedGraph D cert hmst).n},
      (outerPrunedGraph D cert hmst).toMultigraph.Walk x y →
      G.toMultigraph.Walk (x : Fin G.n) (y : Fin G.n)
  | _, _, .nil x => @Multigraph.Walk.nil G.toMultigraph x
  | _, _, .cons i hstep rest =>
    Multigraph.Walk.cons (outerPrunedOrigEdge D cert i) hstep (outerPrunedWalkToOrig hmst rest)

theorem outerPrunedWalkToOrig_len (hmst : T.IsMST) :
    ∀ {x y : Fin (outerPrunedGraph D cert hmst).n}
      (p : (outerPrunedGraph D cert hmst).toMultigraph.Walk x y),
      (outerPrunedWalkToOrig D cert hmst p).len = p.len
  | _, _, .nil _ => rfl
  | _, _, .cons i _ rest => by
    change G.w (outerPrunedOrigEdge D cert i) + (outerPrunedWalkToOrig D cert hmst rest).len =
      (outerPrunedGraph D cert hmst).w i + rest.len
    rw [outerPrunedWalkToOrig_len hmst rest]; rfl

/-- Lift any walk in `G` whose edges all survive radial deletion into `outerPrunedGraph`
with the exact same length. -/
noncomputable def liftKeptWalk (hmst : T.IsMST) :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y),
      (∀ e ∈ p.edgeList, e ∈ outerPrunedEdgeList D cert) →
      (outerPrunedGraph D cert hmst).toMultigraph.Walk x y
  | _, _, .nil x, _ => @Multigraph.Walk.nil (outerPrunedGraph D cert hmst).toMultigraph x
  | x, _, @Multigraph.Walk.cons _ _ y _ e hstep rest, hkept =>
    let idx := outerPrunedEdgeIdx D cert e (hkept e List.mem_cons_self)
    have heq : outerPrunedOrigEdge D cert idx = e := outerPrunedOrigEdge_idx D cert e _
    have hstep' : (outerPrunedGraph D cert hmst).toMultigraph.EdgeStep x y idx := by
      change (G.u (outerPrunedOrigEdge D cert idx) = x ∧ G.v (outerPrunedOrigEdge D cert idx) = y) ∨
        (G.u (outerPrunedOrigEdge D cert idx) = y ∧ G.v (outerPrunedOrigEdge D cert idx) = x)
      rw [heq]; exact hstep
    @Multigraph.Walk.cons (outerPrunedGraph D cert hmst).toMultigraph x y _ idx hstep'
      (liftKeptWalk hmst rest fun f hf => hkept f (List.mem_cons_of_mem _ hf))

theorem liftKeptWalk_len (hmst : T.IsMST) :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y)
      (hkept : ∀ e ∈ p.edgeList, e ∈ outerPrunedEdgeList D cert),
      (liftKeptWalk D cert hmst p hkept).len = p.len
  | _, _, .nil _, _ => rfl
  | _, _, .cons e _ rest, hkept => by
    change G.w (outerPrunedOrigEdge D cert (outerPrunedEdgeIdx D cert e _)) +
        (liftKeptWalk D cert hmst rest _).len = G.w e + rest.len
    rw [outerPrunedOrigEdge_idx, liftKeptWalk_len hmst rest]

/-- No physical geodesic in `G` uses a deleted radial edge (because the two owner spokes
and certified pivot detour form a strictly shorter physical walk). -/
theorem geodesic_edge_mem_outerPruned {s t : Fin G.n} (p : G.toMultigraph.Walk s t)
    (hgeo : ∀ q : G.toMultigraph.Walk s t, p.len ≤ q.len) :
    ∀ e ∈ p.edgeList, e ∈ outerPrunedEdgeList D cert := by
  induction p with
  | nil _ => intro e he; simp [Multigraph.Walk.edgeList] at he
  | cons e hstep rest ih =>
    rename_i x y z
    have hrest_geo : ∀ q : G.toMultigraph.Walk y z, rest.len ≤ q.len := fun q => by
      have h1 := hgeo (.cons e hstep q)
      simp only [Multigraph.Walk.len] at h1; linarith
    intro f hf
    simp only [Multigraph.Walk.edgeList, List.mem_cons] at hf
    rcases hf with rfl | hf'
    · rw [mem_outerPrunedEdgeList_iff]
      by_contra hnot
      have hfalse : keepOuterPrunedEdge D cert f = false := Bool.eq_false_iff.mpr hnot
      obtain ⟨_, hgt⟩ := (keepOuterPrunedEdge_eq_false_iff D cert f).mp hfalse
      obtain ⟨wx, hwx⟩ := J_bounds_physical_walk D cert x
      obtain ⟨wd, hwd⟩ := dEdge_certifies_physical_walk_step D cert hstep
      obtain ⟨wy, hwy⟩ := J_bounds_physical_walk D cert y
      let repl : G.toMultigraph.Walk x y := (wx.append wd).append wy.reverse
      have hrepl_len : repl.len ≤ J D cert x + J D cert y + dEdge D cert f := by
        simp only [repl, Multigraph.Walk.len_append, Multigraph.Walk.len_reverse]
        linarith
      have hsum_eq : J D cert x + J D cert y = J D cert (G.u f) + J D cert (G.v f) := by
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · ring
      have hopt := hgeo (repl.append rest)
      rw [Multigraph.Walk.len_append] at hopt
      simp only [Multigraph.Walk.len] at hopt
      linarith
    · exact ih hrest_geo f hf'

/-- **Exact distance preservation under outer radial deletion**:
for all `s, t : Fin G.n`, `(outerPrunedGraph D cert hmst).dist s t = G.dist s t`. -/
theorem outerPrunedGraph_dist_eq (hmst : T.IsMST) (s t : Fin G.n) :
    (outerPrunedGraph D cert hmst).toMultigraph.dist s t = G.toMultigraph.dist s t := by
  apply le_antisymm
  · obtain ⟨d, hd, _, ⟨p, hp_len⟩, hp_geo⟩ := G.toMultigraph.dist_eq_coe_of_reachable (G.connected s t)
    have hkept := geodesic_edge_mem_outerPruned D cert p (fun q => hp_len ▸ hp_geo q)
    let p' := liftKeptWalk D cert hmst p hkept
    have hle := (outerPrunedGraph D cert hmst).toMultigraph.dist_le_walk p'
    rw [liftKeptWalk_len, hp_len] at hle
    exact hle.trans (le_of_eq hd.symm)
  · obtain ⟨d, hd, _, ⟨p, hp_len⟩, _⟩ :=
      (outerPrunedGraph D cert hmst).toMultigraph.dist_eq_coe_of_reachable
        ((outerPrunedGraph D cert hmst).connected s t)
    have hle := G.toMultigraph.dist_le_walk (outerPrunedWalkToOrig D cert hmst p)
    rw [outerPrunedWalkToOrig_len D cert hmst p, hp_len] at hle
    exact hle.trans (le_of_eq hd.symm)

/-- **Surviving radial weight bound**: every surviving radial edge `i` satisfies
`w(i) ≤ 2 * (J(u i) + J(v i))`. -/
theorem surviving_radial_weight_le (hmst : T.IsMST)
    {i : Fin (outerPrunedGraph D cert hmst).m}
    (hrad : isOuterRadial D cert (outerPrunedOrigEdge D cert i) = true) :
    (outerPrunedGraph D cert hmst).w i ≤
      2 * (J D cert ((outerPrunedGraph D cert hmst).u i) +
           J D cert ((outerPrunedGraph D cert hmst).v i)) := by
  set e := outerPrunedOrigEdge D cert i
  have hkeep := (keepOuterPrunedEdge_iff D cert e).mp (outerPrunedOrigEdge_keep D cert i)
  have hnotMac : isOuterMacro D cert e ≠ true := by
    intro hm
    simp [isOuterRadial, hm] at hrad
  have hle : G.w e ≤ J D cert (G.u e) + J D cert (G.v e) + dEdge D cert e :=
    hkeep.resolve_left hnotMac
  have hd : 2 * dEdge D cert e ≤ G.w e := two_mul_dEdge_le_of_radial D cert hrad
  change G.w e ≤ 2 * (J D cert (G.u e) + J D cert (G.v e))
  linarith

/-- No surviving positive radial edge connects two pivots. -/
theorem surviving_radial_no_two_pivots (hmst : T.IsMST)
    (i : Fin (outerPrunedGraph D cert hmst).m)
    (hnotMac : isOuterMacro D cert (outerPrunedOrigEdge D cert i) = false) :
    ¬ ((outerPrunedGraph D cert hmst).u i ∈ D.A ∧ (outerPrunedGraph D cert hmst).v i ∈ D.A) := by
  rintro ⟨huA, hvA⟩
  have hrad : isOuterRadial D cert (outerPrunedOrigEdge D cert i) = true := by
    simp [isOuterRadial, hnotMac]
  have hle := surviving_radial_weight_le D cert hmst hrad
  rw [J_eq_zero_of_mem_A D cert huA, J_eq_zero_of_mem_A D cert hvA] at hle
  have hpos := (outerPrunedGraph D cert hmst).w_pos i
  linarith

end RadialDeletion

/-! ## Section 2: Outer Radial State Graph (`K = 16`) & Lemma 8.1 (`lem:peak`) -/

section OuterPeakAndLift

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST)

/-- Outer radial state representation parameters (Section 8.1):
coordinate `J`, pivots `D.A`, shell ratio `K = 16` (`logK = 4`), and outer macro classification
on `outerPrunedGraph D cert hmst`. -/
noncomputable def outerRadialParams : RadialParams (outerPrunedGraph D cert hmst) where
  coord := fun v => J D cert (v : Fin G.n)
  coord_nonneg := fun v => J_nonneg D cert (v : Fin G.n)
  pivots := D.A
  coord_eq_zero_iff := fun v => J_eq_zero_iff_mem_A D cert hmst (v : Fin G.n)
  logK := 4
  logK_pos := by norm_num
  isMacro := fun i => isOuterMacro D cert (outerPrunedOrigEdge D cert i)
  no_pivot_radial := surviving_radial_no_two_pivots D cert hmst

@[simp] theorem outerRadialParams_K : (outerRadialParams D cert hmst).K = 16 := rfl

/-- Peak `J`-coordinate along a walk in `outerPrunedGraph`. -/
noncomputable def walkMaxJ :
    ∀ {x y : Fin (outerPrunedGraph D cert hmst).n},
      (outerPrunedGraph D cert hmst).toMultigraph.Walk x y → ℝ
  | x, _, .nil _ => J D cert x
  | x, _, .cons _ _ rest => max (J D cert x) (walkMaxJ rest)

theorem walkMaxJ_ge {x y : Fin (outerPrunedGraph D cert hmst).n}
    (w : (outerPrunedGraph D cert hmst).toMultigraph.Walk x y)
    {z : Fin (outerPrunedGraph D cert hmst).n} (hz : z ∈ w.support) :
    J D cert z ≤ walkMaxJ D cert hmst w := by
  induction w with
  | nil a =>
    simp only [Multigraph.Walk.support, List.mem_singleton] at hz
    rw [hz]; exact le_refl _
  | cons _ _ rest ih =>
    simp only [Multigraph.Walk.support, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact le_max_left _ _
    · exact le_trans (ih hz') (le_max_right _ _)

theorem walkMaxJ_attained {x y : Fin (outerPrunedGraph D cert hmst).n}
    (w : (outerPrunedGraph D cert hmst).toMultigraph.Walk x y) :
    ∃ z ∈ w.support, J D cert z = walkMaxJ D cert hmst w := by
  induction w with
  | nil a => exact ⟨a, List.mem_singleton.mpr rfl, rfl⟩
  | cons i hstep rest ih =>
    rename_i a₀ b₀ c₀
    simp only [walkMaxJ]
    rcases le_total (J D cert a₀) (walkMaxJ D cert hmst rest) with hle | hle
    · rw [max_eq_right hle]
      obtain ⟨z, hz, heq⟩ := ih
      exact ⟨z, List.mem_cons_of_mem _ hz, heq⟩
    · rw [max_eq_left hle]
      exact ⟨a₀, List.mem_cons_self, rfl⟩

/-- Lipschitz bound along any radial walk in `outerPrunedGraph`:
`J y - J x ≤ (3 / 2) * w.len`. -/
theorem radial_walk_J_diff_le {x y : Fin (outerPrunedGraph D cert hmst).n}
    (w : (outerPrunedGraph D cert hmst).toMultigraph.Walk x y)
    (hrad : (outerRadialParams D cert hmst).WalkIsRadial w) :
    J D cert y - J D cert x ≤ (3 / 2 : ℝ) * w.len := by
  induction w with
  | nil _ => simp [Multigraph.Walk.len]
  | cons i hstep rest ih =>
    rename_i a₀ b₀ c₀
    have hnotm : isOuterMacro D cert (outerPrunedOrigEdge D cert i) = false := hrad.1
    have hrad_e : isOuterRadial D cert (outerPrunedOrigEdge D cert i) = true := by
      simp [isOuterRadial, hnotm]
    have hlip := J_lipschitz_radial D cert hstep hrad_e
    have hstep_le : J D cert b₀ - J D cert a₀ ≤ (3 / 2 : ℝ) * (outerPrunedGraph D cert hmst).w i := by
      have h1 := (abs_le.mp hlip).1
      have hwi : (outerPrunedGraph D cert hmst).w i = G.w (outerPrunedOrigEdge D cert i) := rfl
      rw [hwi]; linarith
    have hrest := ih hrad.2
    simp only [Multigraph.Walk.len]
    linarith

/-- Chain of certified pivot detours along any radial walk `w : x → y` yields a physical walk
in `G` from `D.owner x` to `D.owner y` of length at most `w.len / 2`. -/
theorem radial_walk_pivot_detour {x y : Fin (outerPrunedGraph D cert hmst).n}
    (w : (outerPrunedGraph D cert hmst).toMultigraph.Walk x y)
    (hrad : (outerRadialParams D cert hmst).WalkIsRadial w) :
    ∃ q : G.toMultigraph.Walk (D.owner x) (D.owner y), q.len ≤ w.len / 2 := by
  induction w with
  | nil a => exact ⟨.nil (D.owner a), by simp [Multigraph.Walk.len]⟩
  | cons i hstep rest ih =>
    have hnotm : isOuterMacro D cert (outerPrunedOrigEdge D cert i) = false := hrad.1
    have hrad_e : isOuterRadial D cert (outerPrunedOrigEdge D cert i) = true := by
      simp [isOuterRadial, hnotm]
    have hd_le : 2 * dEdge D cert (outerPrunedOrigEdge D cert i) ≤
        (outerPrunedGraph D cert hmst).w i :=
      two_mul_dEdge_le_of_radial D cert hrad_e
    obtain ⟨q₁, hq₁⟩ := dEdge_certifies_physical_walk_step D cert hstep
    obtain ⟨q₂, hq₂⟩ := ih hrad.2
    refine ⟨q₁.append q₂, ?_⟩
    rw [Multigraph.Walk.len_append]
    simp only [Multigraph.Walk.len]
    linarith

/-- **Lemma 8.1 (`lem:peak`), Peak exclusion (`outer_nopeak`)**:
On a geodesic radial segment `w` from `x` to `y` in `outerPrunedGraph` with peak coordinate
`M = walkMaxJ w > 0`, it is impossible that both `J x ≤ M / 16` and `J y ≤ M / 16`. -/
theorem outer_nopeak {x y : Fin (outerPrunedGraph D cert hmst).n}
    (w : (outerPrunedGraph D cert hmst).toMultigraph.Walk x y)
    (hgeo : ∀ q : (outerPrunedGraph D cert hmst).toMultigraph.Walk x y, w.len ≤ q.len)
    (hrad : (outerRadialParams D cert hmst).WalkIsRadial w)
    (hMpos : 0 < walkMaxJ D cert hmst w) :
    ¬ (J D cert x ≤ walkMaxJ D cert hmst w / 16 ∧
       J D cert y ≤ walkMaxJ D cert hmst w / 16) := by
  set M := walkMaxJ D cert hmst w
  rintro ⟨hJx, hJy⟩
  -- Pick peak vertex `z ∈ w.support` with `J z = M` and split `w = w₁ ++ w₂`:
  obtain ⟨z, hz, hJz⟩ := walkMaxJ_attained D cert hmst w
  let w₁ := walkPrefixTo w z hz
  let w₂ := w.suffixFrom z hz
  have hsp : w₁.append w₂ = w := walkPrefixTo_append_suffixFrom w z hz
  have hrad₁ : (outerRadialParams D cert hmst).WalkIsRadial w₁ :=
    ((outerRadialParams D cert hmst).walkIsRadial_append w₁ w₂).mp (hsp.symm ▸ hrad) |>.1
  have hw₁_le : w₁.len ≤ w.len := by
    have heq : w₁.len + w₂.len = w.len := by rw [← Multigraph.Walk.len_append, hsp]
    linarith [w₂.len_nonneg]
  have hlip := radial_walk_J_diff_le D cert hmst w₁ hrad₁
  rw [hJz] at hlip
  have hL_ge : (5 / 8 : ℝ) * M ≤ w.len := by linarith
  -- Construct bypass walk in `G` via `owner x`, detour chain, and `owner y`:
  obtain ⟨wx, hwx⟩ := J_bounds_physical_walk D cert x
  obtain ⟨wd, hwd⟩ := radial_walk_pivot_detour D cert hmst w hrad
  obtain ⟨wy, hwy⟩ := J_bounds_physical_walk D cert y
  let bypass : G.toMultigraph.Walk x y := (wx.append wd).append wy.reverse
  have hbypass_len : bypass.len < w.len := by
    have h1 := Multigraph.Walk.len_append (wx.append wd) wy.reverse
    have h2 := Multigraph.Walk.len_append wx wd
    have h3 := Multigraph.Walk.len_reverse wy
    have hbl : bypass.len = wx.len + wd.len + wy.len := by
      change ((wx.append wd).append wy.reverse).len = _
      linarith
    linarith
  -- Project a geodesic of `outerPrunedGraph` to contradict `hgeo`:
  obtain ⟨d, hd, _, ⟨q, hq_len⟩, _⟩ :=
    (outerPrunedGraph D cert hmst).toMultigraph.dist_eq_coe_of_reachable
      ((outerPrunedGraph D cert hmst).connected x y)
  have hdist_le : (d : WithTop ℝ) ≤ (bypass.len : WithTop ℝ) := by
    rw [← hd, outerPrunedGraph_dist_eq D cert hmst x y]
    exact G.toMultigraph.dist_le_walk bypass
  have hd_le : d ≤ bypass.len := WithTop.coe_le_coe.mp hdist_le
  have hopt := hgeo q
  linarith

/-- **Lemma 8.1 (`lem:peak`), Radial-run splitting (`outer_radial_split`)**:
Splitting any contiguous radial run `r` of a geodesic in `outerPrunedGraph` at a vertex `m`
minimizing `J` gives an inward prefix satisfying `InwardOscBound` (`K = 16`) and an outward
suffix satisfying `OutwardOscBound` (`K = 16`). -/
theorem outer_radial_split {u v : Fin (outerPrunedGraph D cert hmst).n}
    (r : (outerPrunedGraph D cert hmst).toMultigraph.Walk u v)
    (hgeo : ∀ q : (outerPrunedGraph D cert hmst).toMultigraph.Walk u v, r.len ≤ q.len)
    (hrad : (outerRadialParams D cert hmst).WalkIsRadial r) :
    ∃ (m : Fin (outerPrunedGraph D cert hmst).n)
      (r₁ : (outerPrunedGraph D cert hmst).toMultigraph.Walk u m)
      (r₂ : (outerPrunedGraph D cert hmst).toMultigraph.Walk m v),
      r₁.append r₂ = r ∧
      (outerRadialParams D cert hmst).WalkIsRadial r₁ ∧
      (outerRadialParams D cert hmst).WalkIsRadial r₂ ∧
      (outerRadialParams D cert hmst).InwardOscBound r₁ ∧
      (outerRadialParams D cert hmst).OutwardOscBound r₂ := by
  let G' := outerPrunedGraph D cert hmst
  let P := outerRadialParams D cert hmst
  have hne : r.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr r.head_mem_support⟩
  obtain ⟨m, hm_fin, hm_min⟩ :=
    r.support.toFinset.exists_min_image (fun v : Fin G'.n => J D cert (v : Fin G.n)) hne
  have hm_sup : m ∈ r.support := List.mem_toFinset.mp hm_fin
  let r₁ := walkPrefixTo r m hm_sup
  let r₂ := r.suffixFrom m hm_sup
  have hsp : r₁.append r₂ = r := walkPrefixTo_append_suffixFrom r m hm_sup
  have ⟨hr₁, hr₂⟩ := (P.walkIsRadial_append r₁ r₂).mp (hsp.symm ▸ hrad)
  have hm_le : ∀ z ∈ r.support, J D cert m ≤ J D cert z := fun z hz =>
    hm_min z (List.mem_toFinset.mpr hz)
  -- Any radial geodesic ending at a minimum-`J` vertex obeys `InwardOscBound`:
  have hinward : ∀ {a c : Fin G'.n} (p : G'.toMultigraph.Walk a c),
      (∀ q : G'.toMultigraph.Walk a c, p.len ≤ q.len) →
      P.WalkIsRadial p → (∀ z ∈ p.support, J D cert c ≤ J D cert z) →
      P.InwardOscBound p := by
    intro a c p
    induction p with
    | nil _ => intro _ _ _; trivial
    | cons i hstep rest ih =>
      rename_i a₀ b₀ c₀
      intro hpg ⟨hi, hrr⟩ hmin
      have hrest_geo : ∀ q : G'.toMultigraph.Walk b₀ c₀, rest.len ≤ q.len := fun q => by
        have := hpg (.cons i hstep q)
        simp only [Multigraph.Walk.len] at this; linarith
      refine ⟨fun z hz => ?_, ih hrest_geo hrr (fun z hz => hmin z (List.mem_cons_of_mem _ hz))⟩
      by_contra hgt
      push Not at hgt
      change (16 : ℝ) * J D cert a₀ < J D cert z at hgt
      have hM_ge : J D cert z ≤ walkMaxJ D cert hmst (.cons i hstep rest) :=
        walkMaxJ_ge D cert hmst (.cons i hstep rest) (List.mem_cons_of_mem _ hz)
      have hMpos : 0 < walkMaxJ D cert hmst (.cons i hstep rest) := by
        linarith [J_nonneg D cert a₀]
      have ha0_le : J D cert a₀ ≤ walkMaxJ D cert hmst (.cons i hstep rest) / 16 := by linarith
      have hc0_le : J D cert c₀ ≤ walkMaxJ D cert hmst (.cons i hstep rest) / 16 :=
        (hmin a₀ List.mem_cons_self).trans ha0_le
      exact outer_nopeak D cert hmst (.cons i hstep rest) hpg ⟨hi, hrr⟩ hMpos ⟨ha0_le, hc0_le⟩
  have hgeo₁ : ∀ q : G'.toMultigraph.Walk u m, r₁.len ≤ q.len :=
    geodesic_subwalk hgeo (show ((@Multigraph.Walk.nil G'.toMultigraph u).append r₁).append r₂ = r from hsp)
  have hmin₁ : ∀ z ∈ r₁.support, J D cert m ≤ J D cert z := fun z hz =>
    hm_le z (by rw [← hsp, walk_support_append_mem]; exact Or.inl hz)
  have ho₁ : P.InwardOscBound r₁ := hinward r₁ hgeo₁ hr₁ hmin₁
  have hgeo₂ : ∀ q : G'.toMultigraph.Walk m v, r₂.len ≤ q.len := by
    have hnil : ∀ {x y : Fin G'.n} (q : G'.toMultigraph.Walk x y),
        q.append (@Multigraph.Walk.nil G'.toMultigraph y) = q := by
      intro x y q; induction q with | nil _ => rfl | cons _ _ s ihs => simp [Multigraph.Walk.append, ihs]
    exact geodesic_subwalk hgeo (by rw [hnil, hsp])
  have hgeo₂_rev : ∀ q : G'.toMultigraph.Walk v m, r₂.reverse.len ≤ q.len :=
    geodesic_reverse hgeo₂
  have hmin₂_rev : ∀ z ∈ r₂.reverse.support, J D cert m ≤ J D cert z := fun z hz => by
    rw [walk_support_reverse_mem] at hz
    exact hm_le z (by rw [← hsp, walk_support_append_mem]; exact Or.inr hz)
  have ho₂_rev : P.InwardOscBound r₂.reverse :=
    hinward r₂.reverse hgeo₂_rev (walkIsRadial_reverse P r₂ hr₂) hmin₂_rev
  -- Translate `InwardOscBound p.reverse → OutwardOscBound p`:
  have hrev_to_out : ∀ {a c : Fin G'.n} (p : G'.toMultigraph.Walk a c),
      P.InwardOscBound p.reverse → P.OutwardOscBound p := by
    have hsplit_inw : ∀ {x y z : Fin G'.n} (p : G'.toMultigraph.Walk x y) (q : G'.toMultigraph.Walk y z),
        P.InwardOscBound (p.append q) →
        P.InwardOscBound p ∧ ∀ a ∈ p.support, ∀ c ∈ q.support, P.coord c ≤ (P.K : ℝ) * P.coord a := by
      intro x y z p q
      induction p with
      | nil x =>
        intro hq
        refine ⟨trivial, fun a ha c hc => ?_⟩
        simp only [Multigraph.Walk.support, List.mem_singleton] at ha; subst ha
        cases q with
        | nil _ =>
          simp only [Multigraph.Walk.support, List.mem_singleton] at hc; subst hc
          nlinarith [P.K_real_ge_two, P.coord_nonneg c]
        | cons _ _ r' =>
          simp only [Multigraph.Walk.support, List.mem_cons] at hc
          rcases hc with rfl | hc'
          · nlinarith [P.K_real_ge_two, P.coord_nonneg c]
          · exact hq.1 c hc'
      | cons i hst rest ih =>
        intro hcons
        obtain ⟨hih_inw, hih_cross⟩ := ih q hcons.2
        refine ⟨⟨fun c hc => hcons.1 c ((walk_support_append_mem rest q c).mpr (Or.inl hc)), hih_inw⟩,
          fun a ha c hc => ?_⟩
        simp only [Multigraph.Walk.support, List.mem_cons] at ha
        rcases ha with rfl | har
        · exact hcons.1 c ((walk_support_append_mem rest q c).mpr (Or.inr hc))
        · exact hih_cross a har c hc
    intro a c p
    induction p with
    | nil _ => intro _; trivial
    | cons i hstep rest ih =>
      rename_i a₀ _ _
      intro hrev
      rw [Multigraph.Walk.reverse] at hrev
      obtain ⟨hrest_rev, hcross⟩ :=
        hsplit_inw rest.reverse (.cons i (G'.toMultigraph.edgeStep_symm hstep) (.nil a₀)) hrev
      refine ⟨fun z hz => ?_, ih hrest_rev⟩
      have hz_rev : z ∈ rest.reverse.support := (walk_support_reverse_mem rest z).mpr hz
      have ha_mem : a₀ ∈ (Multigraph.Walk.cons i (G'.toMultigraph.edgeStep_symm hstep) (.nil a₀)).support :=
        List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
      exact hcross z hz_rev a₀ ha_mem
  exact ⟨m, r₁, r₂, hsp, hr₁, hr₂, ho₁, hrev_to_out r₂ ho₂_rev⟩

/-- **Lemma 8.1 (`lem:peak`), Ordinary geodesic realization (`outer_ordinary_lift`)**:
Every physical geodesic in `G` (or in `outerPrunedGraph`) lifts to an equal-length state walk
from `inNativeState s` in the ordinary outer radial state representation, with no underestimates. -/
theorem outer_ordinary_lift :
    let P := outerRadialParams D cert hmst
    (∀ (s t : Fin G.n) (p : G.toMultigraph.Walk s t),
      (∀ q : G.toMultigraph.Walk s t, p.len ≤ q.len) →
      ∃ z : RadialParams.StateVertex P, P.statePhys z = t ∧
        ∃ q : P.StateWalk (P.inNativeState s) z, q.len = p.len) ∧
    (∀ (s t : Fin G.n) (z : RadialParams.StateVertex P), P.statePhys z = t →
      ∀ q : P.StateWalk (P.inNativeState s) z,
        G.toMultigraph.dist s t ≤ (q.len : WithTop ℝ)) := by
  let P := outerRadialParams D cert hmst
  refine ⟨?_, ?_⟩
  · intro s t p hgeo
    have hkept := geodesic_edge_mem_outerPruned D cert p hgeo
    let p' := liftKeptWalk D cert hmst p hkept
    have hp'_geo : ∀ q : (outerPrunedGraph D cert hmst).toMultigraph.Walk s t, p'.len ≤ q.len := by
      intro q
      rw [liftKeptWalk_len]
      have h1 := hgeo (outerPrunedWalkToOrig D cert hmst q)
      rwa [outerPrunedWalkToOrig_len D cert hmst q] at h1
    obtain ⟨z, hpt, q, hqlen⟩ :=
      P.radial_geodesic_lift p' fun r hrad ⟨p₁, p₂, heq⟩ =>
        outer_radial_split D cert hmst r (geodesic_subwalk hp'_geo heq) hrad
    exact ⟨z, hpt, q, hqlen.trans (liftKeptWalk_len D cert hmst p hkept)⟩
  · intro s t z hpt q
    rw [← outerPrunedGraph_dist_eq D cert hmst s t]
    have hp := (outerPrunedGraph D cert hmst).toMultigraph.dist_le_walk q.project
    rw [q.project_len] at hp
    change (outerPrunedGraph D cert hmst).toMultigraph.dist s (P.statePhys z) ≤ (q.len : WithTop ℝ) at hp
    rw [hpt] at hp
    exact hp

end OuterPeakAndLift

end SSSP.Outer
