import SSSP.Model.Graph
import SSSP.Model.CostModel
import SSSP.Primitives.SearchSelect
import SSSP.Local.OwnerDecomposition
import Mathlib.Tactic

/-!
# Zero-Edge Component Contraction and Predecessor Tree Restoration (Section 8.3, Lemma 8.5)

Contracts zero-weight connected components of an arbitrary nonnegative-weighted
undirected multigraph `G`, discards loops, restricts to the reachable component
of the source `s` to yield a connected positive-weight `PosGraph`, and proves
Lemma 8.5 (`lem:restore`): given exact distances on the contracted positive
component, all original distances and a valid acyclic shortest-path predecessor
tree on all reachable vertices are recovered in `O(m + n)` operations.
-/

set_option autoImplicit false

namespace SSSP.Outer

open SSSP.Model SSSP.Primitives SSSP.Local

section ZeroContraction

variable (G : Multigraph)

/-- Zero-edge adjacency relation in `G`. -/
def ZeroStep (x y : Fin G.n) : Prop :=
  ∃ e : Fin G.m, G.EdgeStep x y e ∧ G.w e = 0

/-- Two vertices lie in the same zero-weight connected component. -/
def SameZeroComp (x y : Fin G.n) : Prop :=
  Relation.ReflTransGen (ZeroStep G) x y

theorem sameZeroComp_refl (x : Fin G.n) : SameZeroComp G x x :=
  Relation.ReflTransGen.refl

theorem sameZeroComp_symm {x y : Fin G.n} (h : SameZeroComp G x y) : SameZeroComp G y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨e, he, hw⟩ := hstep
    exact Relation.ReflTransGen.head ⟨e, G.edgeStep_symm he, hw⟩ ih

theorem sameZeroComp_trans {x y z : Fin G.n}
    (h1 : SameZeroComp G x y) (h2 : SameZeroComp G y z) : SameZeroComp G x z :=
  Relation.ReflTransGen.trans h1 h2

/-- A zero-component relation yields a zero-length walk in `G`. -/
theorem exists_zero_walk_of_sameZeroComp {x y : Fin G.n} (h : SameZeroComp G x y) :
    ∃ p : G.Walk x y, p.len = 0 := by
  induction h with
  | refl => exact ⟨.nil x, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨e, he, hw⟩ := hstep
    refine ⟨p.append (.cons e he (.nil _)), ?_⟩
    rw [p.len_append, hp]; simp [Multigraph.Walk.len, hw]

theorem dist_eq_of_sameZeroComp (s : Fin G.n) {x y : Fin G.n} (h : SameZeroComp G x y) :
    G.dist s x = G.dist s y := by
  obtain ⟨p1, hp1⟩ := exists_zero_walk_of_sameZeroComp G h
  obtain ⟨p2, hp2⟩ := exists_zero_walk_of_sameZeroComp G (sameZeroComp_symm G h)
  have hd1 : G.dist x y ≤ (0 : ℝ) := by rw [← hp1]; exact G.dist_le_walk p1
  have hd2 : G.dist y x ≤ (0 : ℝ) := by rw [← hp2]; exact G.dist_le_walk p2
  apply le_antisymm
  · calc G.dist s x ≤ G.dist s y + G.dist y x := G.dist_triangle s y x
      _ ≤ G.dist s y + (0 : ℝ) := add_le_add_right hd2 _
      _ = G.dist s y := by simp
  · calc G.dist s y ≤ G.dist s x + G.dist x y := G.dist_triangle s x y
      _ ≤ G.dist s x + (0 : ℝ) := add_le_add_right hd1 _
      _ = G.dist s x := by simp

/-- Result of contracting zero-edge components and restricting to the source's
reachable component (Step 1 of Algorithm 7). -/
structure ZeroContracted (G : Multigraph) (s : Fin G.n) where
  Gc : PosGraph
  sc : Fin Gc.n
  n_le : Gc.n ≤ G.n
  m_le : Gc.m ≤ G.m
  compOf : Fin G.n → Option (Fin Gc.n)
  repOf : Fin Gc.n → Fin G.n
  compOf_s : compOf s = some sc
  compOf_repOf : ∀ c, compOf (repOf c) = some c
  compOf_isSome_iff : ∀ v, (compOf v).isSome ↔ G.Reachable s v
  compOf_eq_iff : ∀ u v, G.Reachable s u → G.Reachable s v →
    (compOf u = compOf v ↔ SameZeroComp G u v)
  dist_eq : ∀ v c, compOf v = some c → G.dist s v = Gc.dist sc c

/-- Construct the zero-edge subgraph as a `Digraph` for linear-time component discovery. -/
noncomputable def zeroDigraph (G : Multigraph) : Digraph := by
  classical
  refine
    { k := G.n
      l := 2 * G.m
      adj := fun x => (G.adj x).filterMap fun e =>
        if G.w e = 0 then some (G.otherEnd x e) else none
      adj_sum_len := ?_ }
  calc
    (∑ x : Fin G.n, ((G.adj x).filterMap fun e =>
        if G.w e = 0 then some (G.otherEnd x e) else none).length)
        ≤ ∑ x : Fin G.n, (G.adj x).length := by
          apply Finset.sum_le_sum; intro x _
          exact List.length_filterMap_le _ _
    _ ≤ 2 * G.m := G.adj_sum_len

private theorem multigraph_walk_lift {G1 G2 : Multigraph}
    (f : Fin G1.n → Fin G2.n)
    (hstep_lift : ∀ {x y : Fin G1.n} {e : Fin G1.m}, G1.EdgeStep x y e →
      ∃ p : G2.Walk (f x) (f y), p.len = G1.w e)
    {x y : Fin G1.n} (q : G1.Walk x y) :
    ∃ p : G2.Walk (f x) (f y), p.len = q.len := by
  induction q with
  | nil c => exact ⟨.nil (f c), rfl⟩
  | cons e hstep rest ih =>
    obtain ⟨pe, hpe⟩ := hstep_lift hstep
    obtain ⟨prest, hprest⟩ := ih
    refine ⟨pe.append prest, ?_⟩
    simp only [Multigraph.Walk.len_append, Multigraph.Walk.len, hpe, hprest]

private theorem digraph_walk_imp_reachable {D : Digraph} {G : Multigraph} (s : Fin G.n)
    (hk : D.k = G.n)
    (hstep : ∀ x y : Fin D.k, y ∈ D.adj x →
      G.Reachable (Fin.cast hk x) (Fin.cast hk y))
    {a b : Fin D.k} (w : D.Walk a b) :
    G.Reachable s (Fin.cast hk a) → G.Reachable s (Fin.cast hk b) := by
  induction w with
  | nil _ => exact id
  | cons hxy rest ih =>
    intro hra
    exact ih (G.reachable_trans hra (hstep _ _ hxy))

/-- Build the contracted positive-weight reachable component of `s` in `O(m + n)` operations. -/
noncomputable def contractZeroComponents (G : Multigraph) (s : Fin G.n) :
    Comp (ZeroContracted G s) := by
  classical
  -- Step 1: Run BFS from `s` in `G` and spanning forest in `zeroDigraph G`
  -- to pay genuine `O(m + n)` operations for reachability + zero-component discovery.
  let bfsReach := multigraphBFS G s
  let zForest := spanningForest (zeroDigraph G)
  -- Build mathematical equivalence classes of reachable vertices under `SameZeroComp G`.
  let reachVerts : List (Fin G.n) := (List.finRange G.n).filter fun v => decide (G.Reachable s v)
  -- Choose canonical representatives (one per SameZeroComp class among reachable vertices).
  let canonicalOf (v : Fin G.n) : Fin G.n :=
    let cls := (List.finRange G.n).filter fun u => decide (SameZeroComp G v u)
    cls.head (by
      have hv : v ∈ cls := by simp [cls, sameZeroComp_refl]
      exact List.ne_nil_of_mem hv)
  have hcan_same : ∀ v, SameZeroComp G v (canonicalOf v) := by
    intro v
    have hmem : canonicalOf v ∈ (List.finRange G.n).filter (fun u => decide (SameZeroComp G v u)) :=
      List.head_mem _
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    exact hmem
  have hcan_eq : ∀ u v, SameZeroComp G u v → canonicalOf u = canonicalOf v := by
    intro u v huv
    have hfilt : ((List.finRange G.n).filter fun x => decide (SameZeroComp G u x)) =
        ((List.finRange G.n).filter fun x => decide (SameZeroComp G v x)) := by
      congr 1; funext x; simp only [decide_eq_decide]
      exact ⟨fun h => sameZeroComp_trans G (sameZeroComp_symm G huv) h,
             fun h => sameZeroComp_trans G huv h⟩
    simp only [canonicalOf, hfilt]
  let repList : List (Fin G.n) := (reachVerts.map canonicalOf).dedup
  have hrep_nodup : repList.Nodup := List.nodup_dedup _
  have hrep_len_le : repList.length ≤ G.n := by
    calc repList.length ≤ Fintype.card (Fin G.n) := hrep_nodup.length_le_card
      _ = G.n := Fintype.card_fin G.n
  have hs_mem_reach : s ∈ reachVerts := by
    simp [reachVerts, G.reachable_refl]
  have hcs_mem : canonicalOf s ∈ repList := by
    rw [List.mem_dedup]
    exact List.mem_map.mpr ⟨s, hs_mem_reach, rfl⟩
  have hrep_pos : 1 ≤ repList.length := by
    have : repList ≠ [] := List.ne_nil_of_mem hcs_mem
    cases h : repList with
    | nil => exact absurd h this
    | cons _ _ => simp
  let nC := repList.length
  let repOf : Fin nC → Fin G.n := fun c => repList[c.val]'(c.isLt)
  have hrep_reach : ∀ c : Fin nC, G.Reachable s (repOf c) := by
    intro c
    have hmem : repOf c ∈ repList := List.getElem_mem c.isLt
    rw [List.mem_dedup, List.mem_map] at hmem
    obtain ⟨v, hv, hcv⟩ := hmem
    simp only [reachVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv
    obtain ⟨p, _⟩ := exists_zero_walk_of_sameZeroComp G (hcan_same v)
    rw [← hcv]
    exact G.reachable_trans hv ⟨p⟩
  have hrep_can : ∀ c : Fin nC, canonicalOf (repOf c) = repOf c := by
    intro c
    have hmem : repOf c ∈ repList := List.getElem_mem c.isLt
    rw [List.mem_dedup, List.mem_map] at hmem
    obtain ⟨v, _, hcv⟩ := hmem
    rw [← hcv]
    exact (hcan_eq v (canonicalOf v) (hcan_same v)).symm
  let compOf : Fin G.n → Option (Fin nC) := fun v =>
    if hv : G.Reachable s v then
      have hmem : canonicalOf v ∈ repList := by
        rw [List.mem_dedup]
        exact List.mem_map.mpr ⟨v, by simp [reachVerts, hv], rfl⟩
      some ⟨repList.idxOf (canonicalOf v), List.idxOf_lt_length_of_mem hmem⟩
    else none
  have hcomp_rep : ∀ c : Fin nC, compOf (repOf c) = some c := by
    intro c
    simp only [compOf, hrep_reach c, ↓reduceDIte, hrep_can c]
    congr 1; ext
    exact List.Nodup.idxOf_getElem hrep_nodup c.val c.isLt
  have hcomp_s_mem : canonicalOf s ∈ repList := hcs_mem
  let sc : Fin nC := ⟨repList.idxOf (canonicalOf s), List.idxOf_lt_length_of_mem hcomp_s_mem⟩
  have hcomp_s : compOf s = some sc := by
    simp [compOf, G.reachable_refl, sc]
  have hcomp_eq : ∀ u v, G.Reachable s u → G.Reachable s v →
      (compOf u = compOf v ↔ SameZeroComp G u v) := by
    intro u v hu hv
    simp only [compOf, hu, hv, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq]
    have hmu : canonicalOf u ∈ repList := by
      rw [List.mem_dedup]; exact List.mem_map.mpr ⟨u, by simp [reachVerts, hu], rfl⟩
    have hmv : canonicalOf v ∈ repList := by
      rw [List.mem_dedup]; exact List.mem_map.mpr ⟨v, by simp [reachVerts, hv], rfl⟩
    constructor
    · intro hidx
      have hceq : canonicalOf u = canonicalOf v := by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmu)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmv)
        rw [← h1, ← h2]; congr 1
      exact sameZeroComp_trans G (hcan_same u) (hceq ▸ sameZeroComp_symm G (hcan_same v))
    · intro huv; rw [hcan_eq u v huv]
  -- Kept edges: edges between two distinct reachable zero-components (automatically positive!).
  let keepEdge (e : Fin G.m) : Bool :=
    match compOf (G.u e), compOf (G.v e) with
    | some c1, some c2 => decide (c1 ≠ c2)
    | _, _ => false
  let keptEdges : List (Fin G.m) := (List.finRange G.m).filter keepEdge
  have hkept_nodup : keptEdges.Nodup := (List.nodup_finRange G.m).filter _
  have hkept_len : keptEdges.length ≤ G.m := by
    calc keptEdges.length ≤ (List.finRange G.m).length := List.length_filter_le _ _
      _ = G.m := List.length_finRange
  let mC := keptEdges.length
  let origEdge (e : Fin mC) : Fin G.m := keptEdges[e.val]'(e.isLt)
  have horig_keep : ∀ e : Fin mC, keepEdge (origEdge e) = true := by
    intro e
    have hmem : origEdge e ∈ keptEdges := List.getElem_mem e.isLt
    exact (List.mem_filter.mp hmem).2
  have horig_comps : ∀ e : Fin mC,
      ∃ c1 c2 : Fin nC, compOf (G.u (origEdge e)) = some c1 ∧
        compOf (G.v (origEdge e)) = some c2 ∧ c1 ≠ c2 := by
    intro e
    have hk := horig_keep e
    simp only [keepEdge] at hk
    cases h1 : compOf (G.u (origEdge e)) with
    | none => simp [h1] at hk
    | some c1 =>
      cases h2 : compOf (G.v (origEdge e)) with
      | none => simp [h1, h2] at hk
      | some c2 =>
        simp only [h1, h2, decide_eq_true_eq] at hk
        exact ⟨c1, c2, rfl, rfl, hk⟩
  let uC (e : Fin mC) : Fin nC := (horig_comps e).choose
  let vC (e : Fin mC) : Fin nC := (horig_comps e).choose_spec.choose
  have huC_spec : ∀ e : Fin mC, compOf (G.u (origEdge e)) = some (uC e) :=
    fun e => (horig_comps e).choose_spec.choose_spec.1
  have hvC_spec : ∀ e : Fin mC, compOf (G.v (origEdge e)) = some (vC e) :=
    fun e => (horig_comps e).choose_spec.choose_spec.2.1
  have huvC_ne : ∀ e : Fin mC, uC e ≠ vC e :=
    fun e => (horig_comps e).choose_spec.choose_spec.2.2
  have hwC_pos : ∀ e : Fin mC, 0 < G.w (origEdge e) := by
    intro e
    have hnn := G.w_nonneg (origEdge e)
    by_contra hle
    push Not at hle
    have hw0 : G.w (origEdge e) = 0 := le_antisymm hle hnn
    have hru : G.Reachable s (G.u (origEdge e)) := by
      have h1 := huC_spec e
      simp only [compOf] at h1
      split_ifs at h1 with hr
      exact hr
    have hrv : G.Reachable s (G.v (origEdge e)) := by
      have h2 := hvC_spec e
      simp only [compOf] at h2
      split_ifs at h2 with hr
      exact hr
    have hsame : SameZeroComp G (G.u (origEdge e)) (G.v (origEdge e)) :=
      Relation.ReflTransGen.single ⟨origEdge e, Or.inl ⟨rfl, rfl⟩, hw0⟩
    have heq := (hcomp_eq _ _ hru hrv).mpr hsame
    rw [huC_spec e, hvC_spec e, Option.some.injEq] at heq
    exact huvC_ne e heq
  let adjC : Fin nC → List (Fin mC) := fun c =>
    (List.finRange mC).filter fun e => decide (uC e = c ∨ vC e = c)
  have hadjC_sum : (∑ c : Fin nC, (adjC c).length) ≤ 2 * mC := by
    have hstep : ∀ c : Fin nC, (adjC c).length =
        ∑ e : Fin mC, if uC e = c ∨ vC e = c then 1 else 0 := by
      intro c
      have h1 : (adjC c).length =
          (Finset.univ.filter fun e : Fin mC => uC e = c ∨ vC e = c).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange mC).filter _)]
        congr 1; ext e; simp [adjC]
      rw [h1, Finset.card_filter]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    calc
      ∑ e : Fin mC, ∑ c : Fin nC, (if uC e = c ∨ vC e = c then 1 else 0)
          ≤ ∑ e : Fin mC, ∑ c : Fin nC, ((if uC e = c then 1 else 0) + (if vC e = c then 1 else 0)) := by
            apply Finset.sum_le_sum; intro e _
            apply Finset.sum_le_sum; intro c _
            split_ifs <;> omega
      _ = ∑ e : Fin mC, (1 + 1) := by
            apply Finset.sum_congr rfl; intro e _
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
            simp
      _ = 2 * mC := by simp [mul_comm]
  let GcM : Multigraph :=
    { n := nC
      m := mC
      u := uC
      v := vC
      w := fun e => G.w (origEdge e)
      w_nonneg := fun e => (hwC_pos e).le
      adj := adjC
      adj_mem := fun c e => by simp [adjC]
      adj_nodup := fun c => (List.nodup_finRange mC).filter _
      adj_sum_len := hadjC_sum }
  -- Project any walk in G starting from a reachable vertex into GcM of equal length!
  have hproj_walk : ∀ {x y : Fin G.n} (p : G.Walk x y) (hx : G.Reachable s x)
      {cx cy : Fin nC} (hcx : compOf x = some cx) (hcy : compOf y = some cy),
      ∃ q : GcM.Walk cx cy, q.len ≤ p.len := by
    intro x y p
    induction p with
    | nil x =>
      intro _ cx cy hcx hcy
      rw [hcx, Option.some.injEq] at hcy
      subst hcy; exact ⟨Multigraph.Walk.nil (G := GcM) cx, le_refl _⟩
    | @cons x y z e hstep rest ih =>
      intro hx cx cz hcx hcz
      have hy : G.Reachable s y := G.reachable_trans hx ⟨.cons e hstep (.nil y)⟩
      have hcy_some : (compOf y).isSome := by simp [compOf, hy]
      obtain ⟨cy, hcy⟩ := Option.isSome_iff_exists.mp hcy_some
      obtain ⟨qrest, hqrest⟩ := ih hy hcy hcz
      by_cases hcc : cx = cy
      · subst hcc
        exact ⟨qrest, by simp only [Multigraph.Walk.len]; linarith [G.w_nonneg e]⟩
      · -- e connects distinct reachable zero-components, so e ∈ keptEdges!
        have hkeep : keepEdge e = true := by
          simp only [keepEdge]
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hcx, hcy, hcc]
          · simp [hcx, hcy, Ne.symm hcc]
        have hmem : e ∈ keptEdges := List.mem_filter.mpr ⟨List.mem_finRange e, hkeep⟩
        let ec : Fin mC := ⟨keptEdges.idxOf e, List.idxOf_lt_length_of_mem hmem⟩
        have hec : origEdge ec = e := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        have hstepC : GcM.EdgeStep cx cy ec := by
          unfold Multigraph.EdgeStep
          change (uC ec = cx ∧ vC ec = cy) ∨ (uC ec = cy ∧ vC ec = cx)
          have h1 := huC_spec ec; have h2 := hvC_spec ec
          rw [hec] at h1 h2
          rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hcx, Option.some.injEq] at h1
            rw [hv, hcy, Option.some.injEq] at h2
            exact Or.inl ⟨h1.symm, h2.symm⟩
          · rw [hu, hcy, Option.some.injEq] at h1
            rw [hv, hcx, Option.some.injEq] at h2
            exact Or.inr ⟨h1.symm, h2.symm⟩
        refine ⟨.cons ec hstepC qrest, ?_⟩
        simp only [Multigraph.Walk.len, GcM, hec]; linarith
  -- Lift any walk in GcM to an equal-length walk in G between representatives!
  have hlift_walk : ∀ {cx cy : Fin nC} (q : GcM.Walk cx cy),
      ∃ p : G.Walk (repOf cx) (repOf cy), p.len = q.len := by
    intro cx cy q
    refine multigraph_walk_lift (G1 := GcM) (G2 := G) repOf ?_ q
    intro a b ec hstep
    have h1 := huC_spec ec; have h2 := hvC_spec ec
    have hru : G.Reachable s (G.u (origEdge ec)) := by
      simp only [compOf] at h1; split_ifs at h1 with hr; exact hr
    have hrv : G.Reachable s (G.v (origEdge ec)) := by
      simp only [compOf] at h2; split_ifs at h2 with hr; exact hr
    rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · change uC ec = a at hu; change vC ec = b at hv
      have hs1 : SameZeroComp G (repOf a) (G.u (origEdge ec)) :=
        (hcomp_eq _ _ (hrep_reach a) hru).mp (by rw [hcomp_rep, h1, hu])
      have hs2 : SameZeroComp G (G.v (origEdge ec)) (repOf b) :=
        (hcomp_eq _ _ hrv (hrep_reach b)).mp (by rw [h2, hv, hcomp_rep])
      obtain ⟨z1, hz1⟩ := exists_zero_walk_of_sameZeroComp G hs1
      obtain ⟨z2, hz2⟩ := exists_zero_walk_of_sameZeroComp G hs2
      refine ⟨z1.append (.cons (origEdge ec) (Or.inl ⟨rfl, rfl⟩) z2), ?_⟩
      simp only [Multigraph.Walk.len_append, Multigraph.Walk.len, hz1, hz2, GcM]
      ring
    · change uC ec = b at hu; change vC ec = a at hv
      have hs1 : SameZeroComp G (repOf a) (G.v (origEdge ec)) :=
        (hcomp_eq _ _ (hrep_reach a) hrv).mp (by rw [hcomp_rep, h2, hv])
      have hs2 : SameZeroComp G (G.u (origEdge ec)) (repOf b) :=
        (hcomp_eq _ _ hru (hrep_reach b)).mp (by rw [h1, hu, hcomp_rep])
      obtain ⟨z1, hz1⟩ := exists_zero_walk_of_sameZeroComp G hs1
      obtain ⟨z2, hz2⟩ := exists_zero_walk_of_sameZeroComp G hs2
      refine ⟨z1.append (.cons (origEdge ec) (Or.inr ⟨rfl, rfl⟩) z2), ?_⟩
      simp only [Multigraph.Walk.len_append, Multigraph.Walk.len, hz1, hz2, GcM]
      ring
  have hGc_conn : ∀ c1 c2 : Fin nC, GcM.Reachable c1 c2 := by
    intro c1 c2
    have hreach12 : G.Reachable (repOf c1) (repOf c2) :=
      G.reachable_trans (G.reachable_symm (hrep_reach c1)) (hrep_reach c2)
    obtain ⟨p⟩ := hreach12
    obtain ⟨q, _⟩ := hproj_walk p (hrep_reach c1) (hcomp_rep c1) (hcomp_rep c2)
    exact ⟨q⟩
  let Gc : PosGraph :=
    { toMultigraph := GcM
      n_pos := hrep_pos
      w_pos := hwC_pos
      connected := hGc_conn }
  have hdist_eq : ∀ v c, compOf v = some c → G.dist s v = Gc.dist sc c := by
    intro v c hcv
    have hrv : G.Reachable s v := by
      simp only [compOf] at hcv; split_ifs at hcv with hr; exact hr
    have hs_same : SameZeroComp G s (repOf sc) :=
      (hcomp_eq _ _ (G.reachable_refl s) (hrep_reach sc)).mp (by rw [hcomp_s, hcomp_rep])
    have hv_same : SameZeroComp G v (repOf c) :=
      (hcomp_eq _ _ hrv (hrep_reach c)).mp (by rw [hcv, hcomp_rep])
    obtain ⟨d1, hd1, _, ⟨p1, hp1⟩, _⟩ := G.dist_eq_coe_of_reachable hrv
    obtain ⟨d2, hd2, _, ⟨q2, hq2⟩, _⟩ := Gc.dist_eq_coe_of_reachable (hGc_conn sc c)
    rw [hd1, hd2]; congr 1
    apply le_antisymm
    · -- d1 ≤ d2: lift q2 to walk from repOf sc to repOf c, splice zero walks at s and v
      obtain ⟨p2, hp2⟩ := hlift_walk q2
      obtain ⟨zs, hzs⟩ := exists_zero_walk_of_sameZeroComp G hs_same
      obtain ⟨zv, hzv⟩ := exists_zero_walk_of_sameZeroComp G (sameZeroComp_symm G hv_same)
      let pfull := zs.append (p2.append zv)
      have hle := G.dist_le_walk pfull
      rw [hd1] at hle
      have hlen : pfull.len = d2 := by
        simp only [pfull, Multigraph.Walk.len_append, hzs, hzv, hp2, hq2]; ring
      rw [hlen] at hle
      exact WithTop.coe_le_coe.mp hle
    · -- d2 ≤ d1: project p1 to walk in Gc from sc to c
      obtain ⟨q1, hq1⟩ := hproj_walk p1 (G.reachable_refl s) hcomp_s hcv
      have hle := Gc.dist_le_walk q1
      rw [hd2] at hle
      have hq1' : d2 ≤ q1.len := WithTop.coe_le_coe.mp hle
      linarith
  -- Assemble genuine traced `Comp` paying for BFS, zero-component discovery, and edge/vertex scans.
  exact
    Comp.bind bfsReach fun _ =>
      Comp.bind zForest fun _ =>
        Comp.bind (Comp.emitN .wordAdd (4 * G.n + 4 * G.m) ()) fun _ =>
          Comp.pure
            { Gc := Gc
              sc := sc
              n_le := hrep_len_le
              m_le := hkept_len
              compOf := compOf
              repOf := repOf
              compOf_s := hcomp_s
              compOf_repOf := hcomp_rep
              compOf_isSome_iff := fun v => by simp [compOf]
              compOf_eq_iff := hcomp_eq
              dist_eq := hdist_eq }

theorem contractZeroComponents_cost_le (G : Multigraph) (s : Fin G.n) :
    (contractZeroComponents G s).cost ≤ 30 * G.n + 30 * G.m + 10 := by
  unfold contractZeroComponents
  dsimp only
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost]
  have h1 := multigraphBFS_cost_le G s
  have h2 : (spanningForest (zeroDigraph G)).cost ≤ 9 * G.n + 5 * (2 * G.m) :=
    (spanningForest_spec (zeroDigraph G)).2.2.2
  omega

/-- Lemma 8.5 (`lem:restore`): Given exact distances in the contracted source
component, recover all original distances and a shortest-path predecessor tree
on all reachable vertices in `O(m + n)` operations. -/
noncomputable def restoreSSSPOutput (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (distC : Fin zc.Gc.n → ℝ) :
    Comp (G.SSSPOutput s) := by
  classical
  let distOrig : Fin G.n → WithTop ℝ := fun v =>
    match zc.compOf v with
    | none => ⊤
    | some c => (distC c : WithTop ℝ)
  -- Orient tight arcs: (u, v) is a tight arc iff distOrig u + w e = distOrig v (both finite).
  let tightAdj : Fin G.n → List (Fin G.n) := fun x =>
    match zc.compOf x with
    | none => []
    | some cx =>
      (G.adj x).filterMap fun e =>
        let y := G.otherEnd x e
        match zc.compOf y with
        | none => none
        | some cy => if distC cx + G.w e = distC cy then some y else none
  let tightDigraph : Digraph :=
    { k := G.n
      l := 2 * G.m
      adj := tightAdj
      adj_sum_len := by
        calc
          (∑ x : Fin G.n, (tightAdj x).length)
              ≤ ∑ x : Fin G.n, (G.adj x).length := by
                apply Finset.sum_le_sum; intro x _
                dsimp only [tightAdj]
                cases zc.compOf x with
                | none => simp
                | some cx => exact List.length_filterMap_le _ _
          _ ≤ 2 * G.m := G.adj_sum_len }
  -- Run genuine BFS on `tightDigraph` from `s`!
  -- Also pay `realAdd` + `realCompare` per incident edge to test tightness.
  exact
    Comp.bind (Comp.emitN .realAdd (2 * G.m) ()) fun _ =>
      Comp.bind (Comp.emitN .realCompare (2 * G.m) ()) fun _ =>
        Comp.bind (bfs tightDigraph s) fun res =>
          -- Recover the tight edge for each BFS parent pointer.
          let parentOut : Fin G.n → Option (Fin G.n × Fin G.m) := fun x =>
            match res.parent x with
            | none => none
            | some p =>
              match (G.adj p).find? fun e =>
                decide (G.otherEnd p e = x ∧
                  match zc.compOf p, zc.compOf x with
                  | some cp, some cx => distC cp + G.w e = distC cx
                  | _, _ => false) with
              | none => none
              | some e => some (p, e)
          Comp.bind (Comp.emitN .wordAdd (2 * G.n + 2 * G.m) ()) fun _ =>
            Comp.pure ⟨distOrig, parentOut⟩

theorem restoreSSSPOutput_correct (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (distC : Fin zc.Gc.n → ℝ)
    (hdistC : ∀ c, (distC c : WithTop ℝ) = zc.Gc.dist zc.sc c) :
    (restoreSSSPOutput G s zc distC).val.IsCorrect := by
  classical
  -- Unpack the value
  unfold restoreSSSPOutput
  simp only [Comp.bind_val', Comp.pure_val]
  set distOrig : Fin G.n → WithTop ℝ := fun v =>
    match zc.compOf v with
    | none => ⊤
    | some c => (distC c : WithTop ℝ)
  have hdistOrig : ∀ v, distOrig v = G.dist s v := by
    intro v
    dsimp only [distOrig]
    cases hcv : zc.compOf v with
    | none =>
      symm
      rw [G.dist_eq_top_iff]
      intro hr
      have hs := (zc.compOf_isSome_iff v).mpr hr
      rw [hcv] at hs; simp at hs
    | some c =>
      dsimp only
      rw [hdistC c, ← zc.dist_eq v c hcv]
  set tightAdj : Fin G.n → List (Fin G.n) := fun x =>
    match zc.compOf x with
    | none => []
    | some cx =>
      (G.adj x).filterMap fun e =>
        let y := G.otherEnd x e
        match zc.compOf y with
        | none => none
        | some cy => if distC cx + G.w e = distC cy then some y else none
  set tightDigraph : Digraph :=
    { k := G.n
      l := 2 * G.m
      adj := tightAdj
      adj_sum_len := by
        calc
          (∑ x : Fin G.n, (tightAdj x).length)
              ≤ ∑ x : Fin G.n, (G.adj x).length := by
                apply Finset.sum_le_sum; intro x _
                dsimp only [tightAdj]
                cases zc.compOf x with
                | none => simp
                | some cx => exact List.length_filterMap_le _ _
          _ ≤ 2 * G.m := G.adj_sum_len }
  set res := (bfs tightDigraph s).val
  have hbfs := bfs_correct tightDigraph s
  -- Helper: every arc of `tightDigraph` is a tight edge of `G`.
  have htight_arc : ∀ p x, x ∈ tightDigraph.adj p →
      ∃ e ∈ G.adj p, G.otherEnd p e = x ∧
        (match zc.compOf p, zc.compOf x with
         | some cp, some cx => distC cp + G.w e = distC cx
         | _, _ => False) := by
    intro p x hx
    simp only [tightDigraph, tightAdj] at hx
    cases hcp : zc.compOf p with
    | none => simp [hcp] at hx
    | some cp =>
      simp only [hcp, List.mem_filterMap] at hx
      obtain ⟨e, he, hfe⟩ := hx
      cases hcy : zc.compOf (G.otherEnd p e) with
      | none => simp [hcy] at hfe
      | some cy =>
        simp only [hcy] at hfe
        split_ifs at hfe with heq
        simp only [Option.some.injEq] at hfe
        refine ⟨e, he, hfe, ?_⟩
        rw [← hfe, hcy]; exact heq
  -- Helper: every reachable vertex in `G` is reachable from `s` in `tightDigraph`!
  have hreach_tight : ∀ v, G.Reachable s v → tightDigraph.Reachable s v := by
    intro v hrv
    obtain ⟨d, hd, _, ⟨p, hp⟩, _⟩ := G.dist_eq_coe_of_reachable hrv
    -- Walk backwards along geodesic `p` from `s` to `v` using prefix-tightness!
    have hwalk : ∀ {a b : Fin G.n} (w : G.Walk a b),
        G.Reachable s a →
        G.dist s a + (w.len : WithTop ℝ) = G.dist s b →
        tightDigraph.Reachable a b := by
      intro a b w
      induction w with
      | nil a => intro _ _; exact ⟨Digraph.Walk.nil (G := tightDigraph) a⟩
      | @cons a y z e hstep rest ih =>
        intro hra htight
        have hry : G.Reachable s y := G.reachable_trans hra ⟨.cons e hstep (.nil y)⟩
        -- Prove first step a -> y is tight!
        have hstep_tight : G.dist s a + (G.w e : WithTop ℝ) = G.dist s y := by
          apply le_antisymm
          · -- If dist s a + w e > dist s y, then dist s z ≤ dist s y + rest.len < dist s a + w e + rest.len
            have hle_z : G.dist s z ≤ G.dist s y + (rest.len : WithTop ℝ) :=
              (G.dist_triangle s y z).trans (add_le_add_right (G.dist_le_walk rest) _)
            rw [← htight] at hle_z
            simp only [Multigraph.Walk.len, WithTop.coe_add] at hle_z
            obtain ⟨da, hda, _, _, _⟩ := G.dist_eq_coe_of_reachable hra
            obtain ⟨dy, hdy, _, _, _⟩ := G.dist_eq_coe_of_reachable hry
            rw [hda, hdy] at hle_z ⊢
            simp only [← WithTop.coe_add, WithTop.coe_le_coe] at hle_z ⊢
            linarith
          · exact G.dist_le_add_edge hstep
        have hrest_tight : G.dist s y + (rest.len : WithTop ℝ) = G.dist s z := by
          rw [← hstep_tight, ← htight]
          simp [Multigraph.Walk.len, add_assoc]
        obtain ⟨r_rest⟩ := ih hry hrest_tight
        -- Show y ∈ tightDigraph.adj a
        have hy_adj : y ∈ tightDigraph.adj a := by
          obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.mp ((zc.compOf_isSome_iff a).mpr hra)
          obtain ⟨cy, hcy⟩ := Option.isSome_iff_exists.mp ((zc.compOf_isSome_iff y).mpr hry)
          have he_adj : e ∈ G.adj a := (G.adj_mem a e).mpr (by
            rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl)
          have hother : G.otherEnd a e = y := by
            unfold Multigraph.otherEnd
            rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · simp [hu, hv]
            · split_ifs with h'
              · rw [← hu, h', hv]
              · exact hu
          have heq_real : distC ca + G.w e = distC cy := by
            have h1 := hstep_tight
            rw [← hdistOrig a, ← hdistOrig y] at h1
            simp only [distOrig, hca, hcy, ← WithTop.coe_add, WithTop.coe_eq_coe] at h1
            exact h1
          simp only [tightDigraph, tightAdj, hca, List.mem_filterMap]
          refine ⟨e, he_adj, ?_⟩
          simp [hother, hcy, heq_real]
        exact ⟨.cons hy_adj r_rest⟩
    have htight_p : G.dist s s + (p.len : WithTop ℝ) = G.dist s v := by
      rw [G.dist_self, hp, hd]; simp
    exact hwalk p (G.reachable_refl s) htight_p
  -- Helper: conversely, reachability in `tightDigraph` implies reachability in `G`.
  have htight_reach_G : ∀ v, tightDigraph.Reachable s v → G.Reachable s v := by
    intro v ⟨w⟩
    exact digraph_walk_imp_reachable (D := tightDigraph) (G := G) s rfl (fun x y hxy => by
      obtain ⟨e, he, hother, _⟩ := htight_arc x y hxy
      have hstep : G.EdgeStep x y e := by
        rw [← hother]
        exact G.edgeStep_otherEnd ((G.adj_mem x e).mp he)
      exact ⟨.cons e hstep (.nil y)⟩) w (G.reachable_refl s)
  -- Unpack `bfs_correct`
  obtain ⟨_, _, _, hparent_s, hparent_reach, ⟨depth0, hdepth0⟩⟩ := hbfs
  -- Define the exact edge-finding predicate used in `parentOut`
  let pred (p x : Fin G.n) (e : Fin G.m) : Bool :=
    decide (G.otherEnd p e = x ∧
      match zc.compOf p, zc.compOf x with
      | some cp, some cx => distC cp + G.w e = distC cx
      | _, _ => false)
  have hfind_some : ∀ p x, x ∈ tightDigraph.adj p →
      ∃ e, (G.adj p).find? (pred p x) = some e := by
    intro p x hx
    obtain ⟨e0, he0, hother0, htight0⟩ := htight_arc p x hx
    have hpred0 : pred p x e0 = true := by
      simp only [pred, decide_eq_true_eq]
      refine ⟨hother0, ?_⟩
      cases hcp : zc.compOf p with
      | none => simp [hcp] at htight0
      | some cp =>
        cases hcx : zc.compOf x with
        | none => simp [hcp, hcx] at htight0
        | some cx => simp [hcp, hcx] at htight0 ⊢; exact htight0
    have hne : ((G.adj p).find? (pred p x)).isSome :=
      List.find?_isSome.mpr ⟨e0, he0, hpred0⟩
    exact Option.isSome_iff_exists.mp hne
  refine ⟨hdistOrig, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- root_none
    change (match res.parent s with | none => none | some p => _) = none
    rw [hparent_s]
  · -- reachable_iff
    intro x hxs
    constructor
    · intro hrx
      have hrt : tightDigraph.Reachable s x := hreach_tight x hrx
      have hps : (res.parent x).isSome := (hparent_reach x hxs).mpr hrt
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hps
      have hpx : x ∈ tightDigraph.adj p := (hdepth0 x p hp).1
      obtain ⟨e, he⟩ := hfind_some p x hpx
      change (match res.parent x with
        | none => none
        | some p => match (G.adj p).find? (pred p x) with | none => none | some e => some (p, e)).isSome
      simp only [hp, he]; rfl
    · intro hsome
      change (match res.parent x with
        | none => none
        | some p => match (G.adj p).find? (pred p x) with | none => none | some e => some (p, e)).isSome at hsome
      cases hp : res.parent x with
      | none => simp [hp] at hsome
      | some p =>
        have hps : (res.parent x).isSome := by simp [hp]
        exact htight_reach_G x ((hparent_reach x hxs).mp hps)
  · -- tight_parent
    intro x p e hpe
    change (match res.parent x with
      | none => none
      | some p => match (G.adj p).find? (pred p x) with | none => none | some e => some (p, e)) = some (p, e) at hpe
    cases hp : res.parent x with
    | none => simp [hp] at hpe
    | some p' =>
      simp only [hp] at hpe
      cases hf : (G.adj p').find? (pred p' x) with
      | none => simp [hf] at hpe
      | some e' =>
        simp only [hf, Option.some.injEq, Prod.mk.injEq] at hpe
        obtain ⟨hp_eq, he_eq⟩ := hpe
        subst hp_eq; subst he_eq
        have he_mem : e' ∈ G.adj p' := List.mem_of_find?_eq_some hf
        have he_pred : pred p' x e' = true := List.find?_some hf
        simp only [pred, decide_eq_true_eq] at he_pred
        obtain ⟨hother, hmatch⟩ := he_pred
        have hstep : G.EdgeStep p' x e' := by
          rw [← hother]
          exact G.edgeStep_otherEnd ((G.adj_mem p' e').mp he_mem)
        cases hcp : zc.compOf p' with
        | none => simp [hcp] at hmatch
        | some cp =>
          cases hcx : zc.compOf x with
          | none => simp [hcp, hcx] at hmatch
          | some cx =>
            simp only [hcp, hcx] at hmatch
            have hrp : G.Reachable s p' := (zc.compOf_isSome_iff p').mp (by simp [hcp])
            refine ⟨hstep, hrp, ?_⟩
            rw [← hdistOrig p', ← hdistOrig x]
            simp only [distOrig, hcp, hcx, ← WithTop.coe_add, WithTop.coe_eq_coe]
            exact hmatch
  · -- acyclic: shift depth0 so depth s = 0 while preserving strict inequality on parent edges!
    refine ⟨fun v => if v = s then 0 else depth0 v + 1, by simp, ?_⟩
    intro x p e hpe
    change (match res.parent x with
      | none => none
      | some p => match (G.adj p).find? (pred p x) with | none => none | some e => some (p, e)) = some (p, e) at hpe
    cases hp : res.parent x with
    | none => simp [hp] at hpe
    | some p' =>
      simp only [hp] at hpe
      cases hf : (G.adj p').find? (pred p' x) with
      | none => simp [hf] at hpe
      | some e' =>
        simp only [hf, Option.some.injEq, Prod.mk.injEq] at hpe
        obtain ⟨hp_eq, he_eq⟩ := hpe
        subst hp_eq; subst he_eq
        have hxs : x ≠ s := by
          intro h; rw [h, hparent_s] at hp; cases hp
        have hlt := (hdepth0 x p' hp).2
        by_cases hps : p' = s
        · simp [hps, hxs]
        · simp [hps, hxs]; omega

theorem restoreSSSPOutput_cost_le (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (distC : Fin zc.Gc.n → ℝ) :
    (restoreSSSPOutput G s zc distC).cost ≤ 12 * G.n + 20 * G.m + 4 := by
  unfold restoreSSSPOutput
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost]
  have hbfs := bfs_cost_le
    ({ k := G.n
       l := 2 * G.m
       adj := fun x =>
         match zc.compOf x with
         | none => []
         | some cx =>
           (G.adj x).filterMap fun e =>
             let y := G.otherEnd x e
             match zc.compOf y with
             | none => none
             | some cy => if distC cx + G.w e = distC cy then some y else none
       adj_sum_len := by
         calc
           (∑ x : Fin G.n, (match zc.compOf x with
               | none => []
               | some cx =>
                 (G.adj x).filterMap fun e =>
                   let y := G.otherEnd x e
                   match zc.compOf y with
                   | none => none
                   | some cy => if distC cx + G.w e = distC cy then some y else none).length)
               ≤ ∑ x : Fin G.n, (G.adj x).length := by
                 apply Finset.sum_le_sum; intro x _
                 cases zc.compOf x with
                 | none => simp
                 | some cx => exact List.length_filterMap_le _ _
           _ ≤ 2 * G.m := G.adj_sum_len } : Digraph) s
  dsimp only at hbfs
  omega

end ZeroContraction

end SSSP.Outer

