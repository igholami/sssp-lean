import SSSP.Outer.ZeroContractionCore
import SSSP.Outer.StoredZeroContraction
import SSSP.Model.Graph
import SSSP.Model.CostModel
import SSSP.Primitives.SearchSelect
import SSSP.Local.OwnerDecomposition
import SSSP.Primitives.ComponentLabelRecovery
import Mathlib.Tactic

/-!
# Zero-Edge Component Contraction and Predecessor Tree Restoration (Section 8.3, Lemma 8.5)

Contracts zero-weight components using stored reachability, component-label,
projection, and retained-edge arrays, with the checked union-find bound
`O(m+n*tau n)`. It discards loops and restricts to the source component to yield
a connected positive-weight `PosGraph`, and proves
Lemma 8.5 (`lem:restore`): given exact distances on the contracted positive
component, all original distances and a valid acyclic shortest-path predecessor
tree on all reachable vertices are recovered in `O(m + n)` operations.
-/

set_option autoImplicit false

namespace SSSP.Outer

open SSSP.Model SSSP.Primitives SSSP.Local

section ZeroContraction

variable (G : Multigraph)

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

/-- Reference semantic contraction constructor. Its recorded budget is retained
for comparison; the public constructor below uses the stored implementation. -/
noncomputable def specContractZeroComponents (G : Multigraph) (s : Fin G.n) :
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

theorem specContractZeroComponents_cost_le (G : Multigraph) (s : Fin G.n) :
    (specContractZeroComponents G s).cost ≤ 30 * G.n + 30 * G.m + 10 := by
  unfold specContractZeroComponents
  dsimp only
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost]
  have h1 := multigraphBFS_cost_le G s
  have h2 : (spanningForest (zeroDigraph G)).cost ≤ 9 * G.n + 5 * (2 * G.m) :=
    (spanningForest_spec (zeroDigraph G)).2.2.2
  omega

/-- Contract the source component using retained partition and edge arrays.
Zero labels come from one shared traversal and a keyed word-minimum pass.
The sharper linear certificate is exposed by `LinearZeroContractionCost`. -/
noncomputable def contractZeroComponents (G : Multigraph) (s : Fin G.n) :
    Comp (ZeroContracted G s) := buildStoredZeroContraction G s

theorem contractZeroComponents_cost_le (G : Multigraph) (s : Fin G.n) :
    ((contractZeroComponents G s).cost : ℝ) ≤
      200*(G.m : ℝ)+200*(G.n : ℝ)*tau G.n+10 :=
  buildStoredZeroContraction_cost G s

/-- Lemma 8.5 (`lem:restore`): Given exact distances in the contracted source
component, recover all original distances and a shortest-path predecessor tree
on all reachable vertices in `O(m + n)` operations. -/
/- Restore finite source-component labels through the returned component map,
scan tight original arcs, recover their original identifiers in one pass, and
sum original weights down the returned BFS forest. -/
noncomputable def restoreSSSPOutput (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (distC : Fin zc.Gc.n → ℝ) :
    Comp (G.SSSPOutput s) :=
  let labelRun := loadComponentLabels zc.compOf distC
  let parentRun := buildTightParents G s labelRun.val
  let rank := tightRecoveryRank G s labelRun.val
  let orderRun := buildParentOrder parentRun.val.1.parent rank.val rank.property
  let sumRun := buildRootValues parentRun.val.1.parent orderRun.val
    (readRecoveredWeight G parentRun.val.2) readZeroRoot
  let distanceRun := packComponentDistances zc.compOf sumRun.val
  {val := ⟨distanceRun.val,parentRun.val.2⟩,
   trace := labelRun.trace ++ parentRun.trace ++ orderRun.trace ++ sumRun.trace ++ distanceRun.trace}

/-- The source-component cache contains exact finite labels wherever a source
path exists. Unreachable vertices carry an internal zero placeholder only. -/
theorem restoredComponentLabels_exact (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (distC : Fin zc.Gc.n → ℝ)
    (hdistC : ∀ c, (distC c : WithTop ℝ) = zc.Gc.dist zc.sc c) :
    ∀ v, G.Reachable s v →
      ((loadComponentLabels zc.compOf distC).val v : WithTop ℝ) = G.dist s v := by
  intro v hv
  rw [loadComponentLabels_val]
  cases he : zc.compOf v with
  | none =>
    have h := (zc.compOf_isSome_iff v).mpr hv
    rw [he] at h
    cases h
  | some c =>
    simp only [Option.elim_some]
    rw [hdistC c,← zc.dist_eq v c he]

theorem restoreSSSPOutput_correct (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (distC : Fin zc.Gc.n → ℝ)
    (hdistC : ∀ c, (distC c : WithTop ℝ) = zc.Gc.dist zc.sc c) :
    (restoreSSSPOutput G s zc distC).val.IsCorrect := by
  let labels := (loadComponentLabels zc.compOf distC).val
  let parents := (buildTightParents G s labels).val
  let rank := tightRecoveryRank G s labels
  let order := (buildParentOrder parents.1.parent rank.val rank.property).val
  let readWeight := readRecoveredWeight G parents.2
  let sums := (buildRootValues parents.1.parent order readWeight readZeroRoot).val
  have hd : ∀ v, G.Reachable s v → (labels v : WithTop ℝ) = G.dist s v :=
    restoredComponentLabels_exact G s zc distC hdistC
  have ht : G.IsShortestPathTree s parents.2 :=
    buildTightParents_tree_of_component_labels G s labels hd
  have hc := buildTightParents_correct G s labels
  have hproject : ∀ v, (parents.2 v).map Prod.fst = parents.1.parent v := hc.1
  have hrec : ∀ v, labels v = match parents.1.parent v with
      | none => (readZeroRoot v).val.2
      | some p => labels p + (readWeight v).val := by
    intro v
    cases hp : parents.1.parent v with
    | none =>
      have henone : parents.2 v = none := by
        have h := hproject v
        rw [hp] at h
        cases he : parents.2 v with
        | none => rfl
        | some pe => rw [he] at h; cases h
      by_cases hv : G.Reachable s v
      · have hvs : v=s := by
          by_contra hne
          have h := (ht.reachable_iff v hne).mp hv
          rw [henone] at h
          cases h
        subst v
        have h0 := hd s (G.reachable_refl s)
        rw [G.dist_self] at h0
        exact WithTop.coe_inj.mp h0
      · have hn : zc.compOf v = none := by
          cases he : zc.compOf v with
          | none => rfl
          | some c =>
            have hh := (zc.compOf_isSome_iff v).mp (by rw [he]; trivial)
            exact False.elim (hv hh)
        change (loadComponentLabels zc.compOf distC).val v = 0
        rw [loadComponentLabels_val,hn]
        rfl
    | some p =>
      have heq := hproject v
      rw [hp] at heq
      cases he : parents.2 v with
      | none => rw [he] at heq; cases heq
      | some pe =>
        rw [he] at heq
        have hpe : pe.1=p := Option.some.inj heq
        have hweight : (readWeight v).val = G.w pe.2 := by
          simp [readWeight,readRecoveredWeight,Comp.bind_val',Comp.emit_val,he]
        rw [hweight,← hpe]
        exact (hc.2.2.1 v pe.1 pe.2 he).2.symm
  have hs : ∀ v, (sums v).2=labels v :=
    buildRootValues_distance_correct parents.1.parent order readWeight readZeroRoot labels (by
      intro v
      cases hp : parents.1.parent v <;> simpa only [hp,readZeroRoot_val] using hrec v)
  change (∀ v, (packComponentDistances zc.compOf sums).val v=G.dist s v) ∧ _
  refine ⟨?_,ht⟩
  intro v
  rw [packComponentDistances_val]
  cases he : zc.compOf v with
  | none =>
    simp only [Option.elim_none]
    symm
    rw [G.dist_eq_top_iff]
    intro hv
    have hh := (zc.compOf_isSome_iff v).mpr hv
    rw [he] at hh
    cases hh
  | some c =>
    simp only [Option.elim_some,hs v]
    have hv : G.Reachable s v := (zc.compOf_isSome_iff v).mp (by rw [he]; trivial)
    exact hd v hv

/-- All scans and parent-first original-weight sums are charged explicitly. -/
theorem restoreSSSPOutput_cost_le (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (distC : Fin zc.Gc.n → ℝ) :
    (restoreSSSPOutput G s zc distC).cost ≤ 100*G.n+100*G.m+10 := by
  let labels := (loadComponentLabels zc.compOf distC).val
  let parents := (buildTightParents G s labels).val
  let rank := tightRecoveryRank G s labels
  let order := (buildParentOrder parents.1.parent rank.val rank.property).val
  let sums := (buildRootValues parents.1.parent order (readRecoveredWeight G parents.2) readZeroRoot).val
  have hl:=loadComponentLabels_cost zc.compOf distC
  have hp:=buildTightParents_cost G s labels
  have ho:=buildParentOrder_cost parents.1.parent rank.val rank.property
  have hs:=buildRootValues_cost parents.1.parent order (readRecoveredWeight G parents.2) readZeroRoot
    2 1 (readRecoveredWeight_cost G parents.2) (by intro v; exact le_rfl)
  have hd:=packComponentDistances_cost zc.compOf sums
  change ((loadComponentLabels zc.compOf distC).trace ++ (buildTightParents G s labels).trace ++
    (buildParentOrder parents.1.parent rank.val rank.property).trace ++
    (buildRootValues parents.1.parent order (readRecoveredWeight G parents.2) readZeroRoot).trace ++
    (packComponentDistances zc.compOf sums).trace).length ≤ _
  simp only [List.length_append]
  change (loadComponentLabels zc.compOf distC).cost+(buildTightParents G s labels).cost+
    (buildParentOrder parents.1.parent rank.val rank.property).cost+
    (buildRootValues parents.1.parent order (readRecoveredWeight G parents.2) readZeroRoot).cost+
    (packComponentDistances zc.compOf sums).cost ≤ _
  omega

end ZeroContraction

end SSSP.Outer
