import SSSP.Routing.FRTSeparation
import SSSP.Routing.PermutationCache
import SSSP.Model.Graph
import Mathlib.Tactic

/-!
# Pruned Multi-Center Dijkstra and Lemma 6.6 (`lem:record-min`)

Formalizes `recordMinCount`, `prunedMultiDijkstra`, `assignCentersScale`,
**Lemma 6.6 (`lem_record_min`)**, and power-of-two graph scaling (`scaleGraphPow2`).
-/

set_option autoImplicit false

namespace SSSP.Routing

open SSSP.Model SSSP.Primitives
open scoped Classical

/-! ## Section 6: Pruned Multi-Center Dijkstra and Lemma 6.6 (`lem:record-min`) -/

/-- Number of strict record-minimum distance improvements at vertex `u` within radius `R`
along permutation `π`. -/
noncomputable def recordMinCount {v : ℕ} (dist : Fin v → Fin v → WithTop ℝ)
    (R : ℝ) (π : Equiv.Perm (Fin v)) (u : Fin v) : ℕ :=
  (Finset.univ.filter fun k : Fin v =>
    dist (π k) u ≤ (R : WithTop ℝ) ∧
    ∀ j : Fin v, j.val < k.val → dist (π k) u < dist (π j) u).card

/-- Expected record-minimum count at a fixed vertex `u` over uniform `π : Equiv.Perm (Fin v)`
is at most `H_v`. -/
theorem avg_recordMinCount_le {v : ℕ} (dist : Fin v → Fin v → WithTop ℝ)
    (R : ℝ) (u : Fin v) :
    (∑ π : Equiv.Perm (Fin v), (recordMinCount dist R π u : ℝ)) /
      (Fintype.card (Equiv.Perm (Fin v)) : ℝ) ≤ harmonicReal v := by
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin v)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin v)))
  rw [div_le_iff₀ hP_pos]
  calc ∑ π : Equiv.Perm (Fin v), (recordMinCount dist R π u : ℝ)
      = ∑ π : Equiv.Perm (Fin v), ∑ k : Fin v,
          if dist (π k) u ≤ (R : WithTop ℝ) ∧
             ∀ j : Fin v, j.val < k.val → dist (π k) u < dist (π j) u
          then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun π _ => ?_
        unfold recordMinCount; rw [Finset.sum_boole]
    _ = ∑ k : Fin v, ∑ π : Equiv.Perm (Fin v),
          if dist (π k) u ≤ (R : WithTop ℝ) ∧
             ∀ j : Fin v, j.val < k.val → dist (π k) u < dist (π j) u
          then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ k : Fin v, ∑ π : Equiv.Perm (Fin v),
          if ∀ j : Fin v, j.val < k.val → dist (π k) u < dist (π j) u
          then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun π _ => ?_
        split_ifs <;> norm_num
        rename_i h1 h2; exact absurd h1.2 h2
    _ ≤ ∑ k : Fin v, (Fintype.card (Equiv.Perm (Fin v)) : ℝ) / ((k.val : ℝ) + 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.sum_boole, le_div_iff₀ (by positivity), mul_comm]
        exact_mod_cast card_perm_strict_min_le (fun c => dist c u) k
    _ = harmonicReal v * (Fintype.card (Equiv.Perm (Fin v)) : ℝ) := by
        unfold harmonicReal
        rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) v, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring

/-- State of pruned multi-center Dijkstra with timestamps across centers on `Q`. -/
private structure PrunedState (Q : Multigraph) where
  best : Fin Q.n → WithTop ℝ
  label : Fin Q.n → Option (Fin Q.n)
  stamp : Fin Q.n → ℕ
  tent : Fin Q.n → WithTop ℝ
  settled : Fin Q.n → Bool

private def prunedInit (Q : Multigraph) : PrunedState Q where
  best := fun _ => ⊤
  label := fun _ => none
  stamp := fun _ => 0
  tent := fun _ => ⊤
  settled := fun _ => false

/-- Relax incident edges of settled improving vertex `u` during timestamp `ts`. -/
private noncomputable def prunedRelax (Q : Multigraph) (ts : ℕ) (R : ℝ)
    (u : Fin Q.n) (du : ℝ) (st : PrunedState Q) (h : BinaryMinHeap Q.n) :
    List (Fin Q.m) → Comp (PrunedState Q × BinaryMinHeap Q.n)
  | [] => Comp.pure (st, h)
  | e :: es =>
    let w := Q.otherEnd u e
    Comp.bind (Comp.realAdd du (Q.w e)) fun cand =>
    Comp.bind (Comp.realLe cand R) fun inRad =>
      if inRad then
        Comp.bind (Comp.emitN .arrayRead 3 (st.stamp w, st.settled w, st.tent w)) fun cur =>
          if cur.1 = ts then
            if cur.2.1 then
              prunedRelax Q ts R u du st h es
            else
              Comp.bind (wtLt (cand : WithTop ℝ) cur.2.2) fun better =>
                if better then
                  Comp.bind (Comp.emit .arrayWrite { st with tent := Function.update st.tent w (cand : WithTop ℝ) }) fun st1 =>
                  Comp.bind (heapDecreaseKey h w cand) fun h1 =>
                    prunedRelax Q ts R u du st1 h1 es
                else
                  prunedRelax Q ts R u du st h es
          else
            Comp.bind (Comp.emitN .arrayWrite 3
              { st with
                stamp := Function.update st.stamp w ts
                tent := Function.update st.tent w (cand : WithTop ℝ)
                settled := Function.update st.settled w false }) fun st1 =>
            Comp.bind (heapInsert h w cand) fun h1 =>
              prunedRelax Q ts R u du st1 h1 es
      else
        prunedRelax Q ts R u du st h es

/-- Main extraction loop for one pruned Dijkstra search from center `c` at timestamp `ts`. -/
private noncomputable def prunedSearchLoop (Q : Multigraph) (c : Fin Q.n) (ts : ℕ) (R : ℝ) :
    ℕ → PrunedState Q → BinaryMinHeap Q.n → Comp (PrunedState Q)
  | 0, st, _ => Comp.pure st
  | fuel + 1, st, h =>
    Comp.bind (heapExtractMin h) fun res =>
      match res.1 with
      | none => Comp.pure st
      | some (u, du) =>
        Comp.bind (Comp.emit .arrayWrite { st with settled := Function.update st.settled u true }) fun st1 =>
        Comp.bind (wtLt (du : WithTop ℝ) (st1.best u)) fun improves =>
          if improves then
            let lbl' := match st1.label u with
              | none => Function.update st1.label u (some c)
              | some _ => st1.label
            Comp.bind (Comp.emitN .arrayWrite 2
              { st1 with best := Function.update st1.best u (du : WithTop ℝ), label := lbl' }) fun st2 =>
            Comp.bind (prunedRelax Q ts R u du st2 res.2 (Q.adj u)) fun res2 =>
              prunedSearchLoop Q c ts R fuel res2.1 res2.2
          else
            prunedSearchLoop Q c ts R fuel st1 res.2

/-- Run one pruned search from center `c` with timestamp `ts`. -/
private noncomputable def prunedOneCenter (Q : Multigraph) (c : Fin Q.n) (ts : ℕ) (R : ℝ)
    (st : PrunedState Q) : Comp (PrunedState Q) :=
  Comp.bind (Comp.emitN .arrayWrite 3
    { st with
      stamp := Function.update st.stamp c ts
      tent := Function.update st.tent c (0 : ℝ)
      settled := Function.update st.settled c false }) fun st0 =>
  Comp.bind (heapInsert (heapEmpty Q.n) c 0) fun h0 =>
    prunedSearchLoop Q c ts R Q.n st0 h0

/-- Run pruned searches for centers `π 0, π 1, ..., π (k - 1)` in order. -/
private noncomputable def prunedCentersLoop (Q : Multigraph) (R : ℝ) (π : Equiv.Perm (Fin Q.n)) :
    (k : ℕ) → k ≤ Q.n → PrunedState Q → Comp (PrunedState Q)
  | 0, _, st => Comp.pure st
  | k + 1, hk, st =>
    Comp.bind (prunedCentersLoop Q R π k (by omega) st) fun st1 =>
      prunedOneCenter Q (π ⟨k, hk⟩) (k + 1) R st1

/-- **Pruned Multi-Center Dijkstra (Section 6.2 / Lemma 6.6)**:
Assigns every vertex `x : Fin Q.n` its exact first covering center within radius `R`
under permutation `π`. -/
noncomputable def prunedMultiDijkstra (Q : Multigraph) (R : ℝ) (_hR : 0 ≤ R)
    (π : Equiv.Perm (Fin Q.n)) : Comp (Fin Q.n → Fin Q.n) :=
  Comp.bind (Comp.emitN .arrayWrite (5 * Q.n) (prunedInit Q)) fun st0 =>
  Comp.bind (prunedCentersLoop Q R π Q.n (le_refl Q.n) st0) fun stf =>
    Comp.emitN .arrayRead Q.n (fun x => (stf.label x).getD x)

/-- Effective tentative distance at timestamp `ts`. -/
private def effTent {Q : Multigraph} (ts : ℕ) (st : PrunedState Q) (v : Fin Q.n) : WithTop ℝ :=
  if st.stamp v = ts then st.tent v else ⊤

/-- Effective settled flag at timestamp `ts`. -/
private def effSettled {Q : Multigraph} (ts : ℕ) (st : PrunedState Q) (v : Fin Q.n) : Bool :=
  st.stamp v == ts && st.settled v

/-- Prefix-closure of strict improvement along shortest paths (Lemma 6.6 core argument). -/
private theorem improve_prefix_closed {Q : Multigraph} {c : Fin Q.n} {R : ℝ}
    {best0 : Fin Q.n → WithTop ℝ}
    (hbest_tri : ∀ x y : Fin Q.n, best0 x + Q.dist x y ≤ (R : WithTop ℝ) → best0 y ≤ best0 x + Q.dist x y)
    {z : Fin Q.n} (hz_R : Q.dist c z ≤ (R : WithTop ℝ)) (hz_imp : Q.dist c z < best0 z)
    {p : Q.Walk c z} (hp_opt : (p.len : WithTop ℝ) = Q.dist c z) :
    ∀ x ∈ p.support, Q.dist c x ≤ (R : WithTop ℝ) ∧ Q.dist c x < best0 x := by
  have hsplit : ∀ {a b : Fin Q.n} (q : Q.Walk a b) (x : Fin Q.n), x ∈ q.support →
      Q.dist a x + Q.dist x b ≤ (q.len : WithTop ℝ) := by
    intro a b q x
    induction q with
    | nil u =>
      intro hx; simp only [Multigraph.Walk.support, List.mem_singleton] at hx
      subst hx; simp [Multigraph.Walk.len, Q.dist_self]
    | @cons a u b e hstep rest ih =>
      intro hx
      simp only [Multigraph.Walk.support, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rw [Q.dist_self]
        simpa using Q.dist_le_walk (.cons e hstep rest)
      · have hih := ih hx'
        have hed : Q.dist a u ≤ (Q.w e : WithTop ℝ) := by
          have := Q.dist_le_walk (.cons e hstep (.nil u))
          simpa [Multigraph.Walk.len] using this
        calc Q.dist a x + Q.dist x b
            ≤ (Q.dist a u + Q.dist u x) + Q.dist x b := add_le_add (Q.dist_triangle a u x) (le_refl _)
          _ = Q.dist a u + (Q.dist u x + Q.dist x b) := add_assoc _ _ _
          _ ≤ (Q.w e : WithTop ℝ) + (rest.len : WithTop ℝ) := add_le_add hed hih
          _ = ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) := by
              rw [← WithTop.coe_add]; rfl
  intro x hx
  have hle := (hsplit p x hx).trans hp_opt.le
  have hnn_xz : (0 : WithTop ℝ) ≤ Q.dist x z := by
    by_cases hr : Q.Reachable x z
    · obtain ⟨d, hd, hd0, _, _⟩ := Q.dist_eq_coe_of_reachable hr
      rw [hd]; exact WithTop.coe_le_coe.mpr hd0
    · rw [(Q.dist_eq_top_iff x z).mpr hr]; exact le_top
  refine ⟨le_trans (le_add_of_nonneg_right hnn_xz) (hle.trans hz_R), ?_⟩
  by_contra hnot
  push Not at hnot
  have hsum_le : best0 x + Q.dist x z ≤ Q.dist c z :=
    (add_le_add hnot (le_refl _)).trans hle
  have hbad : best0 z ≤ Q.dist c z :=
    (hbest_tri x z (hsum_le.trans hz_R)).trans hsum_le
  exact not_lt_of_ge hbad hz_imp

/-- Walk crossing lemma specialized to pruned searches with radius cutoff `R`:
if every settled vertex on `p : Q.Walk a z` relaxed all incident edges within radius `R`,
and `effTent ts st a + p.len ≤ R` with `z` unsettled, then some unsettled vertex `w` on `p`
satisfies `effTent ts st w ≤ effTent ts st a + p.len`. -/
private theorem pruned_walk_crossing (Q : Multigraph) (ts : ℕ) (R : ℝ)
    (st : PrunedState Q) :
    ∀ {a z : Fin Q.n} (p : Q.Walk a z),
      (∀ u ∈ p.support, effSettled ts st u = true →
        ∀ e ∈ Q.adj u, effTent ts st u + (Q.w e : WithTop ℝ) ≤ (R : WithTop ℝ) →
          effTent ts st (Q.otherEnd u e) ≤ effTent ts st u + (Q.w e : WithTop ℝ)) →
      effTent ts st a + (p.len : WithTop ℝ) ≤ (R : WithTop ℝ) →
      effSettled ts st z = false →
      ∃ w : Fin Q.n, effSettled ts st w = false ∧
        effTent ts st w ≤ effTent ts st a + (p.len : WithTop ℝ) := by
  intro a z p
  induction p with
  | nil u =>
    intro _ _ huF
    refine ⟨u, huF, ?_⟩
    simp [Multigraph.Walk.len]
  | @cons a b z e hstep rest ih =>
    intro hrel hR hzF
    by_cases ha : effSettled ts st a = false
    · refine ⟨a, ha, ?_⟩
      have hlen_nn : (0 : WithTop ℝ) ≤ ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (Multigraph.Walk.len_nonneg _)
      exact le_add_of_nonneg_right hlen_nn
    · have haT : effSettled ts st a = true := by cases h : effSettled ts st a <;> simp_all
      have he_adj : e ∈ Q.adj a := (Q.adj_mem a e).mpr (by
        rcases hstep with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2)
      have hoth : Q.otherEnd a e = b := by
        unfold Multigraph.otherEnd
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · by_cases hu : Q.u e = a
          · simp only [hu, ↓reduceIte]; rw [h2, ← hu, h1]
          · simp only [hu, ↓reduceIte]; exact h1
      have hrest_nn : (0 : WithTop ℝ) ≤ (rest.len : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr rest.len_nonneg
      have hstep_R : effTent ts st a + (Q.w e : WithTop ℝ) ≤ (R : WithTop ℝ) := by
        have h1 : effTent ts st a + (Q.w e : WithTop ℝ) ≤
            effTent ts st a + (Q.w e : WithTop ℝ) + (rest.len : WithTop ℝ) :=
          le_add_of_nonneg_right hrest_nn
        have h2 : effTent ts st a + (Q.w e : WithTop ℝ) + (rest.len : WithTop ℝ) =
            effTent ts st a + ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) := by
          rw [add_assoc, ← WithTop.coe_add]; rfl
        exact (h1.trans h2.le).trans hR
      have hb_le : effTent ts st b ≤ effTent ts st a + (Q.w e : WithTop ℝ) := by
        rw [← hoth]
        exact hrel a (by simp [Multigraph.Walk.support]) haT e he_adj hstep_R
      have hrest_R : effTent ts st b + (rest.len : WithTop ℝ) ≤ (R : WithTop ℝ) := by
        calc effTent ts st b + (rest.len : WithTop ℝ)
            ≤ (effTent ts st a + (Q.w e : WithTop ℝ)) + (rest.len : WithTop ℝ) :=
              add_le_add hb_le (le_refl _)
          _ = effTent ts st a + ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) := by
              rw [add_assoc, ← WithTop.coe_add]; rfl
          _ ≤ (R : WithTop ℝ) := hR
      have hrel_rest : ∀ u ∈ rest.support, effSettled ts st u = true →
          ∀ e' ∈ Q.adj u, effTent ts st u + (Q.w e' : WithTop ℝ) ≤ (R : WithTop ℝ) →
            effTent ts st (Q.otherEnd u e') ≤ effTent ts st u + (Q.w e' : WithTop ℝ) :=
        fun u hu => hrel u (List.mem_cons_of_mem _ hu)
      obtain ⟨w, hwF, hw_le⟩ := ih hrel_rest hrest_R hzF
      refine ⟨w, hwF, ?_⟩
      calc effTent ts st w ≤ effTent ts st b + (rest.len : WithTop ℝ) := hw_le
        _ ≤ (effTent ts st a + (Q.w e : WithTop ℝ)) + (rest.len : WithTop ℝ) := add_le_add hb_le (le_refl _)
        _ = effTent ts st a + ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) := by
            rw [add_assoc, ← WithTop.coe_add]; rfl

/-- Exact invariant of a single pruned search from center `c` at timestamp `ts` with radius `R`,
relative to the pre-search `best0` and `label0`. -/
private structure PrunedSearchInv (Q : Multigraph) (c : Fin Q.n) (ts : ℕ) (R : ℝ)
    (best0 : Fin Q.n → WithTop ℝ) (label0 : Fin Q.n → Option (Fin Q.n))
    (st : PrunedState Q) (h : BinaryMinHeap Q.n) : Prop where
  stamp_le : ∀ v, st.stamp v ≤ ts
  tent_c : effTent ts st c = (0 : ℝ)
  tent_ge : ∀ v, Q.dist c v ≤ effTent ts st v
  tent_le_R : ∀ v, st.stamp v = ts → st.tent v ≤ (R : WithTop ℝ)
  settled_le_unsettled : ∀ a b, effSettled ts st a = true → effSettled ts st b = false →
    effTent ts st a ≤ effTent ts st b
  settled_imp_exact : ∀ v, effSettled ts st v = true →
    Q.dist c v ≤ (R : WithTop ℝ) → Q.dist c v < best0 v →
    effTent ts st v = Q.dist c v ∧
    st.best v = Q.dist c v ∧
    st.label v = (match label0 v with | none => some c | some old => some old) ∧
    ∀ e ∈ Q.adj v, effTent ts st v + (Q.w e : WithTop ℝ) ≤ (R : WithTop ℝ) →
      effTent ts st (Q.otherEnd v e) ≤ effTent ts st v + (Q.w e : WithTop ℝ)
  best_other : ∀ v, (effSettled ts st v = false ∨ ¬ (Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < best0 v)) →
    st.best v = best0 v ∧ st.label v = label0 v
  heap_inv : HeapInv h
  heap_mem : ∀ v, (h.pos v).isSome ↔ st.stamp v = ts ∧ st.settled v = false
  heap_key : ∀ v i, h.pos v = some i → st.tent v = (h.key i : WithTop ℝ)

/-- Remaining improving vertices (weighted by `1 + deg u`) not yet settled at timestamp `ts`. -/
private noncomputable def remImprove {Q : Multigraph} (c : Fin Q.n) (ts : ℕ) (R : ℝ)
    (best0 : Fin Q.n → WithTop ℝ) (st : PrunedState Q) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun v : Fin Q.n =>
    Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < best0 v ∧ effSettled ts st v = false),
    (1 + (Q.adj u).length)

/-- Number of vertices NOT yet settled at timestamp `ts`. -/
private def remUnsettled {Q : Multigraph} (ts : ℕ) (st : PrunedState Q) : ℕ :=
  (Finset.univ.filter (fun v : Fin Q.n => effSettled ts st v = false)).card

private theorem effSettled_true_iff {Q : Multigraph} {ts : ℕ} {st : PrunedState Q} {v : Fin Q.n} :
    effSettled ts st v = true ↔ st.stamp v = ts ∧ st.settled v = true := by
  simp [effSettled]

private theorem effSettled_false_iff {Q : Multigraph} {ts : ℕ} {st : PrunedState Q} {v : Fin Q.n} :
    effSettled ts st v = false ↔ st.stamp v ≠ ts ∨ st.settled v = false := by
  unfold effSettled
  cases h1 : (st.stamp v == ts) <;> cases h2 : st.settled v <;> simp_all

private theorem prunedRelax_spec {Q : Multigraph} {c : Fin Q.n} {ts : ℕ} {R : ℝ}
    {best0 : Fin Q.n → WithTop ℝ} {label0 : Fin Q.n → Option (Fin Q.n)}
    {u : Fin Q.n} {du : ℝ}
    (hu_dist : (du : WithTop ℝ) = Q.dist c u) :
    ∀ (es : List (Fin Q.m)) (st : PrunedState Q) (h : BinaryMinHeap Q.n),
      st.stamp u = ts → st.settled u = true →
      st.tent u = (du : WithTop ℝ) →
      (∀ v, st.stamp v ≤ ts) →
      effTent ts st c = (0 : ℝ) →
      (∀ v, Q.dist c v ≤ effTent ts st v) →
      (∀ v, st.stamp v = ts → st.tent v ≤ (R : WithTop ℝ)) →
      (∀ a, effSettled ts st a = true → effTent ts st a ≤ (du : WithTop ℝ)) →
      (∀ a b, effSettled ts st a = true → effSettled ts st b = false → effTent ts st a ≤ effTent ts st b) →
      (∀ v, effSettled ts st v = true → v ≠ u →
        Q.dist c v ≤ (R : WithTop ℝ) → Q.dist c v < best0 v →
        effTent ts st v = Q.dist c v ∧
        st.best v = Q.dist c v ∧
        st.label v = (match label0 v with | none => some c | some old => some old) ∧
        ∀ e ∈ Q.adj v, effTent ts st v + (Q.w e : WithTop ℝ) ≤ (R : WithTop ℝ) →
          effTent ts st (Q.otherEnd v e) ≤ effTent ts st v + (Q.w e : WithTop ℝ)) →
      HeapInv h →
      (∀ v, (h.pos v).isSome ↔ st.stamp v = ts ∧ st.settled v = false) →
      (∀ v i, h.pos v = some i → st.tent v = (h.key i : WithTop ℝ)) →
      (∀ e ∈ es, e ∈ Q.adj u) →
      let res := (prunedRelax Q ts R u du st h es).val
      res.1.best = st.best ∧
      res.1.label = st.label ∧
      (∀ v, effSettled ts res.1 v = effSettled ts st v) ∧
      (∀ v, res.1.stamp v ≤ ts) ∧
      effTent ts res.1 c = (0 : ℝ) ∧
      (∀ v, Q.dist c v ≤ effTent ts res.1 v) ∧
      (∀ v, res.1.stamp v = ts → res.1.tent v ≤ (R : WithTop ℝ)) ∧
      (∀ v, effTent ts res.1 v ≤ effTent ts st v) ∧
      (∀ v, effSettled ts st v = true → effTent ts res.1 v = effTent ts st v) ∧
      (∀ a b, effSettled ts res.1 a = true → effSettled ts res.1 b = false →
        effTent ts res.1 a ≤ effTent ts res.1 b) ∧
      (∀ v, effSettled ts res.1 v = true → v ≠ u →
        Q.dist c v ≤ (R : WithTop ℝ) → Q.dist c v < best0 v →
        effTent ts res.1 v = Q.dist c v ∧
        res.1.best v = Q.dist c v ∧
        res.1.label v = (match label0 v with | none => some c | some old => some old) ∧
        ∀ e ∈ Q.adj v, effTent ts res.1 v + (Q.w e : WithTop ℝ) ≤ (R : WithTop ℝ) →
          effTent ts res.1 (Q.otherEnd v e) ≤ effTent ts res.1 v + (Q.w e : WithTop ℝ)) ∧
      HeapInv res.2 ∧
      (∀ v, (res.2.pos v).isSome ↔ res.1.stamp v = ts ∧ res.1.settled v = false) ∧
      (∀ v i, res.2.pos v = some i → res.1.tent v = (res.2.key i : WithTop ℝ)) ∧
      (∀ e ∈ es, (du : WithTop ℝ) + (Q.w e : WithTop ℝ) ≤ (R : WithTop ℝ) →
        effTent ts res.1 (Q.otherEnd u e) ≤ (du : WithTop ℝ) + (Q.w e : WithTop ℝ)) ∧
      res.2.size ≤ h.size + es.length ∧
      (prunedRelax Q ts R u du st h es).cost ≤ es.length * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) := by
  intro es
  induction es with
  | nil =>
    intro st h _ _ _ hst htc hge hleR _ hslu hset hh hmem hkey _
    dsimp only [prunedRelax, Comp.pure_val, Comp.pure_cost]
    exact ⟨rfl, rfl, fun _ => rfl, hst, htc, hge, hleR, fun _ => le_refl _, fun _ _ => rfl,
      hslu, hset, hh, hmem, hkey, fun _ hm => absurd hm List.not_mem_nil, by simp, by simp⟩
  | cons e rest ih =>
    intro st h hust hus hut hst htc hge hleR hsdu hslu hset hh hmem hkey hes
    have he_adj : e ∈ Q.adj u := hes e (List.mem_cons_self ..)
    have hrest_adj : ∀ e' ∈ rest, e' ∈ Q.adj u := fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    set w := Q.otherEnd u e
    set cand := du + Q.w e
    have hdu_le_cand : (du : WithTop ℝ) ≤ (cand : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (by linarith [Q.w_nonneg e])
    have hstep_uw : Q.EdgeStep u w e := Q.edgeStep_otherEnd ((Q.adj_mem u e).mp he_adj)
    have hdist_w : Q.dist c w ≤ (cand : WithTop ℝ) := by
      have h1 := Q.dist_le_add_edge (s := c) hstep_uw
      rw [← hu_dist, ← WithTop.coe_add] at h1
      exact h1
    have hcand_eq : (cand : WithTop ℝ) = (du : WithTop ℝ) + (Q.w e : WithTop ℝ) := by
      rw [← WithTop.coe_add]
    unfold prunedRelax
    simp only [Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost,
      Comp.realLe_cost, List.length_cons]
    by_cases hcandR : cand ≤ R
    · have hdecR : (Comp.realLe (du + Q.w e) R).val = true := by
        unfold Comp.realLe; simp [cand] at hcandR; simp [hcandR]
      simp only [hdecR, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
      by_cases hts : st.stamp w = ts
      · have hts' : st.stamp (Q.otherEnd u e) = ts := hts
        simp only [hts', ↓reduceIte]
        by_cases hws : st.settled w = true
        · have hws' : st.settled (Q.otherEnd u e) = true := hws
          simp only [hws', ↓reduceIte]
          have hih := ih st h hust hus hut hst htc hge hleR hsdu hslu hset hh hmem hkey hrest_adj
          refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
            hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.1,
            hih.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.1,
            hih.2.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
            by have := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, ?_⟩
          · intro e' he' hle
            rcases List.mem_cons.mp he' with rfl | he''
            · have hw_set : effSettled ts st w = true := effSettled_true_iff.mpr ⟨hts, hws⟩
              rw [hih.2.2.2.2.2.2.2.2.1 w hw_set]
              exact (hsdu w hw_set).trans (hcand_eq ▸ hdu_le_cand)
            · exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e' he'' hle
          · have hc := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have hmul : (rest.length + 1) * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) =
                rest.length * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) +
                (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) := by ring
            omega
        · have hwsF : st.settled w = false := Bool.eq_false_iff.mpr hws
          have hwsF' : st.settled (Q.otherEnd u e) = false := hwsF
          simp only [hwsF', Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost', wtLt]
          simp only [Comp.emit_val, Comp.emit_cost]
          by_cases hlt : (cand : WithTop ℝ) < st.tent w
          · have hlt' : ((du + Q.w e : ℝ) : WithTop ℝ) < st.tent (Q.otherEnd u e) := hlt
            simp only [decide_eq_true hlt', ↓reduceIte, Comp.bind_val', Comp.bind_cost',
              Comp.emit_val, Comp.emit_cost]
            have hwu : w ≠ u := by intro h; rw [h] at hwsF; rw [hus] at hwsF; exact Bool.noConfusion hwsF
            have hwc : w ≠ c := by
              intro h
              have htsc : st.stamp c = ts := h ▸ hts
              have htc0 : st.tent c = (0 : ℝ) := by simpa [effTent, htsc] using htc
              have hlt' : (cand : WithTop ℝ) < st.tent c := h ▸ hlt
              rw [htc0] at hlt'
              have hcand_nn : (0 : WithTop ℝ) ≤ (cand : WithTop ℝ) := by
                have hdu_nn : (0 : WithTop ℝ) ≤ Q.dist c u := by
                  by_cases hr : Q.Reachable c u
                  · obtain ⟨d, hd, hd0, _, _⟩ := Q.dist_eq_coe_of_reachable hr
                    rw [hd]; exact WithTop.coe_le_coe.mpr hd0
                  · rw [(Q.dist_eq_top_iff c u).mpr hr]; exact le_top
                rw [← hu_dist] at hdu_nn
                exact hdu_nn.trans hdu_le_cand
              exact not_lt_of_ge hcand_nn hlt'
            obtain ⟨iw, hiw⟩ := Option.isSome_iff_exists.mp ((hmem w).mpr ⟨hts, hwsF⟩)
            have hkey_iw : st.tent w = (h.key iw : WithTop ℝ) := hkey w iw hiw
            have hle_iw : cand ≤ h.key iw := by
              rw [hkey_iw] at hlt; exact le_of_lt (WithTop.coe_lt_coe.mp hlt)
            have hdec := heapDecreaseKey_spec hh hiw hle_iw
            set st1 : PrunedState Q := { st with tent := Function.update st.tent w (cand : WithTop ℝ) }
            set h1 := (heapDecreaseKey h w cand).val
            have heff_set1 : ∀ v, effSettled ts st1 v = effSettled ts st v := fun _ => rfl
            have heff_tent_le1 : ∀ v, effTent ts st1 v ≤ effTent ts st v := by
              intro v; unfold effTent
              by_cases hv : st.stamp v = ts
              · simp only [st1, hv, ↓reduceIte]
                by_cases hvw : v = w
                · subst hvw; simp [le_of_lt hlt]
                · simp [Function.update_of_ne hvw]
              · simp [st1, hv]
            have heff_tent_set1 : ∀ v, effSettled ts st v = true → effTent ts st1 v = effTent ts st v := by
              intro v hv
              have hvw : v ≠ w := by
                intro h; subst h; have := (effSettled_true_iff.mp hv).2; rw [hwsF] at this; exact Bool.noConfusion this
              simp [effTent, st1, Function.update_of_ne hvw]
            have hih := ih st1 h1 hust hus (by simp [st1, Function.update_of_ne hwu.symm, hut])
              hst
              (by simpa [effTent, st1, Function.update_of_ne hwc.symm] using htc)
              (fun v => by
                by_cases hvw : v = w
                · subst hvw; simpa [effTent, st1, hts] using hdist_w
                · simpa [effTent, st1, Function.update_of_ne hvw] using hge v)
              (fun v hv => by
                by_cases hvw : v = w
                · subst hvw; simp [st1, WithTop.coe_le_coe.mpr hcandR]
                · simp [st1, Function.update_of_ne hvw, hleR v hv])
              (fun a ha => by rw [heff_tent_set1 a ha]; exact hsdu a ha)
              (fun a b ha hb => by
                rw [heff_tent_set1 a ha]
                by_cases hbw : b = w
                · subst hbw; simpa [effTent, st1, hts] using (hsdu a ha).trans hdu_le_cand
                · have : effTent ts st1 b = effTent ts st b := by simp [effTent, st1, Function.update_of_ne hbw]
                  rw [this]; exact hslu a b ha hb)
              (fun v hv hvu hvR hvB => by
                obtain ⟨h1', h2', h3', h4'⟩ := hset v hv hvu hvR hvB
                refine ⟨by rw [heff_tent_set1 v hv]; exact h1', h2', h3', fun e' he' hle' => ?_⟩
                rw [heff_tent_set1 v hv] at hle' ⊢
                exact (heff_tent_le1 _).trans (h4' e' he' hle'))
              hdec.1
              (fun v => by rw [hdec.2.2.1 v, hmem v])
              (fun v i hvi => by
                rcases hdec.2.2.2.1 v i hvi with ⟨rfl, hki⟩ | ⟨hvw, j, hj, hki⟩
                · simp [st1, hki]
                · simp [st1, Function.update_of_ne hvw, hki, hkey v j hj])
              hrest_adj
            refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
              hih.2.2.2.2.2.2.1, fun v => (hih.2.2.2.2.2.2.2.1 v).trans (heff_tent_le1 v),
              fun v hv => (hih.2.2.2.2.2.2.2.2.1 v hv).trans (heff_tent_set1 v hv),
              hih.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.1,
              hih.2.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
              by have := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hdec.2.1; omega, ?_⟩
            · intro e' he' hle
              rcases List.mem_cons.mp he' with rfl | he''
              · exact (hih.2.2.2.2.2.2.2.1 w).trans (by simp [effTent, st1, hts, hcand_eq])
              · exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e' he'' hle
            · have hc1 := hdec.2.2.2.2
              have hc2 := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              have hmul : (rest.length + 1) * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) =
                  rest.length * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) +
                  (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) := by ring
              change 1 + (1 + (3 + (1 + (1 + ((heapDecreaseKey h w cand).cost +
                (prunedRelax Q ts R u du st1 h1 rest).cost))))) ≤ _
              omega
          · have hlt' : ¬ ((du + Q.w e : ℝ) : WithTop ℝ) < st.tent (Q.otherEnd u e) := hlt
            simp only [decide_eq_false hlt', Bool.false_eq_true, ↓reduceIte]
            have hih := ih st h hust hus hut hst htc hge hleR hsdu hslu hset hh hmem hkey hrest_adj
            refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
              hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.1,
              hih.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.1,
              hih.2.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
              by have := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, ?_⟩
            · intro e' he' hle
              rcases List.mem_cons.mp he' with rfl | he''
              · exact (hih.2.2.2.2.2.2.2.1 w).trans (by simpa [effTent, hts, hcand_eq] using le_of_not_gt hlt)
              · exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e' he'' hle
            · have hc := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              have hmul : (rest.length + 1) * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) =
                  rest.length * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) +
                  (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) := by ring
              omega
      · have hts' : st.stamp (Q.otherEnd u e) ≠ ts := hts
        simp only [hts', ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
        have hwu : w ≠ u := fun h => hts (h ▸ hust)
        have hwc : w ≠ c := by
          intro h; subst h; simp [effTent, hts] at htc
        have hw_pos_none : h.pos w = none := by
          cases hp : h.pos w with
          | none => rfl
          | some i => exfalso; exact hts ((hmem w).mp (by simp [hp])).1
        have hins := heapInsert_spec hh hw_pos_none cand
        set st1 : PrunedState Q :=
          { st with
            stamp := Function.update st.stamp w ts
            tent := Function.update st.tent w (cand : WithTop ℝ)
            settled := Function.update st.settled w false }
        set h1 := (heapInsert h w cand).val
        have heff_set1 : ∀ v, effSettled ts st1 v = effSettled ts st v := by
          intro v; by_cases hvw : v = w
          · subst hvw; simp [effSettled, st1, hts]
          · simp [effSettled, st1, Function.update_of_ne hvw]
        have heff_tent_le1 : ∀ v, effTent ts st1 v ≤ effTent ts st v := by
          intro v; by_cases hvw : v = w
          · subst hvw; simp [effTent, st1, hts]
          · simp [effTent, st1, Function.update_of_ne hvw]
        have heff_tent_set1 : ∀ v, effSettled ts st v = true → effTent ts st1 v = effTent ts st v := by
          intro v hv
          have hvw : v ≠ w := by intro h; subst h; exact hts (effSettled_true_iff.mp hv).1
          simp [effTent, st1, Function.update_of_ne hvw]
        have hih := ih st1 h1
          (by simp [st1, Function.update_of_ne hwu.symm, hust])
          (by simp [st1, Function.update_of_ne hwu.symm, hus])
          (by simp [st1, Function.update_of_ne hwu.symm, hut])
          (fun v => by
            by_cases hvw : v = w
            · subst hvw; simp [st1]
            · simp [st1, Function.update_of_ne hvw, hst v])
          (by simpa [effTent, st1, Function.update_of_ne hwc.symm] using htc)
          (fun v => by
            by_cases hvw : v = w
            · subst hvw; simpa [effTent, st1] using hdist_w
            · simpa [effTent, st1, Function.update_of_ne hvw] using hge v)
          (fun v hv => by
            by_cases hvw : v = w
            · subst hvw; simp [st1, WithTop.coe_le_coe.mpr hcandR]
            · simp only [st1, Function.update_of_ne hvw] at hv ⊢; exact hleR v hv)
          (fun a ha => by
            rw [heff_set1] at ha; rw [heff_tent_set1 a ha]; exact hsdu a ha)
          (fun a b ha hb => by
            rw [heff_set1] at ha hb
            rw [heff_tent_set1 a ha]
            by_cases hbw : b = w
            · subst hbw; simpa [effTent, st1] using (hsdu a ha).trans hdu_le_cand
            · have : effTent ts st1 b = effTent ts st b := by simp [effTent, st1, Function.update_of_ne hbw]
              rw [this]; exact hslu a b ha hb)
          (fun v hv hvu hvR hvB => by
            rw [heff_set1] at hv
            obtain ⟨h1', h2', h3', h4'⟩ := hset v hv hvu hvR hvB
            refine ⟨by rw [heff_tent_set1 v hv]; exact h1', h2', h3', fun e' he' hle' => ?_⟩
            rw [heff_tent_set1 v hv] at hle' ⊢
            exact (heff_tent_le1 _).trans (h4' e' he' hle'))
          hins.1
          (fun v => by
            rw [hins.2.2.1 v, hmem v]
            by_cases hvw : v = w
            · subst hvw; simp [st1]
            · simp [st1, Function.update_of_ne hvw, hvw])
          (fun v i hvi => by
            rcases hins.2.2.2.1 v i hvi with ⟨rfl, hki⟩ | ⟨hvw, j, hj, hki⟩
            · simp [st1, hki]
            · simp [st1, Function.update_of_ne hvw, hki, hkey v j hj])
          hrest_adj
        refine ⟨hih.1, hih.2.1, fun v => (hih.2.2.1 v).trans (heff_set1 v),
          hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1,
          fun v => (hih.2.2.2.2.2.2.2.1 v).trans (heff_tent_le1 v),
          fun v hv => (hih.2.2.2.2.2.2.2.2.1 v (by rwa [heff_set1])).trans (heff_tent_set1 v hv),
          hih.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.1,
          hih.2.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_,
          by have := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := hins.2.1; omega, ?_⟩
        · intro e' he' hle
          rcases List.mem_cons.mp he' with rfl | he''
          · exact (hih.2.2.2.2.2.2.2.1 w).trans (by simp [effTent, st1, hcand_eq])
          · exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e' he'' hle
        · have hc1 := hins.2.2.2.2
          have hc2 := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hmul : (rest.length + 1) * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) =
              rest.length * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) +
              (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) := by ring
          change 1 + (1 + (3 + (3 + ((heapInsert h w cand).cost +
            (prunedRelax Q ts R u du st1 h1 rest).cost)))) ≤ _
          omega
    · have hdecR : (Comp.realLe (du + Q.w e) R).val = false := by
        unfold Comp.realLe; simp [cand] at hcandR; simp [hcandR]
      simp only [hdecR, Bool.false_eq_true, ↓reduceIte]
      have hih := ih st h hust hus hut hst htc hge hleR hsdu hslu hset hh hmem hkey hrest_adj
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
        hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.1,
        hih.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.1,
        hih.2.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun e' he' hle => ?_, by have := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he''
        · exfalso; rw [← WithTop.coe_add] at hle
          exact hcandR (WithTop.coe_le_coe.mp hle)
        · exact hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e' he'' hle
      · have hc := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hmul : (rest.length + 1) * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) =
            rest.length * (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) +
            (7 * (Nat.log 2 (Q.n + 1) + 1) + 13) := by ring
        omega

/-- Loop invariant and exact potential-based cost bound for `prunedSearchLoop`. -/
private theorem prunedSearchLoop_spec (Q : Multigraph) (c : Fin Q.n) (ts : ℕ) (R : ℝ)
    (best0 : Fin Q.n → WithTop ℝ) (label0 : Fin Q.n → Option (Fin Q.n))
    (hbest_tri : ∀ x y : Fin Q.n, best0 x + Q.dist x y ≤ (R : WithTop ℝ) → best0 y ≤ best0 x + Q.dist x y) :
    let L := Nat.log 2 (Q.n + 1) + 1
    let Cext := 8 * L + 13
    let Crel := 7 * L + 13
    ∀ fuel (st : PrunedState Q) (h : BinaryMinHeap Q.n),
      PrunedSearchInv Q c ts R best0 label0 st h →
      remUnsettled ts st ≤ fuel →
      let stf := (prunedSearchLoop Q c ts R fuel st h).val
      (∀ v, stf.stamp v ≤ ts) ∧
      (∀ v, Q.dist c v ≤ (R : WithTop ℝ) → Q.dist c v < best0 v →
        stf.best v = Q.dist c v ∧
        stf.label v = (match label0 v with | none => some c | some old => some old)) ∧
      (∀ v, ¬ (Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < best0 v) →
        stf.best v = best0 v ∧ stf.label v = label0 v) ∧
      (prunedSearchLoop Q c ts R fuel st h).cost ≤
        (h.size + 1) * Cext + remImprove c ts R best0 st * (Crel + Cext) := by
  dsimp only
  set L := Nat.log 2 (Q.n + 1) + 1
  set Cext := 8 * L + 13
  set Crel := 7 * L + 13
  intro fuel
  induction fuel with
  | zero =>
    intro st h hinv hfuel
    have hall_set : ∀ v : Fin Q.n, effSettled ts st v = true := by
      intro v
      by_contra hF
      have hvF : effSettled ts st v = false := Bool.eq_false_iff.mpr hF
      have hpos : 0 < remUnsettled ts st :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvF⟩⟩
      omega
    simp only [prunedSearchLoop, Comp.pure_val, Comp.pure_cost]
    refine ⟨hinv.stamp_le, fun v hvR hvB => ?_, fun v hnot => hinv.best_other v (Or.inr hnot), Nat.zero_le _⟩
    have := hinv.settled_imp_exact v (hall_set v) hvR hvB
    exact ⟨this.2.1, this.2.2.1⟩
  | succ fuel ih =>
    intro st h hinv hfuel
    unfold prunedSearchLoop
    simp only [Comp.bind_val', Comp.bind_cost']
    have hext := heapExtractMin_spec hinv.heap_inv
    set h' := (heapExtractMin h).val.2
    cases htop : (heapExtractMin h).val.1 with
    | none =>
      have hspec := hext.2.1; rw [htop] at hspec
      simp only [Comp.pure_val, Comp.pure_cost]
      -- When the heap is empty, every improving vertex `z` must already be settled!
      have himp_done : ∀ z : Fin Q.n, Q.dist c z ≤ (R : WithTop ℝ) → Q.dist c z < best0 z →
          effSettled ts st z = true := by
        intro z hzR hzB
        by_contra hnot
        have hzF : effSettled ts st z = false := Bool.eq_false_iff.mpr hnot
        have hreach : Q.Reachable c z := by
          by_contra hnr
          rw [(Q.dist_eq_top_iff c z).mpr hnr] at hzR
          exact WithTop.coe_ne_top (top_le_iff.mp hzR)
        obtain ⟨d, hd, _, ⟨p, hp⟩, _⟩ := Q.dist_eq_coe_of_reachable hreach
        have hpref := improve_prefix_closed hbest_tri hzR hzB (by rw [hp, hd])
        have hrel_p : ∀ v ∈ p.support, effSettled ts st v = true →
            ∀ e ∈ Q.adj v, effTent ts st v + (Q.w e : WithTop ℝ) ≤ (R : WithTop ℝ) →
              effTent ts st (Q.otherEnd v e) ≤ effTent ts st v + (Q.w e : WithTop ℝ) := by
          intro v hv hvs
          obtain ⟨hvR, hvB⟩ := hpref v hv
          exact (hinv.settled_imp_exact v hvs hvR hvB).2.2.2
        have hcross := pruned_walk_crossing Q ts R st p hrel_p
          (by rw [hinv.tent_c, hp, ← WithTop.coe_add, zero_add]; exact hd ▸ hzR) hzF
        obtain ⟨w, hwF, hw_le⟩ := hcross
        have hw_fin : effTent ts st w ≠ ⊤ := by
          have hle_R : effTent ts st w ≤ (R : WithTop ℝ) := by
            calc effTent ts st w ≤ effTent ts st c + (p.len : WithTop ℝ) := hw_le
              _ = (d : WithTop ℝ) := by rw [hinv.tent_c, hp, ← WithTop.coe_add, zero_add]
              _ ≤ (R : WithTop ℝ) := hd ▸ hzR
          exact ne_top_of_le_ne_top WithTop.coe_ne_top hle_R
        have hw_ts : st.stamp w = ts := by
          by_contra hne; apply hw_fin; simp [effTent, hne]
        have hw_un : st.settled w = false := by
          rcases effSettled_false_iff.mp hwF with hne | hf
          · exact absurd hw_ts hne
          · exact hf
        obtain ⟨iw, hiw⟩ := Option.isSome_iff_exists.mp ((hinv.heap_mem w).mpr ⟨hw_ts, hw_un⟩)
        have hlt := (hinv.heap_inv.pos_vert w iw hiw).1
        rw [hspec.1] at hlt
        exact Nat.not_lt_zero _ hlt
      refine ⟨hinv.stamp_le, fun v hvR hvB => ?_, fun v hnot => hinv.best_other v (Or.inr hnot), ?_⟩
      · have := hinv.settled_imp_exact v (himp_done v hvR hvB) hvR hvB
        exact ⟨this.2.1, this.2.2.1⟩
      · have hc_ext := hext.2.2
        have h1 : (h.size + 1) * Cext = h.size * Cext + Cext := by ring
        omega
    | some p =>
      rcases p with ⟨u, du⟩
      have hspec := hext.2.1; rw [htop] at hspec
      obtain ⟨hsz_pos, hu_pos0, hkey0, hmin_all, hsz_drop, hu_none', hpos_iff', hkey_eq'⟩ := hspec
      have ⟨hust, husF⟩ : st.stamp u = ts ∧ st.settled u = false :=
        (hinv.heap_mem u).mp (by simp [hu_pos0])
      have hu_un : effSettled ts st u = false := effSettled_false_iff.mpr (Or.inr husF)
      have hut : st.tent u = (du : WithTop ℝ) := by rw [← hkey0]; exact hinv.heap_key u 0 hu_pos0
      have hu_effTent : effTent ts st u = (du : WithTop ℝ) := by simp [effTent, hust, hut]
      have hdu_le_R : (du : WithTop ℝ) ≤ (R : WithTop ℝ) := hut ▸ hinv.tent_le_R u hust
      have hu_min : ∀ w, effSettled ts st w = false → (du : WithTop ℝ) ≤ effTent ts st w := by
        intro w hwF
        by_cases htsw : st.stamp w = ts
        · have hwsF : st.settled w = false := by
            rcases effSettled_false_iff.mp hwF with hne | hf
            · exact absurd htsw hne
            · exact hf
          obtain ⟨iw, hiw⟩ := Option.isSome_iff_exists.mp ((hinv.heap_mem w).mpr ⟨htsw, hwsF⟩)
          simp only [effTent, htsw, ↓reduceIte, hinv.heap_key w iw hiw]
          exact WithTop.coe_le_coe.mpr (hmin_all w iw hiw)
        · simp [effTent, htsw]
      have hsdu : ∀ a, effSettled ts st a = true → effTent ts st a ≤ (du : WithTop ℝ) := fun a ha =>
        hu_effTent ▸ hinv.settled_le_unsettled a u ha hu_un
      -- Key fact: if `du < best0 u`, then `du = Q.dist c u` (AND conversely if `Q.dist c u < best0 u` then `du = Q.dist c u`)!
      have hbest_u_eq : st.best u = best0 u ∧ st.label u = label0 u :=
        hinv.best_other u (Or.inl hu_un)
      have hexact_of_imp : Q.dist c u ≤ (R : WithTop ℝ) → Q.dist c u < best0 u →
          (du : WithTop ℝ) = Q.dist c u := by
        intro huR huB
        have hge := hu_effTent ▸ hinv.tent_ge u
        have hreach : Q.Reachable c u := by
          by_contra hnr
          rw [(Q.dist_eq_top_iff c u).mpr hnr] at huR
          exact WithTop.coe_ne_top (top_le_iff.mp huR)
        obtain ⟨d, hd, _, ⟨q, hq⟩, _⟩ := Q.dist_eq_coe_of_reachable hreach
        have hpref := improve_prefix_closed hbest_tri huR huB (by rw [hq, hd])
        have hrel_q : ∀ v ∈ q.support, effSettled ts st v = true →
            ∀ e ∈ Q.adj v, effTent ts st v + (Q.w e : WithTop ℝ) ≤ (R : WithTop ℝ) →
              effTent ts st (Q.otherEnd v e) ≤ effTent ts st v + (Q.w e : WithTop ℝ) := by
          intro v hv hvs
          obtain ⟨hvR, hvB⟩ := hpref v hv
          exact (hinv.settled_imp_exact v hvs hvR hvB).2.2.2
        have hcross := pruned_walk_crossing Q ts R st q hrel_q
          (by rw [hinv.tent_c, hq, ← WithTop.coe_add, zero_add]; exact hd ▸ huR) hu_un
        obtain ⟨w, hwF, hw_le⟩ := hcross
        have hle : (du : WithTop ℝ) ≤ Q.dist c u := by
          calc (du : WithTop ℝ) ≤ effTent ts st w := hu_min w hwF
            _ ≤ effTent ts st c + (q.len : WithTop ℝ) := hw_le
            _ = (d : WithTop ℝ) := by rw [hinv.tent_c, hq, ← WithTop.coe_add, zero_add]
            _ = Q.dist c u := hd.symm
        exact le_antisymm hle hge
      have himp_iff : (du : WithTop ℝ) < best0 u ↔ Q.dist c u ≤ (R : WithTop ℝ) ∧ Q.dist c u < best0 u := by
        constructor
        · intro hlt
          have hge := hu_effTent ▸ hinv.tent_ge u
          exact ⟨hge.trans hdu_le_R, lt_of_le_of_lt hge hlt⟩
        · rintro ⟨huR, huB⟩
          rw [hexact_of_imp huR huB]; exact huB
      set st1 : PrunedState Q := { st with settled := Function.update st.settled u true }
      have heff_set1 : ∀ v, effSettled ts st1 v = (v == u || effSettled ts st v) := by
        intro v; by_cases hvu : v = u
        · subst hvu; simp [effSettled, st1, hust]
        · simp [effSettled, st1, hvu, Function.update_of_ne hvu]
      have hremUn_drop : remUnsettled ts st1 + 1 = remUnsettled ts st := by
        unfold remUnsettled
        have hfilt : (Finset.univ.filter fun v : Fin Q.n => effSettled ts st v = false) =
            insert u (Finset.univ.filter fun v : Fin Q.n => effSettled ts st1 v = false) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, heff_set1]
          by_cases hvu : v = u
          · subst hvu; simp [hu_un]
          · simp [hvu]
        rw [hfilt, Finset.card_insert_of_notMem (by simp [heff_set1])]
      have hst1_best_u : st1.best u = best0 u := hbest_u_eq.1
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      by_cases himp : (du : WithTop ℝ) < st1.best u
      · have hdec_imp : (wtLt (du : WithTop ℝ) (st.best u)).val = true := by
          unfold wtLt; simp [st1] at himp; simp [himp]
        have hcost_wt : (wtLt (du : WithTop ℝ) (st.best u)).cost = 1 := rfl
        simp only [hdec_imp, hcost_wt, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
        have hu_imp : Q.dist c u ≤ (R : WithTop ℝ) ∧ Q.dist c u < best0 u :=
          himp_iff.mp (hst1_best_u ▸ himp)
        have hu_dist : (du : WithTop ℝ) = Q.dist c u := hexact_of_imp hu_imp.1 hu_imp.2
        let lbl' := match st1.label u with
          | none => Function.update st1.label u (some c)
          | some _ => st1.label
        set st2 : PrunedState Q :=
          { st1 with best := Function.update st1.best u (du : WithTop ℝ), label := lbl' }
        have hlbl'_u : lbl' u = match label0 u with | none => some c | some old => some old := by
          dsimp only [lbl']
          change (match st.label u with | none => Function.update st.label u (some c) | some _ => st.label) u = _
          rw [hbest_u_eq.2]
          cases hlu : label0 u <;> simp [hbest_u_eq.2, hlu]
        have hlbl'_ne : ∀ v, v ≠ u → lbl' v = st.label v := by
          intro v hvu; dsimp only [lbl']
          cases st1.label u <;> simp [st1, Function.update_of_ne hvu]
        have hrel := prunedRelax_spec (best0 := best0) (label0 := label0) hu_dist (Q.adj u) st2 h'
          hust (by simp [st2, st1]) hut hinv.stamp_le hinv.tent_c hinv.tent_ge hinv.tent_le_R
          (fun a ha => by
            have ha' : effSettled ts st1 a = true := ha
            rw [heff_set1] at ha'
            by_cases hau : a = u
            · subst hau; exact le_of_eq hu_effTent
            · simp [hau] at ha'; exact hsdu a ha')
          (fun a b ha hb => by
            have ha' : effSettled ts st1 a = true := ha
            have hb' : effSettled ts st1 b = false := hb
            rw [heff_set1] at ha' hb'
            have hbu : b ≠ u := by intro h; subst h; simp at hb'
            simp [hbu] at hb'
            by_cases hau : a = u
            · subst hau; exact hu_effTent.symm ▸ hu_min b hb'
            · simp [hau] at ha'; exact hinv.settled_le_unsettled a b ha' hb')
          (fun v hv hvu hvR hvB => by
            have hv' : effSettled ts st v = true := by
              have : effSettled ts st1 v = true := hv
              rw [heff_set1] at this; simpa [hvu] using this
            obtain ⟨h1', h2', h3', h4'⟩ := hinv.settled_imp_exact v hv' hvR hvB
            exact ⟨h1', by simp [st2, st1, Function.update_of_ne hvu, h2'],
              by simp [st2, hlbl'_ne v hvu, h3'], h4'⟩)
          hext.1
          (fun v => by
            by_cases hvu : v = u
            · rw [hvu]; simp [st2, st1, h', hu_none']
            · rw [hpos_iff' v hvu, hinv.heap_mem v]; simp [st2, st1, Function.update_of_ne hvu])
          (fun v i hvi => by
            obtain ⟨_, j, hj, hki⟩ := hkey_eq' v i hvi
            rw [hki]; exact hinv.heap_key v j hj)
          (fun _ h => h)
        set st3 := (prunedRelax Q ts R u du st2 h' (Q.adj u)).val.1
        set h3 := (prunedRelax Q ts R u du st2 h' (Q.adj u)).val.2
        have hset3_eq : ∀ v, effSettled ts st3 v = effSettled ts st1 v := hrel.2.2.1
        have hinv3 : PrunedSearchInv Q c ts R best0 label0 st3 h3 := by
          refine ⟨hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1,
            hrel.2.2.2.2.2.2.2.2.2.1, fun v hv hvR hvB => ?_, fun v hor => ?_,
            hrel.2.2.2.2.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          · by_cases hvu : v = u
            · rw [hvu]
              have hu_set2 : effSettled ts st2 u = true := effSettled_true_iff.mpr ⟨hust, by simp [st2, st1]⟩
              have hu_tent3 : effTent ts st3 u = (du : WithTop ℝ) := by
                rw [hrel.2.2.2.2.2.2.2.2.1 u hu_set2]; exact hu_effTent
              refine ⟨hu_tent3.trans hu_dist, ?_, ?_, fun e he hle => ?_⟩
              · rw [hrel.1]; simp [st2, hu_dist]
              · rw [hrel.2.1]; exact hlbl'_u
              · rw [hu_tent3] at hle ⊢
                exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e he hle
            · exact hrel.2.2.2.2.2.2.2.2.2.2.1 v hv hvu hvR hvB
          · have hvu : v ≠ u := by
              intro h; rw [h] at hor
              rcases hor with hF | hnot
              · rw [hset3_eq u, heff_set1 u] at hF; simp at hF
              · exact hnot hu_imp
            rw [hrel.1, hrel.2.1]
            simp only [st2, Function.update_of_ne hvu, hlbl'_ne v hvu]
            refine hinv.best_other v ?_
            rcases hor with hF | hnot
            · left; rw [hset3_eq v, heff_set1 v] at hF; simpa [hvu] using hF
            · right; exact hnot
        have hremUn3 : remUnsettled ts st3 = remUnsettled ts st1 := by
          unfold remUnsettled; congr 1; ext v; simp [hset3_eq]
        have hremImp_drop : remImprove c ts R best0 st3 + (1 + (Q.adj u).length) =
            remImprove c ts R best0 st := by
          unfold remImprove
          have hfilt : (Finset.univ.filter fun v : Fin Q.n =>
                Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < best0 v ∧ effSettled ts st v = false) =
              insert u (Finset.univ.filter fun v : Fin Q.n =>
                Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < best0 v ∧ effSettled ts st3 v = false) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hset3_eq, heff_set1]
            by_cases hvu : v = u
            · rw [hvu]; simp [hu_imp, hu_un]
            · simp [hvu]
          rw [hfilt, Finset.sum_insert (by simp [hset3_eq, heff_set1]), add_comm]
        have hih := ih st3 h3 hinv3 (by omega)
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
        have hc_ext : (heapExtractMin h).cost ≤ 8 * L + 9 := hext.2.2
        have hc_rel : (prunedRelax Q ts R u du st2 h' (Q.adj u)).cost ≤ (Q.adj u).length * Crel :=
          hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hsz3 : h3.size ≤ h'.size + (Q.adj u).length :=
          hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsz_drop' : h'.size + 1 = h.size := hsz_drop
        have hc_ih := hih.2.2.2
        have hmul1 : (h3.size + 1) * Cext ≤ h.size * Cext + (Q.adj u).length * Cext := by
          have : h3.size + 1 ≤ h.size + (Q.adj u).length := by omega
          calc (h3.size + 1) * Cext ≤ (h.size + (Q.adj u).length) * Cext := Nat.mul_le_mul_right _ this
            _ = h.size * Cext + (Q.adj u).length * Cext := by ring
        have hmul2 : remImprove c ts R best0 st * (Crel + Cext) =
            remImprove c ts R best0 st3 * (Crel + Cext) + (1 + (Q.adj u).length) * (Crel + Cext) := by
          rw [← hremImp_drop]; ring
        have hmul3 : (1 + (Q.adj u).length) * (Crel + Cext) =
            (Crel + Cext) + (Q.adj u).length * Crel + (Q.adj u).length * Cext := by ring
        have hmul4 : (h.size + 1) * Cext = h.size * Cext + Cext := by ring
        change (heapExtractMin h).cost + (1 + (1 + (2 + ((prunedRelax Q ts R u du st2 h' (Q.adj u)).cost +
          (prunedSearchLoop Q c ts R fuel st3 h3).cost)))) ≤ _
        omega
      · have hdec_imp : (wtLt (du : WithTop ℝ) (st.best u)).val = false := by
          unfold wtLt; simp [st1] at himp; simp [himp]
        have hcost_wt : (wtLt (du : WithTop ℝ) (st.best u)).cost = 1 := rfl
        simp only [hdec_imp, hcost_wt, Bool.false_eq_true, ↓reduceIte]
        have hu_not_imp : ¬ (Q.dist c u ≤ (R : WithTop ℝ) ∧ Q.dist c u < best0 u) := by
          intro h; exact himp (hst1_best_u.symm ▸ himp_iff.mpr h)
        have hinv1 : PrunedSearchInv Q c ts R best0 label0 st1 h' := by
          refine ⟨hinv.stamp_le, hinv.tent_c, hinv.tent_ge, hinv.tent_le_R, ?_, ?_, ?_,
            hext.1, ?_, ?_⟩
          · intro a b ha hb
            rw [heff_set1] at ha hb
            have hbu : b ≠ u := by intro h; subst h; simp at hb
            simp [hbu] at hb
            by_cases hau : a = u
            · subst hau; exact hu_effTent.symm ▸ hu_min b hb
            · simp [hau] at ha; exact hinv.settled_le_unsettled a b ha hb
          · intro v hv hvR hvB
            have hvu : v ≠ u := fun h => hu_not_imp (h ▸ ⟨hvR, hvB⟩)
            rw [heff_set1] at hv; simp [hvu] at hv
            exact hinv.settled_imp_exact v hv hvR hvB
          · intro v hor
            refine hinv.best_other v ?_
            rcases hor with hF | hnot
            · left; rw [heff_set1] at hF
              by_cases hvu : v = u
              · subst hvu; simp at hF
              · simpa [hvu] using hF
            · right; exact hnot
          · intro v
            by_cases hvu : v = u
            · rw [hvu]; simp [st1, h', hu_none']
            · rw [hpos_iff' v hvu, hinv.heap_mem v]; simp [st1, Function.update_of_ne hvu]
          · intro v i hvi
            obtain ⟨_, j, hj, hki⟩ := hkey_eq' v i hvi
            rw [hki]; exact hinv.heap_key v j hj
        have hremImp_eq : remImprove c ts R best0 st1 = remImprove c ts R best0 st := by
          unfold remImprove; congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, heff_set1]
          by_cases hvu : v = u
          · rw [hvu]
            constructor
            · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hu_not_imp
            · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hu_not_imp
          · simp [hvu]
        have hih := ih st1 h' hinv1 (by omega)
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
        have hc_ext : (heapExtractMin h).cost ≤ 8 * L + 9 := hext.2.2
        have hc_ih := hih.2.2.2
        rw [hremImp_eq] at hc_ih
        have hmul : (h.size + 1) * Cext = (h'.size + 1) * Cext + Cext := by
          rw [← hsz_drop]; ring
        change (heapExtractMin h).cost + (1 + (1 + (prunedSearchLoop Q c ts R fuel st1 h').cost)) ≤ _
        omega

/-- Specification of one pruned search `prunedOneCenter` from center `c` at fresh timestamp `ts`. -/
private theorem prunedOneCenter_spec (Q : Multigraph) (c : Fin Q.n) (ts : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (st : PrunedState Q)
    (hts : ∀ v, st.stamp v < ts)
    (hbest_tri : ∀ x y : Fin Q.n, st.best x + Q.dist x y ≤ (R : WithTop ℝ) → st.best y ≤ st.best x + Q.dist x y) :
    let L := Nat.log 2 (Q.n + 1) + 1
    let stf := (prunedOneCenter Q c ts R st).val
    (∀ v, stf.stamp v ≤ ts) ∧
    (∀ v, Q.dist c v ≤ (R : WithTop ℝ) → Q.dist c v < st.best v →
      stf.best v = Q.dist c v ∧
      stf.label v = (match st.label v with | none => some c | some old => some old)) ∧
    (∀ v, ¬ (Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st.best v) →
      stf.best v = st.best v ∧ stf.label v = st.label v) ∧
    (prunedOneCenter Q c ts R st).cost ≤
      60 * L * (1 + ∑ u ∈ Finset.univ.filter (fun v : Fin Q.n =>
        Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st.best v), (1 + (Q.adj u).length)) := by
  dsimp only
  set L := Nat.log 2 (Q.n + 1) + 1
  set st0 : PrunedState Q :=
    { st with
      stamp := Function.update st.stamp c ts
      tent := Function.update st.tent c (0 : ℝ)
      settled := Function.update st.settled c false }
  have hins := heapInsert_spec (heapEmpty_inv Q.n) (v := c) rfl 0
  set h0 := (heapInsert (heapEmpty Q.n) c 0).val
  have heff_set0 : ∀ v, effSettled ts st0 v = false := by
    intro v; by_cases hvc : v = c
    · subst hvc; simp [effSettled, st0]
    · have hne : st.stamp v ≠ ts := ne_of_lt (hts v)
      simp [effSettled, st0, Function.update_of_ne hvc, hne]
  have hinv0 : PrunedSearchInv Q c ts R st.best st.label st0 h0 := by
    refine ⟨fun v => by
        by_cases hvc : v = c
        · subst hvc; simp [st0]
        · simp [st0, Function.update_of_ne hvc, le_of_lt (hts v)],
      by simp [effTent, st0],
      fun v => by
        by_cases hvc : v = c
        · subst hvc; simp [effTent, st0, Q.dist_self]
        · have hne : st.stamp v ≠ ts := ne_of_lt (hts v)
          simp [effTent, st0, Function.update_of_ne hvc, hne],
      fun v hv => by
        by_cases hvc : v = c
        · subst hvc; simp [st0, hR]
        · simp only [st0, Function.update_of_ne hvc] at hv
          exact absurd hv (ne_of_lt (hts v)),
      fun a _ ha => by rw [heff_set0 a] at ha; exact Bool.noConfusion ha,
      fun v hv => by rw [heff_set0 v] at hv; exact Bool.noConfusion hv,
      fun _ _ => ⟨rfl, rfl⟩,
      hins.1,
      fun v => by
        rw [hins.2.2.1 v]
        by_cases hvc : v = c
        · subst hvc; simp [st0, heapEmpty]
        · simp [st0, heapEmpty, hvc, ne_of_lt (hts v)],
      fun v i hvi => by
        rcases hins.2.2.2.1 v i hvi with ⟨rfl, hki⟩ | ⟨_, _, hj, _⟩
        · simp [st0, hki]
        · simp [heapEmpty] at hj⟩
  have hrem0 : remUnsettled ts st0 ≤ Q.n := by
    unfold remUnsettled
    calc _ ≤ (Finset.univ : Finset (Fin Q.n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Q.n := by simp
  have hloop := prunedSearchLoop_spec Q c ts R st.best st.label hbest_tri Q.n st0 h0 hinv0 hrem0
  have hremImp0 : remImprove c ts R st.best st0 =
      ∑ u ∈ Finset.univ.filter (fun v : Fin Q.n =>
        Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st.best v), (1 + (Q.adj u).length) := by
    unfold remImprove; congr 1; ext v; simp [heff_set0]
  unfold prunedOneCenter
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  refine ⟨hloop.1, hloop.2.1, hloop.2.2.1, ?_⟩
  have hc_ins : (heapInsert (heapEmpty Q.n) c 0).cost ≤ 7 * L + 4 := hins.2.2.2.2
  have hsz0 : h0.size = 1 := hins.2.1
  have hc_loop := hloop.2.2.2
  change (prunedSearchLoop Q c ts R Q.n st0 h0).cost ≤
    (h0.size + 1) * (8 * L + 13) + remImprove c ts R st.best st0 * ((7 * L + 13) + (8 * L + 13)) at hc_loop
  rw [hsz0, hremImp0] at hc_loop
  set Ssum := ∑ u ∈ Finset.univ.filter (fun v : Fin Q.n =>
    Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st.best v), (1 + (Q.adj u).length)
  have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hC1 : 3 + (7 * L + 4) + (1 + 1) * (8 * L + 13) ≤ 60 * L := by omega
  have hC2 : (7 * L + 13) + (8 * L + 13) ≤ 60 * L := by omega
  have hmul : 60 * L * (1 + Ssum) = 60 * L + Ssum * (60 * L) := by ring
  have hS : Ssum * ((7 * L + 13) + (8 * L + 13)) ≤ Ssum * (60 * L) := Nat.mul_le_mul_left _ hC2
  change 3 + ((heapInsert (heapEmpty Q.n) c 0).cost + (prunedSearchLoop Q c ts R Q.n st0 h0).cost) ≤
    60 * L * (1 + Ssum)
  omega

/-- Exact specification of `prunedCentersLoop` over the first `k` centers `π 0, ..., π (k - 1)`. -/
private theorem prunedCentersLoop_spec (Q : Multigraph) (R : ℝ) (hR : 0 ≤ R)
    (π : Equiv.Perm (Fin Q.n)) :
    let L := Nat.log 2 (Q.n + 1) + 1
    ∀ (k : ℕ) (hk : k ≤ Q.n),
      let stf := (prunedCentersLoop Q R π k hk (prunedInit Q)).val
      (∀ v, stf.stamp v ≤ k) ∧
      (∀ v, (stf.best v = ⊤ ↔ ∀ j : Fin Q.n, j.val < k → (R : WithTop ℝ) < Q.dist (π j) v)) ∧
      (∀ v, ∀ j : Fin Q.n, j.val < k → Q.dist (π j) v ≤ (R : WithTop ℝ) → stf.best v ≤ Q.dist (π j) v) ∧
      (∀ v, stf.best v ≠ ⊤ → ∃ j : Fin Q.n, j.val < k ∧ Q.dist (π j) v ≤ (R : WithTop ℝ) ∧
        stf.best v = Q.dist (π j) v) ∧
      (∀ v, stf.label v = none ↔ ∀ j : Fin Q.n, j.val < k → (R : WithTop ℝ) < Q.dist (π j) v) ∧
      (∀ v c, stf.label v = some c →
        ∃ j : Fin Q.n, j.val < k ∧ π j = c ∧ Q.dist (π j) v ≤ (R : WithTop ℝ) ∧
          ∀ i : Fin Q.n, i.val < j.val → (R : WithTop ℝ) < Q.dist (π i) v) ∧
      (prunedCentersLoop Q R π k hk (prunedInit Q)).cost ≤
        60 * L * (k + ∑ u : Fin Q.n, (1 + (Q.adj u).length) *
          (Finset.univ.filter fun j : Fin Q.n =>
            j.val < k ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
            ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u).card) := by
  dsimp only
  set L := Nat.log 2 (Q.n + 1) + 1
  intro k
  induction k with
  | zero =>
    intro hk
    dsimp only [prunedCentersLoop, Comp.pure_val, Comp.pure_cost, prunedInit]
    refine ⟨fun _ => le_refl _, fun _ => by simp, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd rfl h, fun _ => by simp, fun _ _ h => (by cases h), by simp⟩
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    set st1 := (prunedCentersLoop Q R π k (by omega) (prunedInit Q)).val
    set c : Fin Q.n := π ⟨k, hk⟩
    have hbest_tri : ∀ x y : Fin Q.n, st1.best x + Q.dist x y ≤ (R : WithTop ℝ) →
        st1.best y ≤ st1.best x + Q.dist x y := by
      intro x y hleR
      by_cases hx : st1.best x = ⊤
      · rw [hx, top_add]; exact le_top
      · obtain ⟨j, hjk, _, hjeq⟩ := hih.2.2.2.1 x hx
        have hyR : Q.dist (π j) y ≤ (R : WithTop ℝ) := by
          calc Q.dist (π j) y ≤ Q.dist (π j) x + Q.dist x y := Q.dist_triangle (π j) x y
            _ = st1.best x + Q.dist x y := by rw [hjeq]
            _ ≤ (R : WithTop ℝ) := hleR
        calc st1.best y ≤ Q.dist (π j) y := hih.2.2.1 y j hjk hyR
          _ ≤ Q.dist (π j) x + Q.dist x y := Q.dist_triangle (π j) x y
          _ = st1.best x + Q.dist x y := by rw [hjeq]
    have hone := prunedOneCenter_spec Q c (k + 1) R hR st1 (fun v => Nat.lt_succ_of_le (hih.1 v)) hbest_tri
    set stf := (prunedOneCenter Q c (k + 1) R st1).val
    -- Helper: equivalence between `Q.dist c u < st1.best u` (with `Q.dist c u ≤ R`)
    -- and being a strict record minimum at step `k`.
    have himp_eq_rec : ∀ u : Fin Q.n,
        (Q.dist c u ≤ (R : WithTop ℝ) ∧ Q.dist c u < st1.best u) ↔
        (Q.dist c u ≤ (R : WithTop ℝ) ∧ ∀ i : Fin Q.n, i.val < k → Q.dist c u < Q.dist (π i) u) := by
      intro u
      constructor
      · rintro ⟨huR, huB⟩
        refine ⟨huR, fun i hik => ?_⟩
        by_cases hiR : Q.dist (π i) u ≤ (R : WithTop ℝ)
        · exact lt_of_lt_of_le huB (hih.2.2.1 u i hik hiR)
        · push Not at hiR; exact lt_of_le_of_lt huR hiR
      · rintro ⟨huR, hmin⟩
        refine ⟨huR, ?_⟩
        by_cases htop : st1.best u = ⊤
        · rw [htop]
          exact lt_of_le_of_lt huR (WithTop.coe_lt_top R)
        · obtain ⟨j, hjk, _, hjeq⟩ := hih.2.2.2.1 u htop
          rw [hjeq]; exact hmin j hjk
    unfold prunedCentersLoop
    simp only [Comp.bind_val', Comp.bind_cost']
    refine ⟨hone.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `stf.best v = ⊤ ↔ ∀ j < k+1, R < dist (π j) v`
      intro v
      constructor
      · intro htop j hjk1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | hjeq
        · by_contra hle; push Not at hle
          have hfin : st1.best v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ((hih.2.2.1 v j hjk hle).trans hle)
          by_cases himp : Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v
          · have hbe := (hone.2.1 v himp.1 himp.2).1
            rw [hbe] at htop
            exact WithTop.coe_ne_top (top_le_iff.mp (htop ▸ himp.1))
          · rw [(hone.2.2.1 v himp).1] at htop; exact hfin htop
        · have hjc : π j = c := congrArg π (Fin.ext hjeq)
          rw [hjc]
          by_contra hle; push Not at hle
          by_cases hlt : Q.dist c v < st1.best v
          · have hbe := (hone.2.1 v hle hlt).1
            rw [hbe] at htop
            exact WithTop.coe_ne_top (top_le_iff.mp (htop ▸ hle))
          · have hbe := (hone.2.2.1 v (fun h => hlt h.2)).1
            rw [hbe] at htop; rw [htop] at hlt
            exact hlt (lt_of_le_of_lt hle (WithTop.coe_lt_top R))
      · intro hall
        have hcR : (R : WithTop ℝ) < Q.dist c v := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
        have hnot : ¬ (Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v) := fun h => not_lt_of_ge h.1 hcR
        rw [(hone.2.2.1 v hnot).1]
        exact (hih.2.1 v).mpr (fun j hjk => hall j (Nat.lt_succ_of_lt hjk))
    · -- `∀ j < k+1, dist (π j) v ≤ R → stf.best v ≤ dist (π j) v`
      intro v j hjk1 hjR
      by_cases himp : Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v
      · rw [(hone.2.1 v himp.1 himp.2).1]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | hjeq
        · exact le_of_lt (lt_of_lt_of_le himp.2 (hih.2.2.1 v j hjk hjR))
        · have hjc : π j = c := congrArg π (Fin.ext hjeq)
          rw [hjc]
      · rw [(hone.2.2.1 v himp).1]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | hjeq
        · exact hih.2.2.1 v j hjk hjR
        · have hjc : π j = c := congrArg π (Fin.ext hjeq)
          rw [hjc] at hjR ⊢
          have : ¬ Q.dist c v < st1.best v := fun hlt => himp ⟨hjR, hlt⟩
          exact le_of_not_gt this
    · -- `stf.best v ≠ ⊤ → ∃ j < k+1, ...`
      intro v hne
      by_cases himp : Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, himp.1, (hone.2.1 v himp.1 himp.2).1⟩
      · rw [(hone.2.2.1 v himp).1] at hne ⊢
        obtain ⟨j, hjk, hjR, hjeq⟩ := hih.2.2.2.1 v hne
        exact ⟨j, Nat.lt_succ_of_lt hjk, hjR, hjeq⟩
    · -- `stf.label v = none ↔ ∀ j < k+1, R < dist (π j) v`
      intro v
      constructor
      · intro hnone j hjk1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | hjeq
        · by_contra hle; push Not at hle
          have h1ne : st1.label v ≠ none := fun hn =>
            not_lt_of_ge hle ((hih.2.2.2.2.1 v).mp hn j hjk)
          by_cases himp : Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v
          · have hlbl := (hone.2.1 v himp.1 himp.2).2
            rw [hlbl] at hnone
            cases hst1 : st1.label v with
            | none => exact h1ne hst1
            | some old => rw [hst1] at hnone; simp at hnone
          · rw [(hone.2.2.1 v himp).2] at hnone; exact h1ne hnone
        · have hjc : π j = c := congrArg π (Fin.ext hjeq)
          rw [hjc]
          by_contra hle; push Not at hle
          by_cases h1 : st1.label v = none
          · have htop1 : st1.best v = ⊤ := (hih.2.1 v).mpr ((hih.2.2.2.2.1 v).mp h1)
            have hlt : Q.dist c v < st1.best v := by rw [htop1]; exact lt_of_le_of_lt hle (WithTop.coe_lt_top R)
            have hlbl := (hone.2.1 v hle hlt).2
            rw [hlbl, h1] at hnone; simp at hnone
          · by_cases himp : Q.dist c v < st1.best v
            · have hlbl := (hone.2.1 v hle himp).2
              rw [hlbl] at hnone
              cases hst1 : st1.label v with
              | none => exact h1 hst1
              | some old => rw [hst1] at hnone; simp at hnone
            · rw [(hone.2.2.1 v (fun h => himp h.2)).2] at hnone; exact h1 hnone
      · intro hall
        have hcR : (R : WithTop ℝ) < Q.dist c v := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
        have hnot : ¬ (Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v) := fun h => not_lt_of_ge h.1 hcR
        rw [(hone.2.2.1 v hnot).2]
        exact (hih.2.2.2.2.1 v).mpr (fun j hjk => hall j (Nat.lt_succ_of_lt hjk))
    · -- `stf.label v = some c' → ∃ first covering j < k+1`
      intro v c' hc'
      by_cases himp : Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v
      · have hlbl := (hone.2.1 v himp.1 himp.2).2
        rw [hlbl] at hc'
        cases hst1 : st1.label v with
        | none =>
          rw [hst1] at hc'
          have hceq : c = c' := Option.some.inj hc'
          refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, hceq, himp.1, fun i hik => ?_⟩
          exact (hih.2.2.2.2.1 v).mp hst1 i hik
        | some old =>
          rw [hst1] at hc'
          have hceq : old = c' := Option.some.inj hc'
          subst hceq
          obtain ⟨j, hjk, hjc, hjR, hjfirst⟩ := hih.2.2.2.2.2.1 v old hst1
          exact ⟨j, Nat.lt_succ_of_lt hjk, hjc, hjR, hjfirst⟩
      · rw [(hone.2.2.1 v himp).2] at hc'
        obtain ⟨j, hjk, hjc, hjR, hjfirst⟩ := hih.2.2.2.2.2.1 v c' hc'
        exact ⟨j, Nat.lt_succ_of_lt hjk, hjc, hjR, hjfirst⟩
    · -- Cost bound
      have hc1 := hih.2.2.2.2.2.2
      have hc2 : (prunedOneCenter Q c (k + 1) R st1).cost ≤
          60 * L * (1 + ∑ u ∈ Finset.univ.filter (fun v : Fin Q.n =>
            Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v), (1 + (Q.adj u).length)) :=
        hone.2.2.2
      -- Split the filter over `j < k + 1` into `j < k` plus the indicator of `j = k`.
      have hcard_step : ∀ u : Fin Q.n,
          (Finset.univ.filter fun j : Fin Q.n =>
            j.val < k + 1 ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
            ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u).card =
          (Finset.univ.filter fun j : Fin Q.n =>
            j.val < k ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
            ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u).card +
          if Q.dist c u ≤ (R : WithTop ℝ) ∧ Q.dist c u < st1.best u then 1 else 0 := by
        intro u
        let A := Finset.univ.filter fun j : Fin Q.n =>
          j.val < k ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
          ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u
        let B := Finset.univ.filter fun j : Fin Q.n =>
          j.val < k + 1 ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
          ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u
        change B.card = A.card + _
        by_cases h : Q.dist c u ≤ (R : WithTop ℝ) ∧ Q.dist c u < st1.best u
        · rw [if_pos h]
          have hrec := (himp_eq_rec u).mp h
          have hBA : B = insert ⟨k, hk⟩ A := by
            ext j
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hjk1, hjR, hjmin⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | hjeq
              · exact Or.inr ⟨hjk, hjR, hjmin⟩
              · exact Or.inl (Fin.ext hjeq)
            · rintro (rfl | ⟨hjk, hjR, hjmin⟩)
              · exact ⟨Nat.lt_succ_self k, hrec.1, hrec.2⟩
              · exact ⟨Nat.lt_succ_of_lt hjk, hjR, hjmin⟩
          rw [hBA, Finset.card_insert_of_notMem (by simp [A])]
        · rw [if_neg h]
          have hnotrec : ¬ (Q.dist c u ≤ (R : WithTop ℝ) ∧ ∀ i : Fin Q.n, i.val < k → Q.dist c u < Q.dist (π i) u) :=
            fun hr => h ((himp_eq_rec u).mpr hr)
          have hBA : B = A := by
            ext j
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hjk1, hjR, hjmin⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | hjeq
              · exact ⟨hjk, hjR, hjmin⟩
              · exfalso
                have hjfin : j = ⟨k, hk⟩ := Fin.ext hjeq
                subst hjfin
                exact hnotrec ⟨hjR, hjmin⟩
            · rintro ⟨hjk, hjR, hjmin⟩
              exact ⟨Nat.lt_succ_of_lt hjk, hjR, hjmin⟩
          rw [hBA, add_zero]
      have hsum_step :
          (∑ u : Fin Q.n, (1 + (Q.adj u).length) *
            (Finset.univ.filter fun j : Fin Q.n =>
              j.val < k + 1 ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
              ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u).card) =
          (∑ u : Fin Q.n, (1 + (Q.adj u).length) *
            (Finset.univ.filter fun j : Fin Q.n =>
              j.val < k ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
              ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u).card) +
          (∑ u ∈ Finset.univ.filter (fun v : Fin Q.n =>
            Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v), (1 + (Q.adj u).length)) := by
        calc _ = ∑ u : Fin Q.n, ((1 + (Q.adj u).length) *
              (Finset.univ.filter fun j : Fin Q.n =>
                j.val < k ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
                ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u).card +
              (if Q.dist c u ≤ (R : WithTop ℝ) ∧ Q.dist c u < st1.best u then (1 + (Q.adj u).length) else 0)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [hcard_step u, mul_add]; split_ifs <;> simp
          _ = _ + ∑ u : Fin Q.n, (if Q.dist c u ≤ (R : WithTop ℝ) ∧ Q.dist c u < st1.best u
                then (1 + (Q.adj u).length) else 0) := Finset.sum_add_distrib
          _ = _ + _ := by rw [Finset.sum_filter]
      rw [hsum_step]
      have hmul : 60 * L * (k + 1 + ((∑ u : Fin Q.n, (1 + (Q.adj u).length) *
            (Finset.univ.filter fun j : Fin Q.n =>
              j.val < k ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
              ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u).card) +
            (∑ u ∈ Finset.univ.filter (fun v : Fin Q.n =>
              Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v), (1 + (Q.adj u).length)))) =
          60 * L * (k + ∑ u : Fin Q.n, (1 + (Q.adj u).length) *
            (Finset.univ.filter fun j : Fin Q.n =>
              j.val < k ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
              ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u).card) +
          60 * L * (1 + ∑ u ∈ Finset.univ.filter (fun v : Fin Q.n =>
            Q.dist c v ≤ (R : WithTop ℝ) ∧ Q.dist c v < st1.best v), (1 + (Q.adj u).length)) := by
        ring
      change (prunedCentersLoop Q R π k (by omega) (prunedInit Q)).cost +
          (prunedOneCenter Q c (k + 1) R st1).cost ≤ _
      omega

/-- Exact correctness and deterministic cost bound for `prunedMultiDijkstra` in terms of
`recordMinCount`. -/
theorem prunedMultiDijkstra_spec (Q : Multigraph) (R : ℝ) (hR : 0 ≤ R)
    (π : Equiv.Perm (Fin Q.n)) :
    (prunedMultiDijkstra Q R hR π).val = firstCoveringCenter Q.dist R π ∧
    (prunedMultiDijkstra Q R hR π).cost ≤
      60 * (Nat.log 2 (Q.n + 1) + 1) *
        (Q.n + ∑ u : Fin Q.n, (1 + (Q.adj u).length) * recordMinCount Q.dist R π u) +
      6 * Q.n := by
  have hloop := prunedCentersLoop_spec Q R hR π Q.n (le_refl Q.n)
  set stf := (prunedCentersLoop Q R π Q.n (le_refl Q.n) (prunedInit Q)).val
  unfold prunedMultiDijkstra
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  constructor
  · funext x
    have hne_none : stf.label x ≠ none := by
      intro hnone
      have hgt := (hloop.2.2.2.2.1 x).mp hnone (π.symm x) (π.symm x).isLt
      rw [Equiv.apply_symm_apply, Q.dist_self] at hgt
      exact not_lt_of_ge (WithTop.coe_le_coe.mpr hR) hgt
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne_none
    rw [hc, Option.getD_some]
    obtain ⟨j, _, hjc, hjR, hjfirst⟩ := hloop.2.2.2.2.2.1 x c hc
    rw [← hjc]
    exact (firstCoveringCenter_eq_of_first Q.dist π x j hjR hjfirst).symm
  · have hrec_eq : ∀ u : Fin Q.n,
        (Finset.univ.filter fun j : Fin Q.n =>
          j.val < Q.n ∧ Q.dist (π j) u ≤ (R : WithTop ℝ) ∧
          ∀ i : Fin Q.n, i.val < j.val → Q.dist (π j) u < Q.dist (π i) u).card =
        recordMinCount Q.dist R π u := by
      intro u; unfold recordMinCount; congr 1; ext j
      simp
    have hc := hloop.2.2.2.2.2.2
    simp only [hrec_eq] at hc
    omega

/-- Randomized center assignment at a fixed radius `R ≥ 0`: draw a uniform permutation `π` of
`Fin Q.n` via `uniformPerm`, then run `prunedMultiDijkstra Q R hR π`. -/
noncomputable def assignCentersScale (Q : Multigraph) (R : ℝ) (hR : 0 ≤ R) :
    LVComp (Fin Q.n → Fin Q.n) :=
  LVComp.seq (uniformPermutationCache Q.n) fun π =>
    LVComp.ofComp (prunedMultiDijkstra Q R hR π)

/-- Exact value distribution of `assignCentersScale`: the pushforward of `uniformPermPMF Q.n`
along `firstCoveringCenter Q.dist R`. -/
theorem valPMF_assignCentersScale (Q : Multigraph) (R : ℝ) (hR : 0 ≤ R) :
    valPMF (assignCentersScale Q R hR) =
      LVComp.pmfMap (fun π => firstCoveringCenter Q.dist R π) (uniformPermPMF Q.n) := by
  unfold assignCentersScale
  rw [valPMF_seq, uniformPermutationCache_valPMF]
  have hfun : (fun π : Equiv.Perm (Fin Q.n) =>
      valPMF (LVComp.ofComp (prunedMultiDijkstra Q R hR π))) =
      (fun π : Equiv.Perm (Fin Q.n) => PMF.pure (firstCoveringCenter Q.dist R π)) := by
    funext π
    rw [valPMF_ofComp, (prunedMultiDijkstra_spec Q R hR π).1]
  rw [hfun]
  rfl

/-- **Lemma 6.6 (`lem:record-min`)**:
For any graph `Q` with `Q.n ≤ t` (`2 ≤ t`) and any fixed radius `R ≥ 0`:
1. Every execution of `assignCentersScale Q R hR` assigns each vertex its exact first covering
   center within distance `R` for a uniformly random permutation `π`.
2. Conditional on `R`, its expected `LVComp` operation count is
   `≤ 300 * (Q.n + Q.m) * (uParam t)^2`. -/
theorem lem_record_min {t : ℕ} (ht : 2 ≤ t) (Q : Multigraph) (hn : Q.n ≤ t)
    (R : ℝ) (hR : 0 ≤ R) :
    valPMF (assignCentersScale Q R hR) =
      LVComp.pmfMap (fun π => firstCoveringCenter Q.dist R π) (uniformPermPMF Q.n) ∧
    LVComp.expectedCost (assignCentersScale Q R hR) ≤
      400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) := by
  refine ⟨valPMF_assignCentersScale Q R hR, ?_⟩
  unfold assignCentersScale
  rw [seq_expectedCost_exact, uniformPermutationCache_valPMF]
  have hcost_perm : LVComp.expectedCost (uniformPermutationCache Q.n) ≤ 44 * (Q.n : ENNReal) :=
    uniformPermutationCache_expectedCost Q.n
  set L := Nat.log 2 (Q.n + 1) + 1
  have hu_ge2 : 2 ≤ uParam t := by
    unfold uParam
    have h4 : 2 ^ 1 < t + 2 := by omega
    have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr h4
    omega
  have hL_le_u : L ≤ uParam t := by
    dsimp only [L]
    unfold uParam
    have hpow : 2 ^ Nat.log 2 (Q.n + 1) ≤ Q.n + 1 := Nat.pow_log_le_self 2 (by omega)
    have hlt : 2 ^ Nat.log 2 (Q.n + 1) < t + 2 := by omega
    have hclog := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr hlt
    omega
  have hfac_pos : (0 : ℝ) < (Nat.factorial Q.n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos Q.n)
  have hsum_deg : ∑ u : Fin Q.n, (1 + (Q.adj u).length) ≤ Q.n + 2 * Q.m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have := Q.adj_sum_len
    omega
  have hharm_le : harmonicReal Q.n ≤ (uParam t : ℝ) := by
    have hmono : harmonicReal Q.n ≤ harmonicReal t := harmonicReal_mono hn
    exact hmono.trans (harmonicReal_le_uParam t)
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin Q.n)) : ℝ) = (Nat.factorial Q.n : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have havg_real :
      (∑ π : Equiv.Perm (Fin Q.n),
        ((prunedMultiDijkstra Q R hR π).cost : ℝ)) ≤
      (Nat.factorial Q.n : ℝ) *
        (60 * (L : ℝ) * ((Q.n : ℝ) + ((Q.n : ℝ) + 2 * (Q.m : ℝ)) * (uParam t : ℝ)) +
         6 * (Q.n : ℝ)) := by
    have hstep1 :
        ∑ π : Equiv.Perm (Fin Q.n), ((prunedMultiDijkstra Q R hR π).cost : ℝ) ≤
        ∑ π : Equiv.Perm (Fin Q.n),
          (60 * (L : ℝ) * ((Q.n : ℝ) +
            ∑ u : Fin Q.n, ((1 + (Q.adj u).length : ℕ) : ℝ) * (recordMinCount Q.dist R π u : ℝ)) +
           6 * (Q.n : ℝ)) := by
      refine Finset.sum_le_sum fun π _ => ?_
      have hle := (prunedMultiDijkstra_spec Q R hR π).2
      have hcast : ((prunedMultiDijkstra Q R hR π).cost : ℝ) ≤
          ((60 * L * (Q.n + ∑ u : Fin Q.n, (1 + (Q.adj u).length) * recordMinCount Q.dist R π u) +
            6 * Q.n : ℕ) : ℝ) := Nat.cast_le.mpr hle
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hcast
    have hstep2 :
        ∑ π : Equiv.Perm (Fin Q.n),
          (60 * (L : ℝ) * ((Q.n : ℝ) +
            ∑ u : Fin Q.n, ((1 + (Q.adj u).length : ℕ) : ℝ) * (recordMinCount Q.dist R π u : ℝ)) +
           6 * (Q.n : ℝ)) =
        (Nat.factorial Q.n : ℝ) * (60 * (L : ℝ) * (Q.n : ℝ) + 6 * (Q.n : ℝ)) +
        60 * (L : ℝ) * ∑ u : Fin Q.n, ((1 + (Q.adj u).length : ℕ) : ℝ) *
          (∑ π : Equiv.Perm (Fin Q.n), (recordMinCount Q.dist R π u : ℝ)) := by
      have hcard_univ : ((Finset.univ : Finset (Equiv.Perm (Fin Q.n))).card : ℝ) = (Nat.factorial Q.n : ℝ) := by
        rw [Finset.card_univ, hcard_perm]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_univ,
        ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      ring
    have hstep3 :
        ∑ u : Fin Q.n, ((1 + (Q.adj u).length : ℕ) : ℝ) *
          (∑ π : Equiv.Perm (Fin Q.n), (recordMinCount Q.dist R π u : ℝ)) ≤
        ((Q.n : ℝ) + 2 * (Q.m : ℝ)) * ((Nat.factorial Q.n : ℝ) * (uParam t : ℝ)) := by
      have h1 : ∀ u : Fin Q.n,
          ∑ π : Equiv.Perm (Fin Q.n), (recordMinCount Q.dist R π u : ℝ) ≤
          (Nat.factorial Q.n : ℝ) * (uParam t : ℝ) := by
        intro u
        have hrec := avg_recordMinCount_le Q.dist R u
        rw [hcard_perm, div_le_iff₀ hfac_pos] at hrec
        calc ∑ π : Equiv.Perm (Fin Q.n), (recordMinCount Q.dist R π u : ℝ)
            ≤ harmonicReal Q.n * (Nat.factorial Q.n : ℝ) := hrec
          _ = (Nat.factorial Q.n : ℝ) * harmonicReal Q.n := mul_comm _ _
          _ ≤ (Nat.factorial Q.n : ℝ) * (uParam t : ℝ) :=
              mul_le_mul_of_nonneg_left hharm_le (le_of_lt hfac_pos)
      calc ∑ u : Fin Q.n, ((1 + (Q.adj u).length : ℕ) : ℝ) *
              (∑ π : Equiv.Perm (Fin Q.n), (recordMinCount Q.dist R π u : ℝ))
          ≤ ∑ u : Fin Q.n, ((1 + (Q.adj u).length : ℕ) : ℝ) *
              ((Nat.factorial Q.n : ℝ) * (uParam t : ℝ)) := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h1 u) (Nat.cast_nonneg _)
        _ = (∑ u : Fin Q.n, ((1 + (Q.adj u).length : ℕ) : ℝ)) *
              ((Nat.factorial Q.n : ℝ) * (uParam t : ℝ)) := (Finset.sum_mul ..).symm
        _ ≤ ((Q.n : ℝ) + 2 * (Q.m : ℝ)) * ((Nat.factorial Q.n : ℝ) * (uParam t : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := Nat.cast_le (α := ℝ).mpr hsum_deg
            simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul] using this
    calc _ ≤ _ := hstep1
      _ = _ := hstep2
      _ ≤ (Nat.factorial Q.n : ℝ) * (60 * (L : ℝ) * (Q.n : ℝ) + 6 * (Q.n : ℝ)) +
          60 * (L : ℝ) * (((Q.n : ℝ) + 2 * (Q.m : ℝ)) * ((Nat.factorial Q.n : ℝ) * (uParam t : ℝ))) := by
          gcongr
      _ = _ := by ring
  have htsum_le :
      (∑' π : Equiv.Perm (Fin Q.n),
        uniformPermPMF Q.n π * LVComp.expectedCost (LVComp.ofComp (prunedMultiDijkstra Q R hR π))) ≤
      ENNReal.ofReal (60 * (L : ℝ) * ((Q.n : ℝ) + ((Q.n : ℝ) + 2 * (Q.m : ℝ)) * (uParam t : ℝ)) +
        6 * (Q.n : ℝ)) := by
    rw [tsum_fintype]
    have hterm : ∀ π : Equiv.Perm (Fin Q.n),
        uniformPermPMF Q.n π * LVComp.expectedCost (LVComp.ofComp (prunedMultiDijkstra Q R hR π)) =
        ENNReal.ofReal (((prunedMultiDijkstra Q R hR π).cost : ℝ) / (Nat.factorial Q.n : ℝ)) := by
      intro π
      have hof : LVComp.expectedCost (LVComp.ofComp (prunedMultiDijkstra Q R hR π)) =
          ((prunedMultiDijkstra Q R hR π).cost : ENNReal) := by
        simp [LVComp.expectedCost, LVComp.ofComp]
      rw [hof, uniformPermPMF_apply, Fintype.card_perm, Fintype.card_fin]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_inv_of_pos hfac_pos,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hfac_pos, mul_comm]
    exact havg_real
  have hL_real : (L : ℝ) ≤ (uParam t : ℝ) := Nat.cast_le.mpr hL_le_u
  have hu_real : (2 : ℝ) ≤ (uParam t : ℝ) := by exact_mod_cast hu_ge2
  have hbd_real :
      (44 * (Q.n : ℝ)) +
        (60 * (L : ℝ) * ((Q.n : ℝ) + ((Q.n : ℝ) + 2 * (Q.m : ℝ)) * (uParam t : ℝ)) + 6 * (Q.n : ℝ)) ≤
      400 * (((Q.n : ℝ) + (Q.m : ℝ)) * (uParam t : ℝ) ^ 2) := by
    have hqn : (0 : ℝ) ≤ (Q.n : ℝ) := Nat.cast_nonneg _
    have hqm : (0 : ℝ) ≤ (Q.m : ℝ) := Nat.cast_nonneg _
    have h1 : (L : ℝ) * ((Q.n : ℝ) + ((Q.n : ℝ) + 2 * (Q.m : ℝ)) * (uParam t : ℝ)) ≤
        (uParam t : ℝ) * ((Q.n : ℝ) * (uParam t : ℝ) + ((Q.n : ℝ) + 2 * (Q.m : ℝ)) * (uParam t : ℝ)) := by
      refine mul_le_mul hL_real ?_ (by positivity) (by positivity)
      have : (Q.n : ℝ) ≤ (Q.n : ℝ) * (uParam t : ℝ) := le_mul_of_one_le_right hqn (by linarith)
      linarith
    have h2 : (Q.n : ℝ) ≤ ((Q.n : ℝ) + (Q.m : ℝ)) * (uParam t : ℝ) ^ 2 := by
      have hu2 : (1 : ℝ) ≤ (uParam t : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hPermutation_eq : (44 * (Q.n : ENNReal)) = ENNReal.ofReal (44 * (Q.n : ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have h400_eq : (400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2)) =
      ENNReal.ofReal (400 * (((Q.n : ℝ) + (Q.m : ℝ)) * (uParam t : ℝ) ^ 2)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  calc LVComp.expectedCost (uniformPermutationCache Q.n) +
        ∑' π, uniformPermPMF Q.n π * LVComp.expectedCost (LVComp.ofComp (prunedMultiDijkstra Q R hR π))
      ≤ ENNReal.ofReal (44 * (Q.n : ℝ)) +
        ENNReal.ofReal (60 * (L : ℝ) * ((Q.n : ℝ) + ((Q.n : ℝ) + 2 * (Q.m : ℝ)) * (uParam t : ℝ)) +
          6 * (Q.n : ℝ)) := add_le_add (hPermutation_eq ▸ hcost_perm) htsum_le
    _ = ENNReal.ofReal ((44 * (Q.n : ℝ)) +
        (60 * (L : ℝ) * ((Q.n : ℝ) + ((Q.n : ℝ) + 2 * (Q.m : ℝ)) * (uParam t : ℝ)) +
          6 * (Q.n : ℝ))) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (400 * (((Q.n : ℝ) + (Q.m : ℝ)) * (uParam t : ℝ) ^ 2)) :=
        ENNReal.ofReal_le_ofReal hbd_real
    _ = 400 * ((Q.n + Q.m : ENNReal) * (uParam t : ENNReal) ^ 2) := h400_eq.symm

/-- Reducible scaled multigraph `2^k * Q` so `(scaleGraphPow2Val Q k).n` is definitionally `Q.n`. -/
abbrev scaleGraphPow2Val (Q : Multigraph) (k : ℕ) : Multigraph :=
  { n := Q.n
    m := Q.m
    u := Q.u
    v := Q.v
    w := fun e => (2 : ℝ) ^ k * Q.w e
    w_nonneg := fun e => mul_nonneg (by positivity) (Q.w_nonneg e)
    adj := Q.adj
    adj_mem := Q.adj_mem
    adj_nodup := Q.adj_nodup
    adj_sum_len := Q.adj_sum_len }

/-- Fill the actual scaled-weight array, retaining every computed double. -/
noncomputable def scaleRoutingWeights (Q : Multigraph) (k : ℕ) :
    (i : ℕ)  →  i  ≤  Q.m  →  (Fin Q.m  →  ℝ)  →  Comp (Fin Q.m  →  ℝ)
  | 0,_,initial =>Comp.pure initial
  | i+1,hi,initial =>
    Comp.bind (scaleRoutingWeights Q k i (by omega) initial) fun previous =>
    Comp.bind (Comp.doubleReal k (Q.w ⟨i,hi⟩)) fun weight =>
      Comp.emit .arrayWrite (Function.update previous ⟨i,hi⟩ weight)

 theorem scaleRoutingWeights_val (Q : Multigraph) (k : ℕ) :
    ∀i hi initial e,(scaleRoutingWeights Q k i hi initial).val e=
      if e.val < i then (2:ℝ)^k*Q.w e else initial e := by
  intro i
  induction i with
  | zero =>intro hi initial e;simp [scaleRoutingWeights]
  | succ i ih =>
    intro hi initial e
    simp only [scaleRoutingWeights,Comp.bind_val',Comp.doubleReal_val,Comp.emit_val]
    by_cases same : e=(⟨i,hi⟩ : Fin Q.m)
    · subst e
      simp [Function.update_self]
    · rw [Function.update_of_ne same,ih]
      have different : e.val≠i := fun h =>same (Fin.ext h)
      by_cases before : e.val < i
      · simp [before,Nat.lt_succ_of_lt before]
      · have after : i+1  ≤  e.val := by omega
        simp [before,not_lt.mpr after]

 theorem scaleRoutingWeights_cost (Q : Multigraph) (k : ℕ) :
    ∀i hi initial,(scaleRoutingWeights Q k i hi initial).cost  ≤  i*(5*k+3) := by
  intro i
  induction i with
  | zero =>intro hi initial;simp [scaleRoutingWeights]
  | succ i ih =>
    intro hi initial
    simp only [scaleRoutingWeights,Comp.bind_cost',Comp.doubleReal_cost,Comp.emit_cost]
    have h := ih (by omega) initial
    have expansion : (i+1)*(5*k+3)=i*(5*k+3)+(5*k+3) := by ring
    rw [expansion]
    omega

/-- Scale by additions and return the computed weight array. Structural graph
fields stay shared with the input because scaling preserves incidence. -/
noncomputable def scaleGraphPow2 (Q : Multigraph) (k : ℕ) : Comp Multigraph :=
  let run := scaleRoutingWeights Q k Q.m (le_refl _) (fun _=>0)
  have weights : run.val=(fun e =>(2:ℝ)^k*Q.w e) := by
    funext e
    rw [scaleRoutingWeights_val]
    exact if_pos e.isLt
  let actual : Multigraph := {Q with
    w := run.val
    w_nonneg := by
      intro e
      rw [weights]
      exact mul_nonneg (by positivity) (Q.w_nonneg e) }
  ⟨actual,run.trace⟩

 theorem scaleGraphPow2_val (Q : Multigraph) (k : ℕ) :
    (scaleGraphPow2 Q k).val=scaleGraphPow2Val Q k := by
  have weights : (scaleRoutingWeights Q k Q.m (le_refl _) (fun _=>0)).val=
      (fun e =>(2:ℝ)^k*Q.w e) := by
    funext e
    rw [scaleRoutingWeights_val]
    exact if_pos e.isLt
  dsimp only [scaleGraphPow2,scaleGraphPow2Val]
  simp only [weights]

 theorem scaleGraphPow2_cost_le (Q : Multigraph) (k : ℕ) :
    (scaleGraphPow2 Q k).cost  ≤  Q.m*(5*k+3) :=
  scaleRoutingWeights_cost Q k Q.m (le_refl _) _

/-- Scaling all edge weights of `Q` by a positive constant `c > 0` scales all shortest-path
distances by `c`. -/
theorem dist_scaleGraph_eq (Q : Multigraph) (c : ℝ) (hc : 0 < c) :
    let Qs : Multigraph :=
      { n := Q.n, m := Q.m, u := Q.u, v := Q.v, w := fun e => c * Q.w e,
        w_nonneg := fun e => mul_nonneg hc.le (Q.w_nonneg e),
        adj := Q.adj, adj_mem := Q.adj_mem, adj_nodup := Q.adj_nodup,
        adj_sum_len := Q.adj_sum_len }
    ∀ x y : Fin Q.n,
      (Qs.dist x y = ⊤ ↔ Q.dist x y = ⊤) ∧
      (∀ d : ℝ, Q.dist x y = (d : WithTop ℝ) → Qs.dist x y = ((c * d : ℝ) : WithTop ℝ)) := by
  intro Qs x y
  -- Walks in `Q` and `Qs` are in exact bijection with `p'.len = c * p.len`.
  have hmap_to : ∀ {a b : Fin Q.n} (p : Q.Walk a b),
      ∃ p' : Qs.Walk a b, p'.len = c * p.len := by
    intro a b p
    induction p with
    | nil u => exact ⟨Multigraph.Walk.nil (G := Qs) u, by simp [Multigraph.Walk.len]⟩
    | cons e hstep rest ih =>
      obtain ⟨r', hr'⟩ := ih
      refine ⟨Multigraph.Walk.cons (G := Qs) e hstep r', ?_⟩
      simp only [Multigraph.Walk.len, Qs, hr']; ring
  have hmap_from : ∀ {a b : Fin Qs.n} (p' : Qs.Walk a b),
      ∃ p : Q.Walk a b, p'.len = c * p.len := by
    intro a b p'
    induction p' with
    | nil u => exact ⟨Multigraph.Walk.nil (G := Q) u, by simp [Multigraph.Walk.len]⟩
    | cons e hstep rest ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨Multigraph.Walk.cons (G := Q) e hstep r, ?_⟩
      simp only [Multigraph.Walk.len, Qs, hr]; ring
  have hreach_iff : Qs.Reachable x y ↔ Q.Reachable x y := by
    constructor
    · rintro ⟨p'⟩; obtain ⟨p, _⟩ := hmap_from p'; exact ⟨p⟩
    · rintro ⟨p⟩; obtain ⟨p', _⟩ := hmap_to p; exact ⟨p'⟩
  constructor
  · rw [Qs.dist_eq_top_iff, Q.dist_eq_top_iff, hreach_iff]
  · intro d hd
    have hr : Q.Reachable x y := by
      by_contra hnr
      rw [(Q.dist_eq_top_iff x y).mpr hnr] at hd
      exact WithTop.coe_ne_top hd.symm
    obtain ⟨d', hd', _, ⟨p', hp'⟩, hmin'⟩ := Qs.dist_eq_coe_of_reachable (hreach_iff.mpr hr)
    obtain ⟨d0, hd0, _, ⟨p, hp⟩, hmin⟩ := Q.dist_eq_coe_of_reachable hr
    have hd_eq : d0 = d := WithTop.coe_inj.mp (hd0.symm.trans hd)
    subst hd_eq
    rw [hd']
    congr 1
    apply le_antisymm
    · obtain ⟨q', hq'⟩ := hmap_to p
      have h1 := hmin' q'
      rw [hq', hp] at h1
      exact h1
    · obtain ⟨q, hq⟩ := hmap_from p'
      have h1 := hmin q
      have h2 : c * d0 ≤ c * q.len := mul_le_mul_of_nonneg_left h1 hc.le
      linarith

/-- Scaling all edge weights and the radius `R` by a positive constant `c > 0` leaves
`firstCoveringCenter` completely unchanged! -/
theorem firstCoveringCenter_scaleGraph (Q : Multigraph) (c : ℝ) (hc : 0 < c) (R : ℝ)
    (π : Equiv.Perm (Fin Q.n)) :
    let Qs : Multigraph :=
      { n := Q.n, m := Q.m, u := Q.u, v := Q.v, w := fun e => c * Q.w e,
        w_nonneg := fun e => mul_nonneg hc.le (Q.w_nonneg e),
        adj := Q.adj, adj_mem := Q.adj_mem, adj_nodup := Q.adj_nodup,
        adj_sum_len := Q.adj_sum_len }
    firstCoveringCenter Qs.dist (c * R) π = firstCoveringCenter Q.dist R π := by
  intro Qs
  have hle_iff : ∀ u v : Fin Q.n, Qs.dist u v ≤ ((c * R : ℝ) : WithTop ℝ) ↔ Q.dist u v ≤ (R : WithTop ℝ) := by
    intro u v
    have hsc := dist_scaleGraph_eq Q c hc u v
    cases hd : Q.dist u v with
    | top =>
      rw [hsc.1.mpr hd, top_le_iff, top_le_iff]
      exact ⟨fun h => absurd h WithTop.coe_ne_top, fun h => absurd h WithTop.coe_ne_top⟩
    | coe d =>
      rw [hsc.2 d hd]
      simp only [WithTop.coe_le_coe]
      exact mul_le_mul_iff_right₀ hc
  funext x
  unfold firstCoveringCenter
  have hfilt : (Finset.univ.filter fun k : Fin Qs.n => Qs.dist (π k) x ≤ ((c * R : ℝ) : WithTop ℝ)) =
      (Finset.univ.filter fun k : Fin Q.n => Q.dist (π k) x ≤ (R : WithTop ℝ)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hle_iff]
  dsimp only [Qs] at hfilt ⊢
  rw [hfilt]

end SSSP.Routing
