import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Searches, Topological Sort, Counting Sort, Linear Selection, and Dijkstra
(Section 3.1, Lemmas 3.1 and 3.2)

Formalizes all basic deterministic graph and selection primitives inside `Comp`:
1. Graph searches (BFS & DFS, plus full spanning forest) in `O(k + l)` ops.
2. Topological sorting of finite DAGs (Kahn's algorithm) in `O(k + l)` ops.
3. Stable counting sort of `p` records with keys in `Fin k` in `O(p + k)` ops.
4. Linear-time selection (BFPRT median-of-medians) in `O(p)` comparisons and word ops,
   proving the `7p/10 + O(1)` and `9p/10 + O(1)` recurrence bounds.
5. Indexed binary min-heap (`O(1 + log(k + 1))` per op) and Dijkstra's search on
   nonnegative-weighted `Multigraph`s and `WeightedDigraph`s with optional radius cutoff:
   - Binary-heap version in `O((k + l) * (1 + log(k + 1)))` ops.
   - Dense array-scan version (`dijkstraDense`) returning exact `SSSPOutput` with
     `IsShortestPathTree` in `O(k^2 + l)` ops.
-/

set_option autoImplicit false

namespace SSSP.Primitives

open SSSP.Model

/-! ## Part 1: Directed Graphs and Graph Searches (BFS / DFS / Spanning Forest) -/

/-- An adjacency-list directed graph on `k` vertices and at most `l` arcs. -/
structure Digraph where
  k : ℕ
  l : ℕ
  adj : Fin k → List (Fin k)
  adj_sum_len : (∑ x : Fin k, (adj x).length) ≤ l

namespace Digraph

/-- A directed walk in `G` from `x` to `y`. -/
inductive Walk (G : Digraph) : Fin G.k → Fin G.k → Type
  | nil (x : Fin G.k) : Walk G x x
  | cons {x y z : Fin G.k} (h : y ∈ G.adj x) (rest : Walk G y z) : Walk G x z

def Walk.edges {G : Digraph} : ∀ {x y : Fin G.k}, G.Walk x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.edges + 1

def Walk.append {G : Digraph} : ∀ {x y z : Fin G.k}, G.Walk x y → G.Walk y z → G.Walk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h rest, q => .cons h (rest.append q)

/-- Directed reachability in `G`. -/
def Reachable (G : Digraph) (x y : Fin G.k) : Prop := Nonempty (G.Walk x y)

theorem reachable_refl (G : Digraph) (x : Fin G.k) : G.Reachable x x := ⟨.nil x⟩

theorem reachable_step (G : Digraph) {x y z : Fin G.k} (h : G.Reachable x y)
    (he : z ∈ G.adj y) : G.Reachable x z :=
  let ⟨p⟩ := h
  ⟨p.append (.cons he (.nil z))⟩

/-- A directed graph is acyclic (a DAG) if it has no nonempty closed directed walk. -/
def IsDAG (G : Digraph) : Prop :=
  ∀ (v : Fin G.k) (p : G.Walk v v), p.edges = 0

end Digraph

/-- Convert an undirected `Multigraph` to its symmetric `Digraph` on `G.n` vertices
and at most `2 * G.m` directed arcs. -/
def multigraphToDigraph (G : Multigraph) : Digraph where
  k := G.n
  l := 2 * G.m
  adj := fun x => (G.adj x).map (G.otherEnd x)
  adj_sum_len := by
    simpa [List.length_map] using G.adj_sum_len

private theorem multigraphToDigraph_walk_to_mg (G : Multigraph) :
    ∀ {a b : Fin G.n}, (multigraphToDigraph G).Walk a b → G.Reachable a b
  | _, _, .nil x => G.reachable_refl x
  | x, _, .cons h rest => by
    obtain ⟨e, he, hy⟩ := List.mem_map.mp h
    have hstep := G.edgeStep_otherEnd ((G.adj_mem x e).mp he)
    rw [hy] at hstep
    exact G.reachable_trans ⟨.cons e hstep (.nil _)⟩ (multigraphToDigraph_walk_to_mg G rest)

private theorem mg_walk_to_digraph (G : Multigraph) :
    ∀ {a b : Fin G.n}, G.Walk a b → (multigraphToDigraph G).Reachable a b
  | _, _, .nil x => (multigraphToDigraph G).reachable_refl x
  | x, _, @Multigraph.Walk.cons _ _ y _ e hstep rest => by
    have he : e ∈ G.adj x := (G.adj_mem x e).mpr (by
      rcases hstep with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2)
    have hoth : G.otherEnd x e = y := by
      unfold Multigraph.otherEnd
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · by_cases hu : G.u e = x
        · simp only [hu, ↓reduceIte]; rw [h2, ← hu, h1]
        · simp only [hu, ↓reduceIte]; exact h1
    have hmem : y ∈ (multigraphToDigraph G).adj x := List.mem_map.mpr ⟨e, he, hoth⟩
    obtain ⟨q⟩ := mg_walk_to_digraph G rest
    exact ⟨.cons hmem q⟩

theorem multigraphToDigraph_reachable_iff (G : Multigraph) (s v : Fin G.n) :
    (multigraphToDigraph G).Reachable s v ↔ G.Reachable s v :=
  ⟨fun ⟨p⟩ => multigraphToDigraph_walk_to_mg G p, fun ⟨p⟩ => mg_walk_to_digraph G p⟩

/-- Result of a graph search on `k` vertices. -/
structure SearchResult (k : ℕ) where
  visited : Fin k → Bool
  order : List (Fin k)
  parent : Fin k → Option (Fin k)

/-- Internal state of a graph search (used for BFS with two-list FIFO queue). -/
private structure BFSState (k : ℕ) where
  visited : Fin k → Bool
  processed : Fin k → Bool
  parent : Fin k → Option (Fin k)
  depth : Fin k → ℕ
  orderRev : List (Fin k)
  front : List (Fin k)
  back : List (Fin k)

/-- Reverse a list in `Comp`, costing `l.length` operations. -/
def reverseComp {α : Type} (l : List α) : Comp (List α) :=
  Comp.emitN .arrayRead l.length l.reverse

private def bfsScanAdj {k : ℕ} (u : Fin k) (st : BFSState k) :
    List (Fin k) → Comp (BFSState k)
  | [] => Comp.pure st
  | w :: ws =>
    Comp.bind (Comp.emit .arrayRead (st.visited w)) fun vis =>
      if vis then
        bfsScanAdj u st ws
      else
        Comp.bind (Comp.emitN .arrayWrite 4
          { st with
            visited := Function.update st.visited w true
            parent := Function.update st.parent w (some u)
            depth := Function.update st.depth w (st.depth u + 1)
            back := w :: st.back }) fun st' =>
          bfsScanAdj u st' ws

private def bfsLoop (G : Digraph) : ℕ → BFSState G.k → Comp (BFSState G.k)
  | 0, st => Comp.pure st
  | fuel + 1, st =>
    match st.front with
    | u :: rest =>
      Comp.bind (Comp.emitN .arrayWrite 2
        { st with
          processed := Function.update st.processed u true
          orderRev := u :: st.orderRev
          front := rest }) fun st1 =>
        Comp.bind (bfsScanAdj u st1 (G.adj u)) fun st2 =>
          bfsLoop G fuel st2
    | [] =>
      match st.back with
      | [] => Comp.pure st
      | b :: bs =>
        Comp.bind (reverseComp (b :: bs)) fun rev =>
          match rev with
          | [] => Comp.pure { st with back := [] }
          | u :: rest =>
            Comp.bind (Comp.emitN .arrayWrite 2
              { st with
                processed := Function.update st.processed u true
                orderRev := u :: st.orderRev
                front := rest
                back := [] }) fun st1 =>
              Comp.bind (bfsScanAdj u st1 (G.adj u)) fun st2 =>
                bfsLoop G fuel st2

private def bfsInitState (G : Digraph) (s : Fin G.k) : BFSState G.k :=
  { visited := Function.update (fun _ => false) s true
    processed := fun _ => false
    parent := fun _ => none
    depth := fun _ => 0
    orderRev := []
    front := [s]
    back := [] }

/-- Breadth-first search from source `s` in `G`. -/
def bfs (G : Digraph) (s : Fin G.k) : Comp (SearchResult G.k) :=
  Comp.bind (Comp.emitN .arrayWrite (3 * G.k + 2) (bfsInitState G s)) fun st0 =>
    Comp.bind (bfsLoop G G.k st0) fun stf =>
      Comp.bind (reverseComp stf.orderRev) fun ord =>
        Comp.pure ⟨stf.visited, ord, stf.parent⟩

/-- Multi-source / forest BFS invariant parameterized by a reachability predicate `R`. -/
private structure BFSForestInv (G : Digraph) (R : Fin G.k → Prop) (st : BFSState G.k) : Prop where
  vis_R : ∀ v, st.visited v = true → R v
  R_closed : ∀ u w, R u → w ∈ G.adj u → R w
  proc_vis : ∀ v, st.processed v = true → st.visited v = true
  proc_closed : ∀ u, st.processed u = true → ∀ w ∈ G.adj u, st.visited w = true
  queue_nodup : (st.front ++ st.back).Nodup
  queue_mem : ∀ v, v ∈ st.front ++ st.back ↔ st.visited v = true ∧ st.processed v = false
  order_nodup : st.orderRev.Nodup
  order_mem : ∀ v, v ∈ st.orderRev ↔ st.processed v = true
  parent_vis : ∀ v p, st.parent v = some p → st.visited v = true ∧ st.visited p = true
  parent_arc : ∀ v p, st.parent v = some p → v ∈ G.adj p ∧ st.depth p < st.depth v

private def bfsUnvisCount {k : ℕ} (st : BFSState k) : ℕ :=
  (Finset.univ.filter fun v : Fin k => st.visited v = false).card

private def bfsUnprocCount {k : ℕ} (st : BFSState k) : ℕ :=
  (Finset.univ.filter fun v : Fin k => st.processed v = false).card

private def bfsRemEdges (G : Digraph) (st : BFSState G.k) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun v : Fin G.k => st.processed v = false), (G.adj u).length

private theorem bfsScanAdj_spec {G : Digraph} {R : Fin G.k → Prop} {u : Fin G.k}
    (st : BFSState G.k) (ws : List (Fin G.k))
    (hu_vis : st.visited u = true)
    (hws : ∀ w ∈ ws, w ∈ G.adj u)
    (hvr : ∀ v, st.visited v = true → R v)
    (hRc : ∀ a b, R a → b ∈ G.adj a → R b)
    (hpv : ∀ v, st.processed v = true → st.visited v = true)
    (hqn : (st.front ++ st.back).Nodup)
    (hqm : ∀ v, v ∈ st.front ++ st.back ↔ st.visited v = true ∧ st.processed v = false)
    (hpVis : ∀ v p, st.parent v = some p → st.visited v = true ∧ st.visited p = true)
    (hpArc : ∀ v p, st.parent v = some p → v ∈ G.adj p ∧ st.depth p < st.depth v) :
    let st' := (bfsScanAdj u st ws).val
    st'.processed = st.processed ∧
    st'.orderRev = st.orderRev ∧
    st'.front = st.front ∧
    (∀ v, st.visited v = true → st'.visited v = true) ∧
    (∀ v, st.visited v = true → st'.parent v = st.parent v) ∧
    (∀ v, st.visited v = false → st'.visited v = true → (st'.parent v).isSome) ∧
    (∀ w ∈ ws, st'.visited w = true) ∧
    (∀ v, st'.visited v = true → R v) ∧
    (∀ v, st'.processed v = true → st'.visited v = true) ∧
    (st'.front ++ st'.back).Nodup ∧
    (∀ v, v ∈ st'.front ++ st'.back ↔ st'.visited v = true ∧ st'.processed v = false) ∧
    (∀ v p, st'.parent v = some p → st'.visited v = true ∧ st'.visited p = true) ∧
    (∀ v p, st'.parent v = some p → v ∈ G.adj p ∧ st'.depth p < st'.depth v) ∧
    (bfsScanAdj u st ws).cost + st'.back.length + 2 * bfsUnvisCount st' ≤
      5 * ws.length + st.back.length + 2 * bfsUnvisCount st := by
  induction ws generalizing st with
  | nil =>
    simp only [bfsScanAdj, Comp.pure_val, Comp.pure_cost, List.length_nil]
    refine ⟨trivial, trivial, trivial, fun _ h => h, fun _ _ => trivial,
      fun v h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2,
      fun _ h => absurd h List.not_mem_nil,
      hvr, hpv, hqn, hqm, hpVis, hpArc, by omega⟩
  | cons w rest ih =>
    unfold bfsScanAdj
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.length_cons]
    by_cases hw : st.visited w = true
    · simp only [hw, ↓reduceIte]
      have hrest := ih st hu_vis (fun z hz => hws z (List.mem_cons_of_mem _ hz))
        hvr hpv hqn hqm hpVis hpArc
      refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1,
        hrest.2.2.2.2.2.1, ?_, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
        hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1,
        hrest.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.1, by omega⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hrest.2.2.2.1 z hw
      · exact hrest.2.2.2.2.2.2.1 z hz'
    · have hwF : st.visited w = false := Bool.eq_false_iff.mpr hw
      simp only [hwF, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
        Comp.emitN_val, Comp.emitN_cost]
      set st1 : BFSState G.k :=
        { st with
          visited := Function.update st.visited w true
          parent := Function.update st.parent w (some u)
          depth := Function.update st.depth w (st.depth u + 1)
          back := w :: st.back }
      have hwu_ne : w ≠ u := by intro h; rw [h, hu_vis] at hwF; exact Bool.noConfusion hwF
      have hw_not_proc : st.processed w = false := by
        by_contra hp
        have hpt : st.processed w = true := by cases h : st.processed w <;> simp_all
        have := hpv w hpt; rw [hwF] at this; exact Bool.noConfusion this
      have hw_not_q : w ∉ st.front ++ st.back := by
        intro hm; have := (hqm w).mp hm; rw [hwF] at this; exact Bool.noConfusion this.1
      have hunvis_drop : bfsUnvisCount st1 + 1 = bfsUnvisCount st := by
        unfold bfsUnvisCount
        have hfilt : (Finset.univ.filter fun v : Fin G.k => st.visited v = false) =
            insert w (Finset.univ.filter fun v : Fin G.k => st1.visited v = false) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, st1]
          by_cases hvw : v = w
          · rw [hvw]; simp [hwF]
          · simp [hvw, Function.update_of_ne hvw]
        have hnotmem : w ∉ Finset.univ.filter (fun v : Fin G.k => st1.visited v = false) := by
          simp [st1]
        rw [hfilt, Finset.card_insert_of_notMem hnotmem]
      have hst1_vis_u : st1.visited u = true := by
        simp [st1, Function.update_of_ne hwu_ne.symm, hu_vis]
      have hst1_vr : ∀ v, st1.visited v = true → R v := by
        intro v hv
        by_cases hvw : v = w
        · rw [hvw]; exact hRc u w (hvr u hu_vis) (hws w (List.mem_cons_self ..))
        · simp only [st1, Function.update_of_ne hvw] at hv; exact hvr v hv
      have hst1_pv : ∀ v, st1.processed v = true → st1.visited v = true := by
        intro v hv
        by_cases hvw : v = w
        · rw [hvw]; simp [st1]
        · simp only [st1, Function.update_of_ne hvw]; exact hpv v hv
      have hst1_qn : (st1.front ++ st1.back).Nodup := by
        have hperm : (st1.front ++ st1.back).Perm (w :: (st.front ++ st.back)) := by
          simpa [st1] using List.perm_middle
        exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw_not_q, hqn⟩)
      have hst1_qm : ∀ v, v ∈ st1.front ++ st1.back ↔ st1.visited v = true ∧ st1.processed v = false := by
        intro v
        simp only [st1, List.mem_append, List.mem_cons]
        by_cases hvw : v = w
        · rw [hvw]; simp [hw_not_proc]
        · simp only [Function.update_of_ne hvw]
          have := hqm v
          simp only [List.mem_append] at this
          tauto
      have hst1_pVis : ∀ v p, st1.parent v = some p → st1.visited v = true ∧ st1.visited p = true := by
        intro v p hvp
        by_cases hvw : v = w
        · rw [hvw] at hvp ⊢
          simp only [st1, Function.update_self, Option.some.injEq] at hvp
          rw [← hvp]
          exact ⟨by simp [st1], hst1_vis_u⟩
        · simp only [st1, Function.update_of_ne hvw] at hvp
          obtain ⟨hv1, hp1⟩ := hpVis v p hvp
          refine ⟨?_, ?_⟩
          · simp [st1, Function.update_of_ne hvw, hv1]
          · by_cases hpw : p = w
            · rw [hpw, hwF] at hp1; exact Bool.noConfusion hp1
            · simp [st1, Function.update_of_ne hpw, hp1]
      have hst1_pArc : ∀ v p, st1.parent v = some p → v ∈ G.adj p ∧ st1.depth p < st1.depth v := by
        intro v p hvp
        by_cases hvw : v = w
        · rw [hvw] at hvp ⊢
          simp only [st1, Function.update_self, Option.some.injEq] at hvp
          rw [← hvp]
          refine ⟨hws w (List.mem_cons_self ..), ?_⟩
          simp [st1, Function.update_of_ne hwu_ne.symm]
        · simp only [st1, Function.update_of_ne hvw] at hvp
          obtain ⟨harc, hdep⟩ := hpArc v p hvp
          have hpw : p ≠ w := by
            intro hpw; rw [hpw] at hvp
            have := (hpVis v w hvp).2; rw [hwF] at this; exact Bool.noConfusion this
          refine ⟨harc, ?_⟩
          simp [st1, Function.update_of_ne hvw, Function.update_of_ne hpw, hdep]
      have hrest := ih st1 hst1_vis_u (fun z hz => hws z (List.mem_cons_of_mem _ hz))
        hst1_vr hst1_pv hst1_qn hst1_qm hst1_pVis hst1_pArc
      refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, ?_, ?_, ?_, ?_,
        hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.1,
        hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.1,
        hrest.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      · intro v hv
        apply hrest.2.2.2.1 v
        by_cases hvw : v = w
        · rw [hvw]; simp [st1]
        · simp [st1, Function.update_of_ne hvw, hv]
      · intro v hv
        have hvw : v ≠ w := by intro h; rw [h, hwF] at hv; exact Bool.noConfusion hv
        have hv1 : st1.visited v = true := by simp [st1, Function.update_of_ne hvw, hv]
        rw [hrest.2.2.2.2.1 v hv1]
        simp [st1, Function.update_of_ne hvw]
      · intro v hvF hvT
        by_cases hvw : v = w
        · rw [hvw]
          have hw1 : st1.visited w = true := by simp [st1]
          rw [hrest.2.2.2.2.1 w hw1]
          simp [st1]
        · have hv1 : st1.visited v = false := by simp [st1, Function.update_of_ne hvw, hvF]
          exact hrest.2.2.2.2.2.1 v hv1 hvT
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hrest.2.2.2.1 z (by simp [st1])
        · exact hrest.2.2.2.2.2.2.1 z hz'
      · have hback1 : st1.back.length = st.back.length + 1 := rfl
        have hcost := hrest.2.2.2.2.2.2.2.2.2.2.2.2.2
        omega

private theorem bfsLoop_step {G : Digraph} {R : Fin G.k → Prop} {st : BFSState G.k}
    (hinv : BFSForestInv G R st) (u : Fin G.k) (rest : List (Fin G.k))
    (hperm_q : (st.front ++ st.back).Perm (u :: rest)) :
    let st1 : BFSState G.k :=
      { st with
        processed := Function.update st.processed u true
        orderRev := u :: st.orderRev
        front := rest
        back := [] }
    let st2 := (bfsScanAdj u st1 (G.adj u)).val
    BFSForestInv G R st2 ∧
    (∀ v, st.visited v = true → st2.visited v = true) ∧
    (∀ v, st.visited v = true → st2.parent v = st.parent v) ∧
    (∀ v, st.visited v = false → st2.visited v = true → (st2.parent v).isSome) ∧
    bfsUnprocCount st2 + 1 = bfsUnprocCount st ∧
    bfsRemEdges G st2 + (G.adj u).length = bfsRemEdges G st ∧
    (bfsScanAdj u st1 (G.adj u)).cost + st2.back.length + 2 * bfsUnvisCount st2 ≤
      5 * (G.adj u).length + 2 * bfsUnvisCount st := by
  have hu_q : u ∈ st.front ++ st.back := hperm_q.symm.subset (List.mem_cons_self ..)
  have ⟨hu_vis, hu_not_proc⟩ := (hinv.queue_mem u).mp hu_q
  have hnodup_ur : (u :: rest).Nodup := hperm_q.nodup_iff.mp hinv.queue_nodup
  have ⟨hu_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hnodup_ur
  set st1 : BFSState G.k :=
    { st with
      processed := Function.update st.processed u true
      orderRev := u :: st.orderRev
      front := rest
      back := [] }
  have hst1_q_nodup : (st1.front ++ st1.back).Nodup := by simpa [st1] using hrest_nodup
  have hst1_q_mem : ∀ v, v ∈ st1.front ++ st1.back ↔ st1.visited v = true ∧ st1.processed v = false := by
    intro v
    simp only [st1, List.append_nil]
    by_cases hvu : v = u
    · rw [hvu]; simp [hu_not_rest]
    · simp only [Function.update_of_ne hvu]
      have h1 := hinv.queue_mem v
      rw [hperm_q.mem_iff, List.mem_cons] at h1
      simp only [hvu, false_or] at h1
      exact h1
  have hst1_pv : ∀ v, st1.processed v = true → st1.visited v = true := by
    intro v hv
    by_cases hvu : v = u
    · rw [hvu]; exact hu_vis
    · simp only [st1, Function.update_of_ne hvu] at hv; exact hinv.proc_vis v hv
  have hscan := bfsScanAdj_spec st1 (G.adj u) hu_vis
    (fun _ h => h) hinv.vis_R hinv.R_closed
    hst1_pv hst1_q_nodup hst1_q_mem hinv.parent_vis hinv.parent_arc
  set st2 := (bfsScanAdj u st1 (G.adj u)).val
  have hproc2 : st2.processed = Function.update st.processed u true := hscan.1
  have hord2 : st2.orderRev = u :: st.orderRev := hscan.2.1
  have hu_not_ord : u ∉ st.orderRev := by
    intro h; have := (hinv.order_mem u).mp h; rw [hu_not_proc] at this; exact Bool.noConfusion this
  have hinv2 : BFSForestInv G R st2 := by
    refine ⟨hscan.2.2.2.2.2.2.2.1, hinv.R_closed, hscan.2.2.2.2.2.2.2.2.1, ?_,
      hscan.2.2.2.2.2.2.2.2.2.1, hscan.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_,
      hscan.2.2.2.2.2.2.2.2.2.2.2.1, hscan.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · intro a ha w hw
      rw [hproc2] at ha
      by_cases hau : a = u
      · rw [hau] at hw; exact hscan.2.2.2.2.2.2.1 w hw
      · rw [Function.update_of_ne hau] at ha
        exact hscan.2.2.2.1 w (hinv.proc_closed a ha w hw)
    · rw [hord2]; exact List.nodup_cons.mpr ⟨hu_not_ord, hinv.order_nodup⟩
    · intro v; rw [hord2, hproc2, List.mem_cons]
      by_cases hvu : v = u
      · rw [hvu]; simp
      · simp [hvu, Function.update_of_ne hvu, hinv.order_mem v]
  have hunproc_drop : bfsUnprocCount st2 + 1 = bfsUnprocCount st := by
    unfold bfsUnprocCount
    have hfilt : (Finset.univ.filter fun v : Fin G.k => st.processed v = false) =
        insert u (Finset.univ.filter fun v : Fin G.k => st2.processed v = false) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hproc2]
      by_cases hvu : v = u
      · rw [hvu]; simp [hu_not_proc]
      · simp [hvu, Function.update_of_ne hvu]
    have hnotmem : u ∉ Finset.univ.filter (fun v : Fin G.k => st2.processed v = false) := by
      simp [hproc2]
    rw [hfilt, Finset.card_insert_of_notMem hnotmem]
  have hrem_drop : bfsRemEdges G st2 + (G.adj u).length = bfsRemEdges G st := by
    unfold bfsRemEdges
    have hfilt : (Finset.univ.filter fun v : Fin G.k => st.processed v = false) =
        insert u (Finset.univ.filter fun v : Fin G.k => st2.processed v = false) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hproc2]
      by_cases hvu : v = u
      · rw [hvu]; simp [hu_not_proc]
      · simp [hvu, Function.update_of_ne hvu]
    have hnotmem : u ∉ Finset.univ.filter (fun v : Fin G.k => st2.processed v = false) := by
      simp [hproc2]
    rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  refine ⟨hinv2, hscan.2.2.2.1, hscan.2.2.2.2.1, hscan.2.2.2.2.2.1, hunproc_drop, hrem_drop, ?_⟩
  have hcost := hscan.2.2.2.2.2.2.2.2.2.2.2.2.2
  change (bfsScanAdj u st1 (G.adj u)).cost + st2.back.length + 2 * bfsUnvisCount st2 ≤
    5 * (G.adj u).length + 2 * bfsUnvisCount st
  have hbk1 : st1.back.length = 0 := rfl
  have hunvis_eq : bfsUnvisCount st1 = bfsUnvisCount st := rfl
  omega

private theorem bfsLoop_spec (G : Digraph) (R : Fin G.k → Prop) :
    ∀ fuel (st : BFSState G.k),
      BFSForestInv G R st →
      bfsUnprocCount st ≤ fuel →
      let stf := (bfsLoop G fuel st).val
      BFSForestInv G R stf ∧
      stf.front = [] ∧ stf.back = [] ∧
      (∀ v, st.visited v = true → stf.visited v = true) ∧
      (∀ v, st.visited v = true → stf.parent v = st.parent v) ∧
      (∀ v, st.visited v = false → stf.visited v = true → (stf.parent v).isSome) ∧
      (bfsLoop G fuel st).cost + stf.back.length + 2 * bfsUnvisCount stf +
          2 * bfsUnprocCount stf + 5 * bfsRemEdges G stf ≤
        st.back.length + 2 * bfsUnvisCount st + 2 * bfsUnprocCount st + 5 * bfsRemEdges G st := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hfuel
    have hzero : bfsUnprocCount st = 0 := by omega
    have hall_proc : ∀ v : Fin G.k, st.processed v = true := by
      intro v
      by_contra h
      have hF : st.processed v = false := Bool.eq_false_iff.mpr h
      have hpos : 0 < bfsUnprocCount st :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hF⟩⟩
      omega
    have hq_empty : st.front ++ st.back = [] := by
      cases hq : st.front ++ st.back with
      | nil => rfl
      | cons v _ =>
        have := (hinv.queue_mem v).mp (by rw [hq]; exact List.mem_cons_self ..)
        rw [hall_proc v] at this
        exact Bool.noConfusion this.2
    have ⟨hf, hb⟩ := List.append_eq_nil_iff.mp hq_empty
    simp only [bfsLoop, Comp.pure_val, Comp.pure_cost]
    exact ⟨hinv, hf, hb, fun _ h => h, fun _ _ => trivial,
      fun v h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2, by omega⟩
  | succ fuel ih =>
    intro st hinv hfuel
    dsimp only
    unfold bfsLoop
    cases hfr : st.front with
    | cons u rest =>
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
      set st1 : BFSState G.k :=
        { st with
          processed := Function.update st.processed u true
          orderRev := u :: st.orderRev
          front := rest }
      have hu_q : u ∈ st.front ++ st.back := by rw [hfr]; simp
      have ⟨hu_vis, hu_not_proc⟩ := (hinv.queue_mem u).mp hu_q
      have hqn_all : (u :: (rest ++ st.back)).Nodup := by
        simpa [hfr] using hinv.queue_nodup
      have ⟨hu_not_rb, hrb_nodup⟩ := List.nodup_cons.mp hqn_all
      have hst1_qm : ∀ v, v ∈ st1.front ++ st1.back ↔ st1.visited v = true ∧ st1.processed v = false := by
        intro v
        by_cases hvu : v = u
        · rw [hvu]; simp [st1, hu_not_rb]
        · have h1 := hinv.queue_mem v
          rw [hfr] at h1
          simpa [st1, hvu, Function.update_of_ne hvu] using h1
      have hst1_pv : ∀ v, st1.processed v = true → st1.visited v = true := by
        intro v hv
        by_cases hvu : v = u
        · rw [hvu]; exact hu_vis
        · simp only [st1, Function.update_of_ne hvu] at hv; exact hinv.proc_vis v hv
      have hscan := bfsScanAdj_spec st1 (G.adj u) hu_vis (fun _ h => h)
        hinv.vis_R hinv.R_closed hst1_pv hrb_nodup hst1_qm hinv.parent_vis hinv.parent_arc
      set st2 := (bfsScanAdj u st1 (G.adj u)).val
      have hproc2 : st2.processed = Function.update st.processed u true := hscan.1
      have hord2 : st2.orderRev = u :: st.orderRev := hscan.2.1
      have hu_not_ord : u ∉ st.orderRev := by
        intro h; have := (hinv.order_mem u).mp h; rw [hu_not_proc] at this; exact Bool.noConfusion this
      have hinv2 : BFSForestInv G R st2 := by
        refine ⟨hscan.2.2.2.2.2.2.2.1, hinv.R_closed, hscan.2.2.2.2.2.2.2.2.1, ?_,
          hscan.2.2.2.2.2.2.2.2.2.1, hscan.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_,
          hscan.2.2.2.2.2.2.2.2.2.2.2.1, hscan.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        · intro a ha w hw
          rw [hproc2] at ha
          by_cases hau : a = u
          · rw [hau] at hw; exact hscan.2.2.2.2.2.2.1 w hw
          · rw [Function.update_of_ne hau] at ha
            exact hscan.2.2.2.1 w (hinv.proc_closed a ha w hw)
        · rw [hord2]; exact List.nodup_cons.mpr ⟨hu_not_ord, hinv.order_nodup⟩
        · intro v; rw [hord2, hproc2, List.mem_cons]
          by_cases hvu : v = u
          · rw [hvu]; simp
          · simp [hvu, Function.update_of_ne hvu, hinv.order_mem v]
      have hunproc_drop : bfsUnprocCount st2 + 1 = bfsUnprocCount st := by
        unfold bfsUnprocCount
        have hfilt : (Finset.univ.filter fun v : Fin G.k => st.processed v = false) =
            insert u (Finset.univ.filter fun v : Fin G.k => st2.processed v = false) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hproc2]
          by_cases hvu : v = u
          · rw [hvu]; simp [hu_not_proc]
          · simp [hvu, Function.update_of_ne hvu]
        have hnotmem : u ∉ Finset.univ.filter (fun v : Fin G.k => st2.processed v = false) := by
          simp [hproc2]
        rw [hfilt, Finset.card_insert_of_notMem hnotmem]
      have hrem_drop : bfsRemEdges G st2 + (G.adj u).length = bfsRemEdges G st := by
        unfold bfsRemEdges
        have hfilt : (Finset.univ.filter fun v : Fin G.k => st.processed v = false) =
            insert u (Finset.univ.filter fun v : Fin G.k => st2.processed v = false) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hproc2]
          by_cases hvu : v = u
          · rw [hvu]; simp [hu_not_proc]
          · simp [hvu, Function.update_of_ne hvu]
        have hnotmem : u ∉ Finset.univ.filter (fun v : Fin G.k => st2.processed v = false) := by
          simp [hproc2]
        rw [hfilt, Finset.sum_insert hnotmem, add_comm]
      have hih := ih st2 hinv2 (by omega)
      refine ⟨hih.1, hih.2.1, hih.2.2.1,
        fun v hv => hih.2.2.2.1 v (hscan.2.2.2.1 v hv),
        fun v hv => by rw [hih.2.2.2.2.1 v (hscan.2.2.2.1 v hv), hscan.2.2.2.2.1 v hv],
        fun v hF hT => by
          by_cases hv2 : st2.visited v = true
          · rw [hih.2.2.2.2.1 v hv2]; exact hscan.2.2.2.2.2.1 v hF hv2
          · exact hih.2.2.2.2.2.1 v (Bool.eq_false_iff.mpr hv2) hT,
        ?_⟩
      have hcost_scan := hscan.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hcost_ih := hih.2.2.2.2.2.2
      have hbk_eq : st1.back.length = st.back.length := rfl
      have hunvis_eq : bfsUnvisCount st1 = bfsUnvisCount st := rfl
      omega
    | nil =>
      cases hbk : st.back with
      | nil =>
        simp only [Comp.pure_val, Comp.pure_cost]
        exact ⟨hinv, hfr, hbk, fun _ h => h, fun _ _ => trivial,
          fun v h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2, by rw [hbk]; omega⟩
      | cons b bs =>
        simp only [Comp.bind_val', Comp.bind_cost', reverseComp, Comp.emitN_val, Comp.emitN_cost]
        cases hrev : (b :: bs).reverse with
        | nil =>
          exfalso; have := congrArg List.length hrev; simp at this
        | cons u rest =>
          simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
          have hperm_q : (st.front ++ st.back).Perm (u :: rest) := by
            rw [hfr, hbk, List.nil_append, ← hrev]
            exact (List.reverse_perm (b :: bs)).symm
          set st1 : BFSState G.k :=
            { st with
              processed := Function.update st.processed u true
              orderRev := u :: st.orderRev
              front := rest
              back := [] }
          have hstep := bfsLoop_step hinv u rest hperm_q
          dsimp only at hstep
          set st2 := (bfsScanAdj u st1 (G.adj u)).val
          have hunproc_drop : bfsUnprocCount st2 + 1 = bfsUnprocCount st := hstep.2.2.2.2.1
          have hrem_drop : bfsRemEdges G st2 + (G.adj u).length = bfsRemEdges G st := hstep.2.2.2.2.2.1
          have hih := ih st2 hstep.1 (by omega)
          refine ⟨hih.1, hih.2.1, hih.2.2.1,
            fun v hv => hih.2.2.2.1 v (hstep.2.1 v hv),
            fun v hv => by rw [hih.2.2.2.2.1 v (hstep.2.1 v hv), hstep.2.2.1 v hv],
            fun v hF hT => by
              by_cases hv2 : st2.visited v = true
              · rw [hih.2.2.2.2.1 v hv2]; exact hstep.2.2.2.1 v hF hv2
              · exact hih.2.2.2.2.2.1 v (Bool.eq_false_iff.mpr hv2) hT,
            ?_⟩
          have hcost_step : (bfsScanAdj u st1 (G.adj u)).cost + st2.back.length + 2 * bfsUnvisCount st2 ≤
              5 * (G.adj u).length + 2 * bfsUnvisCount st := hstep.2.2.2.2.2.2
          have hcost_ih := hih.2.2.2.2.2.2
          have hbk_len : st.back.length = (b :: bs).length := by rw [hbk]
          omega

/-- **BFS Correctness (Lemma 3.1)**: `bfs G s` visits exactly the vertices reachable from `s`,
returns a duplicate-free discovery order of all reachable vertices, and builds an acyclic
spanning tree rooted at `s`. -/
theorem bfs_correct (G : Digraph) (s : Fin G.k) :
    let res := (bfs G s).val
    (∀ v, res.visited v = true ↔ G.Reachable s v) ∧
    res.order.Nodup ∧
    (∀ v, v ∈ res.order ↔ G.Reachable s v) ∧
    res.parent s = none ∧
    (∀ v, v ≠ s → ((res.parent v).isSome ↔ G.Reachable s v)) ∧
    (∃ depth : Fin G.k → ℕ, ∀ v p, res.parent v = some p → v ∈ G.adj p ∧ depth p < depth v) := by
  have hinv0 : BFSForestInv G (G.Reachable s) (bfsInitState G s) := by
    refine ⟨?_, fun _ _ h he => G.reachable_step h he, by simp [bfsInitState], by simp [bfsInitState],
      by simp [bfsInitState], ?_, by simp [bfsInitState], by simp [bfsInitState],
      by simp [bfsInitState], by simp [bfsInitState]⟩
    · intro v hv
      by_cases hvs : v = s
      · rw [hvs]; exact G.reachable_refl s
      · simp [bfsInitState, Function.update_of_ne hvs] at hv
    · intro v
      by_cases hvs : v = s
      · rw [hvs]; simp [bfsInitState]
      · simp [bfsInitState, hvs, Function.update_of_ne hvs]
  have hunproc0 : bfsUnprocCount (bfsInitState G s) ≤ G.k := by
    unfold bfsUnprocCount
    calc _ ≤ (Finset.univ : Finset (Fin G.k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G.k := by simp
  have hloop := bfsLoop_spec G (G.Reachable s) G.k (bfsInitState G s) hinv0 hunproc0
  set stf := (bfsLoop G G.k (bfsInitState G s)).val
  have hvis_s : stf.visited s = true := hloop.2.2.2.1 s (by simp [bfsInitState])
  have hall_proc : ∀ v, stf.visited v = true → stf.processed v = true := by
    intro v hv
    by_contra hp
    have hF : stf.processed v = false := Bool.eq_false_iff.mpr hp
    have hq := (hloop.1.queue_mem v).mpr ⟨hv, hF⟩
    rw [hloop.2.1, hloop.2.2.1] at hq
    simp at hq
  have hvis_iff : ∀ v, stf.visited v = true ↔ G.Reachable s v := by
    intro v
    constructor
    · exact hloop.1.vis_R v
    · rintro ⟨p⟩
      have hwalk : ∀ {a b : Fin G.k} (q : G.Walk a b), stf.visited a = true → stf.visited b = true := by
        intro a b q
        induction q with
        | nil _ => exact id
        | cons he _ ih =>
          intro ha
          exact ih (hloop.1.proc_closed _ (hall_proc _ ha) _ he)
      exact hwalk p hvis_s
  have hpar_s : stf.parent s = none := by
    rw [hloop.2.2.2.2.1 s (by simp [bfsInitState])]; rfl
  have hpar_some : ∀ v, v ≠ s → ((stf.parent v).isSome ↔ G.Reachable s v) := by
    intro v hvs
    rw [← hvis_iff v]
    constructor
    · intro hs_some
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs_some
      exact (hloop.1.parent_vis v p hp).1
    · intro hv
      have h0F : (bfsInitState G s).visited v = false := by simp [bfsInitState, Function.update_of_ne hvs]
      exact hloop.2.2.2.2.2.1 v h0F hv
  unfold bfs
  simp only [Comp.bind_val', Comp.emitN_val, reverseComp, Comp.pure_val]
  refine ⟨hvis_iff, List.nodup_reverse.mpr hloop.1.order_nodup, ?_, hpar_s, hpar_some,
    ⟨stf.depth, hloop.1.parent_arc⟩⟩
  intro v
  change v ∈ stf.orderRev.reverse ↔ G.Reachable s v
  rw [List.mem_reverse, hloop.1.order_mem v, ← hvis_iff v]
  exact ⟨hloop.1.proc_vis v, hall_proc v⟩

/-- **BFS Cost Bound (Lemma 3.1)**: `bfs G s` costs at most `8 * k + 5 * l + 2` operations. -/
theorem bfs_cost_le (G : Digraph) (s : Fin G.k) :
    (bfs G s).cost ≤ 8 * G.k + 5 * G.l + 2 := by
  have hinv0 : BFSForestInv G (G.Reachable s) (bfsInitState G s) := by
    refine ⟨?_, fun _ _ h he => G.reachable_step h he, by simp [bfsInitState], by simp [bfsInitState],
      by simp [bfsInitState], ?_, by simp [bfsInitState], by simp [bfsInitState],
      by simp [bfsInitState], by simp [bfsInitState]⟩
    · intro v hv
      by_cases hvs : v = s
      · rw [hvs]; exact G.reachable_refl s
      · simp [bfsInitState, Function.update_of_ne hvs] at hv
    · intro v
      by_cases hvs : v = s
      · rw [hvs]; simp [bfsInitState]
      · simp [bfsInitState, hvs, Function.update_of_ne hvs]
  have hunvis0 : bfsUnvisCount (bfsInitState G s) ≤ G.k := by
    unfold bfsUnvisCount
    calc _ ≤ (Finset.univ : Finset (Fin G.k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G.k := by simp
  have hunproc0 : bfsUnprocCount (bfsInitState G s) ≤ G.k := by
    unfold bfsUnprocCount
    calc _ ≤ (Finset.univ : Finset (Fin G.k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G.k := by simp
  have hrem0 : bfsRemEdges G (bfsInitState G s) ≤ G.l := by
    unfold bfsRemEdges
    calc _ ≤ ∑ u : Fin G.k, (G.adj u).length :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ G.l := G.adj_sum_len
  have hloop := bfsLoop_spec G (G.Reachable s) G.k (bfsInitState G s) hinv0 hunproc0
  have hord_len : (bfsLoop G G.k (bfsInitState G s)).val.orderRev.length ≤ G.k := by
    have := hloop.1.order_nodup.length_le_card
    simpa using this
  unfold bfs
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, reverseComp, Comp.pure_cost]
  have hcost := hloop.2.2.2.2.2.2
  have hbk0 : (bfsInitState G s).back.length = 0 := rfl
  omega

/-- Full graph search (spanning forest over all vertices in `Fin G.k`). -/
private def forestInitState (G : Digraph) : BFSState G.k :=
  { visited := fun _ => false
    processed := fun _ => false
    parent := fun _ => none
    depth := fun _ => 0
    orderRev := []
    front := []
    back := [] }

private def spanningForestAux (G : Digraph) (st : BFSState G.k) :
    List (Fin G.k) → Comp (BFSState G.k)
  | [] => Comp.pure st
  | v :: vs =>
    Comp.bind (Comp.emit .arrayRead (st.visited v)) fun vis =>
      if vis then
        spanningForestAux G st vs
      else
        Comp.bind (Comp.emitN .arrayWrite 2
          { st with
            visited := Function.update st.visited v true
            front := [v] }) fun st1 =>
          Comp.bind (bfsLoop G G.k st1) fun st2 =>
            spanningForestAux G st2 vs

/-- Full-graph spanning forest search over all vertices of `G`, in `O(k + l)` ops. -/
def spanningForest (G : Digraph) : Comp (SearchResult G.k) :=
  Comp.bind (Comp.emitN .arrayWrite (3 * G.k) (forestInitState G)) fun st0 =>
    Comp.bind (spanningForestAux G st0 (List.finRange G.k)) fun stf =>
      Comp.bind (reverseComp stf.orderRev) fun ord =>
        Comp.pure ⟨stf.visited, ord, stf.parent⟩

private theorem spanningForestAux_spec (G : Digraph) :
    ∀ (vs : List (Fin G.k)) (st : BFSState G.k),
      BFSForestInv G (fun _ => True) st →
      st.front = [] → st.back = [] →
      let stf := (spanningForestAux G st vs).val
      BFSForestInv G (fun _ => True) stf ∧
      stf.front = [] ∧ stf.back = [] ∧
      (∀ v, st.visited v = true → stf.visited v = true) ∧
      (∀ v ∈ vs, stf.visited v = true) ∧
      (spanningForestAux G st vs).cost + 2 * bfsUnvisCount stf +
          2 * bfsUnprocCount stf + 5 * bfsRemEdges G stf ≤
        vs.length + 2 * bfsUnvisCount st + 2 * bfsUnprocCount st + 5 * bfsRemEdges G st := by
  intro vs
  induction vs with
  | nil =>
    intro st hinv hf hb
    simp only [spanningForestAux, Comp.pure_val, Comp.pure_cost, List.length_nil]
    exact ⟨hinv, hf, hb, fun _ h => h, fun _ h => absurd h List.not_mem_nil, by omega⟩
  | cons v rest ih =>
    intro st hinv hf hb
    unfold spanningForestAux
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.length_cons]
    by_cases hv : st.visited v = true
    · simp only [hv, ↓reduceIte]
      have hrest := ih st hinv hf hb
      refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, ?_, by omega⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hrest.2.2.2.1 w hv
      · exact hrest.2.2.2.2.1 w hw'
    · have hvF : st.visited v = false := Bool.eq_false_iff.mpr hv
      simp only [hvF, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
        Comp.emitN_val, Comp.emitN_cost]
      set st1 : BFSState G.k :=
        { st with
          visited := Function.update st.visited v true
          front := [v] }
      have hv_not_proc : st.processed v = false := by
        by_contra hp
        have hpt : st.processed v = true := by cases h : st.processed v <;> simp_all
        have := hinv.proc_vis v hpt; rw [hvF] at this; exact Bool.noConfusion this
      have hunvis_drop : bfsUnvisCount st1 + 1 = bfsUnvisCount st := by
        unfold bfsUnvisCount
        have hfilt : (Finset.univ.filter fun u : Fin G.k => st.visited u = false) =
            insert v (Finset.univ.filter fun u : Fin G.k => st1.visited u = false) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, st1]
          by_cases huv : u = v
          · rw [huv]; simp [hvF]
          · simp [huv, Function.update_of_ne huv]
        have hnotmem : v ∉ Finset.univ.filter (fun u : Fin G.k => st1.visited u = false) := by
          simp [st1]
        rw [hfilt, Finset.card_insert_of_notMem hnotmem]
      have hinv1 : BFSForestInv G (fun _ => True) st1 := by
        refine ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, ?_, ?_, by simp [st1, hb], ?_,
          hinv.order_nodup, hinv.order_mem, ?_, hinv.parent_arc⟩
        · intro u hu
          by_cases huv : u = v
          · rw [huv]; simp [st1]
          · simp [st1, Function.update_of_ne huv, hinv.proc_vis u hu]
        · intro u hu w hw
          by_cases hwv : w = v
          · rw [hwv]; simp [st1]
          · simp [st1, Function.update_of_ne hwv, hinv.proc_closed u hu w hw]
        · intro u
          simp only [st1, hb, List.append_nil, List.mem_singleton]
          by_cases huv : u = v
          · rw [huv]; simp [hv_not_proc]
          · simp only [huv, false_iff, Function.update_of_ne huv]
            rintro ⟨hu_vis, hu_np⟩
            have := (hinv.queue_mem u).mpr ⟨hu_vis, hu_np⟩
            rw [hf, hb] at this; simp at this
        · intro u p hup
          obtain ⟨hu1, hp1⟩ := hinv.parent_vis u p hup
          constructor
          · by_cases huv : u = v
            · rw [huv]; simp [st1]
            · simp [st1, Function.update_of_ne huv, hu1]
          · by_cases hpv' : p = v
            · rw [hpv']; simp [st1]
            · simp [st1, Function.update_of_ne hpv', hp1]
      have hunproc1 : bfsUnprocCount st1 ≤ G.k := by
        unfold bfsUnprocCount
        calc _ ≤ (Finset.univ : Finset (Fin G.k)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = G.k := by simp
      have hloop := bfsLoop_spec G (fun _ => True) G.k st1 hinv1 hunproc1
      set st2 := (bfsLoop G G.k st1).val
      have hrest := ih st2 hloop.1 hloop.2.1 hloop.2.2.1
      refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, ?_, ?_, ?_⟩
      · intro u hu
        apply hrest.2.2.2.1 u
        apply hloop.2.2.2.1 u
        by_cases huv : u = v
        · rw [huv]; simp [st1]
        · simp [st1, Function.update_of_ne huv, hu]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hrest.2.2.2.1 w (hloop.2.2.2.1 w (by simp [st1]))
        · exact hrest.2.2.2.2.1 w hw'
      · have hcost_l := hloop.2.2.2.2.2.2
        have hcost_r := hrest.2.2.2.2.2
        have hbk1 : st1.back.length = 0 := by simp [st1, hb]
        have hbk2 : st2.back.length = 0 := by rw [hloop.2.2.1]; rfl
        have hunproc_eq : bfsUnprocCount st1 = bfsUnprocCount st := rfl
        have hrem_eq : bfsRemEdges G st1 = bfsRemEdges G st := rfl
        omega

/-- **Spanning Forest Correctness and Cost (Lemma 3.1)**: visits all `k` vertices,
returns a permutation of `Fin G.k`, and produces an acyclic spanning forest in `O(k + l)` ops. -/
theorem spanningForest_spec (G : Digraph) :
    let res := (spanningForest G).val
    (∀ v, res.visited v = true) ∧
    res.order.Perm (List.finRange G.k) ∧
    (∃ depth : Fin G.k → ℕ, ∀ v p, res.parent v = some p → v ∈ G.adj p ∧ depth p < depth v) ∧
    (spanningForest G).cost ≤ 9 * G.k + 5 * G.l := by
  have hinv0 : BFSForestInv G (fun _ => True) (forestInitState G) :=
    ⟨by simp [forestInitState], fun _ _ _ _ => trivial, by simp [forestInitState],
     by simp [forestInitState], by simp [forestInitState], by simp [forestInitState],
     by simp [forestInitState], by simp [forestInitState], by simp [forestInitState],
     by simp [forestInitState]⟩
  have haux := spanningForestAux_spec G (List.finRange G.k) (forestInitState G) hinv0 rfl rfl
  set stf := (spanningForestAux G (forestInitState G) (List.finRange G.k)).val
  have hall_vis : ∀ v : Fin G.k, stf.visited v = true := fun v =>
    haux.2.2.2.2.1 v (List.mem_finRange v)
  have hall_proc : ∀ v : Fin G.k, stf.processed v = true := by
    intro v
    by_contra h
    have hF : stf.processed v = false := Bool.eq_false_iff.mpr h
    have := (haux.1.queue_mem v).mpr ⟨hall_vis v, hF⟩
    rw [haux.2.1, haux.2.2.1] at this; simp at this
  have hperm : stf.orderRev.reverse.Perm (List.finRange G.k) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_reverse.mpr haux.1.order_nodup) (List.nodup_finRange G.k)]
    intro v
    rw [List.mem_reverse, haux.1.order_mem v]
    simp [hall_proc v, List.mem_finRange v]
  have hunvis0 : bfsUnvisCount (forestInitState G) ≤ G.k := by
    unfold bfsUnvisCount
    calc _ ≤ (Finset.univ : Finset (Fin G.k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G.k := by simp
  have hunproc0 : bfsUnprocCount (forestInitState G) ≤ G.k := by
    unfold bfsUnprocCount
    calc _ ≤ (Finset.univ : Finset (Fin G.k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = G.k := by simp
  have hrem0 : bfsRemEdges G (forestInitState G) ≤ G.l := by
    unfold bfsRemEdges
    calc _ ≤ ∑ u : Fin G.k, (G.adj u).length :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ G.l := G.adj_sum_len
  have hord_len : stf.orderRev.length ≤ G.k := by
    have := haux.1.order_nodup.length_le_card; simpa using this
  unfold spanningForest
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, reverseComp,
    Comp.pure_val, Comp.pure_cost]
  refine ⟨hall_vis, hperm, ⟨stf.depth, haux.1.parent_arc⟩, ?_⟩
  have hcost := haux.2.2.2.2.2
  rw [List.length_finRange] at hcost
  change 3 * G.k + ((spanningForestAux G (forestInitState G) (List.finRange G.k)).cost +
    (stf.orderRev.length + 0)) ≤ 9 * G.k + 5 * G.l
  omega

/-- Undirected BFS on a `Multigraph`, costing `O(G.n + G.m)` ops. -/
def multigraphBFS (G : Multigraph) (s : Fin G.n) : Comp (SearchResult G.n) :=
  bfs (multigraphToDigraph G) s

theorem multigraphBFS_correct (G : Multigraph) (s : Fin G.n) :
    let res := (multigraphBFS G s).val
    (∀ v, res.visited v = true ↔ G.Reachable s v) ∧
    res.order.Nodup ∧
    (∀ v, v ∈ res.order ↔ G.Reachable s v) := by
  have h := bfs_correct (multigraphToDigraph G) s
  refine ⟨fun v => (h.1 v).trans (multigraphToDigraph_reachable_iff G s v), h.2.1,
    fun v => (h.2.2.1 v).trans (multigraphToDigraph_reachable_iff G s v)⟩

theorem multigraphBFS_cost_le (G : Multigraph) (s : Fin G.n) :
    (multigraphBFS G s).cost ≤ 8 * G.n + 10 * G.m + 2 := by
  calc (multigraphBFS G s).cost
      = (bfs (multigraphToDigraph G) s).cost := rfl
    _ ≤ 8 * (multigraphToDigraph G).k + 5 * (multigraphToDigraph G).l + 2 :=
        bfs_cost_le (multigraphToDigraph G) s
    _ = 8 * G.n + 10 * G.m + 2 := by
        change 8 * G.n + 5 * (2 * G.m) + 2 = 8 * G.n + 10 * G.m + 2; omega

/-! ## Part 2: Topological Sort of a Finite DAG (Kahn's Algorithm) -/

private def walkOfBackChain (G : Digraph) (f : ℕ → Fin G.k)
    (h : ∀ i, f i ∈ G.adj (f (i + 1))) (a : ℕ) :
    ∀ d : ℕ, { p : G.Walk (f (a + d)) (f a) // p.edges = d }
  | 0 => ⟨.nil (f a), rfl⟩
  | d + 1 =>
    let ⟨rest, hrest⟩ := walkOfBackChain G f h a d
    ⟨.cons (h (a + d)) rest, by simp [Digraph.Walk.edges, hrest]⟩

private def walkCastStart {G : Digraph} {x y z : Fin G.k} (h : x = y) (q : G.Walk x z) :
    G.Walk y z :=
  h ▸ q

private theorem walkCastStart_edges {G : Digraph} {x y z : Fin G.k} (h : x = y) (q : G.Walk x z) :
    (walkCastStart h q).edges = q.edges := by
  subst h; rfl

/-- Every nonempty vertex subset of a finite DAG contains a vertex with no incoming arc
from inside the subset (in particular, every nonempty finite DAG has a zero-indegree vertex). -/
theorem exists_zero_indegree_in_subset {G : Digraph} (hdag : G.IsDAG)
    (S : Finset (Fin G.k)) (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, v ∉ G.adj u := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨v0, hv0⟩ := hS
  let step : { x : Fin G.k // x ∈ S } → { x : Fin G.k // x ∈ S } := fun x =>
    let u := (hno x.1 x.2).choose
    ⟨u, (hno x.1 x.2).choose_spec.1⟩
  let seq : ℕ → { x : Fin G.k // x ∈ S } := fun n => Nat.iterate step n ⟨v0, hv0⟩
  have hstep_arc : ∀ i : ℕ, (seq i).1 ∈ G.adj (seq (i + 1)).1 := by
    intro i
    have hiter : seq (i + 1) = step (seq i) := Function.iterate_succ_apply' step i ⟨v0, hv0⟩
    rw [hiter]
    exact (hno (seq i).1 (seq i).2).choose_spec.2
  have hcard : Fintype.card (Fin G.k) < Fintype.card (Fin (G.k + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin (G.k + 1) => (seq m.1).1) hcard
  have hpair : ∃ a b : ℕ, a < b ∧ (seq a).1 = (seq b).1 := by
    by_cases hlt : i.1 < j.1
    · exact ⟨i.1, j.1, hlt, heq⟩
    · refine ⟨j.1, i.1, ?_, heq.symm⟩
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      omega
  obtain ⟨a, b, hab, hfab⟩ := hpair
  obtain ⟨p, hp⟩ := walkOfBackChain G (fun n => (seq n).1) hstep_arc a (b - a)
  have heq_end : a + (b - a) = b := by omega
  have h1 : (seq (a + (b - a))).1 = (seq a).1 := by rw [heq_end, hfab]
  have hedges : (walkCastStart h1 p).edges = b - a :=
    (walkCastStart_edges h1 p).trans hp
  have hzero := hdag (seq a).1 (walkCastStart h1 p)
  omega

/-- Every nonempty finite DAG has a vertex of indegree zero. -/
theorem exists_zero_indegree_of_isDAG {G : Digraph} (hdag : G.IsDAG) (hk : 0 < G.k) :
    ∃ v : Fin G.k, ∀ u : Fin G.k, v ∉ G.adj u := by
  have hne : (Finset.univ : Finset (Fin G.k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨v, _, hv⟩ := exists_zero_indegree_in_subset hdag Finset.univ hne
  exact ⟨v, fun u => hv u (Finset.mem_univ u)⟩

private def indegAddAdj {k : ℕ} (indeg : Fin k → ℕ) : List (Fin k) → Comp (Fin k → ℕ)
  | [] => Comp.pure indeg
  | v :: vs =>
    Comp.bind (Comp.emitN .arrayWrite 3 (Function.update indeg v (indeg v + 1))) fun indeg' =>
      indegAddAdj indeg' vs

private def computeIndeg (G : Digraph) (indeg : Fin G.k → ℕ) :
    List (Fin G.k) → Comp (Fin G.k → ℕ)
  | [] => Comp.pure indeg
  | u :: us =>
    Comp.bind (indegAddAdj indeg (G.adj u)) fun indeg' =>
      computeIndeg G indeg' us

private def collectZeros {k : ℕ} (indeg : Fin k → ℕ) : List (Fin k) → Comp (List (Fin k))
  | [] => Comp.pure []
  | v :: vs =>
    Comp.bind (Comp.emitN .wordCmp 2 (decide (indeg v = 0))) fun isZ =>
      Comp.bind (collectZeros indeg vs) fun rest =>
        if isZ then Comp.pure (v :: rest) else Comp.pure rest

private def topoDecAdj {k : ℕ} (indeg : Fin k → ℕ) (zeros : List (Fin k)) :
    List (Fin k) → Comp ((Fin k → ℕ) × List (Fin k))
  | [] => Comp.pure (indeg, zeros)
  | v :: vs =>
    Comp.bind (Comp.emitN .arrayWrite 4 (Function.update indeg v (indeg v - 1))) fun indeg' =>
      Comp.bind (Comp.emit .wordCmp (decide (indeg' v = 0))) fun isZ =>
        if isZ then topoDecAdj indeg' (v :: zeros) vs
        else topoDecAdj indeg' zeros vs

private def topoLoop (G : Digraph) :
    ℕ → (Fin G.k → ℕ) → List (Fin G.k) → List (Fin G.k) → Comp (List (Fin G.k))
  | 0, _, _, revOrder => Comp.pure revOrder
  | fuel + 1, indeg, zeros, revOrder =>
    match zeros with
    | [] => Comp.pure revOrder
    | u :: rest =>
      Comp.bind (Comp.emitN .arrayWrite 2 (u :: revOrder)) fun revOrder' =>
        Comp.bind (topoDecAdj indeg rest (G.adj u)) fun res =>
          topoLoop G fuel res.1 res.2 revOrder'

/-- Kahn's topological sort algorithm in `Comp`, running in `O(k + l)` operations.
Returns `some order` if `G` is acyclic (and `none` if `G` contains a cycle). -/
def topoSort (G : Digraph) : Comp (Option (List (Fin G.k))) :=
  Comp.bind (Comp.emitN .arrayWrite G.k (fun _ : Fin G.k => 0)) fun indeg0 =>
    Comp.bind (computeIndeg G indeg0 (List.finRange G.k)) fun indeg =>
      Comp.bind (collectZeros indeg (List.finRange G.k)) fun zeros0 =>
        Comp.bind (topoLoop G G.k indeg zeros0 []) fun revOrder =>
          Comp.bind (reverseComp revOrder) fun order =>
            Comp.bind (Comp.emit .wordCmp (decide (order.length = G.k))) fun ok =>
              if ok then Comp.pure (some order) else Comp.pure none

private theorem indegAddAdj_spec {k : ℕ} (indeg : Fin k → ℕ) (ws : List (Fin k)) :
    (∀ v, (indegAddAdj indeg ws).val v = indeg v + ws.count v) ∧
    (indegAddAdj indeg ws).cost = 3 * ws.length := by
  induction ws generalizing indeg with
  | nil => simp [indegAddAdj]
  | cons w rest ih =>
    unfold indegAddAdj
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, List.length_cons]
    obtain ⟨hval, hcost⟩ := ih (Function.update indeg w (indeg w + 1))
    refine ⟨fun v => ?_, by omega⟩
    rw [hval v, List.count_cons]
    by_cases hvw : v = w
    · rw [hvw]; simp; omega
    · simp [Function.update_of_ne hvw, beq_false_of_ne (Ne.symm hvw)]

private theorem computeIndeg_spec (G : Digraph) (indeg : Fin G.k → ℕ) (us : List (Fin G.k)) :
    (∀ v, (computeIndeg G indeg us).val v = indeg v + (us.map fun u => (G.adj u).count v).sum) ∧
    (computeIndeg G indeg us).cost = 3 * (us.map fun u => (G.adj u).length).sum := by
  induction us generalizing indeg with
  | nil => simp [computeIndeg]
  | cons u rest ih =>
    unfold computeIndeg
    simp only [Comp.bind_val', Comp.bind_cost', List.map_cons, List.sum_cons]
    obtain ⟨h1, hc1⟩ := indegAddAdj_spec indeg (G.adj u)
    obtain ⟨h2, hc2⟩ := ih (indegAddAdj indeg (G.adj u)).val
    refine ⟨fun v => ?_, by omega⟩
    rw [h2 v, h1 v]; omega

private theorem collectZeros_spec {k : ℕ} (indeg : Fin k → ℕ) (vs : List (Fin k)) :
    (collectZeros indeg vs).val = vs.filter (fun v => decide (indeg v = 0)) ∧
    (collectZeros indeg vs).cost = 2 * vs.length := by
  induction vs with
  | nil => simp [collectZeros]
  | cons v rest ih =>
    unfold collectZeros
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost,
      List.filter_cons, List.length_cons]
    by_cases hv : indeg v = 0
    · simp [hv, ih.1, ih.2]; omega
    · simp [hv, ih.1, ih.2]; omega

/-- Loop invariant for Kahn's algorithm. -/
private structure TopoInv (G : Digraph) (indeg : Fin G.k → ℕ)
    (zeros revOrder : List (Fin G.k)) : Prop where
  ord_nodup : revOrder.Nodup
  zeros_nodup : zeros.Nodup
  indeg_eq : ∀ v, v ∉ revOrder →
    indeg v = ∑ u ∈ Finset.univ.filter (fun x : Fin G.k => x ∉ revOrder), (G.adj u).count v
  zeros_iff : ∀ v, v ∈ zeros ↔ v ∉ revOrder ∧ indeg v = 0
  back_closed : ∀ u ∈ revOrder, ∀ p, u ∈ G.adj p → p ∈ revOrder
  order_forward : ∀ (i j : ℕ) (hi : i < revOrder.length) (hj : j < revOrder.length),
    revOrder[i]'hi ∈ G.adj (revOrder[j]'hj) → i < j

private theorem topoDecAdj_spec {k : ℕ} (indeg : Fin k → ℕ) (zeros ws : List (Fin k))
    (hge : ∀ v, ws.count v ≤ indeg v)
    (hzn : zeros.Nodup)
    (hz0 : ∀ v, v ∈ zeros → indeg v = 0) :
    let res := (topoDecAdj indeg zeros ws).val
    (∀ v, res.1 v = indeg v - ws.count v) ∧
    res.2.Nodup ∧
    (∀ v, v ∈ res.2 ↔ v ∈ zeros ∨ (0 < ws.count v ∧ indeg v = ws.count v)) ∧
    (topoDecAdj indeg zeros ws).cost = 5 * ws.length := by
  induction ws generalizing indeg zeros with
  | nil =>
    simp only [topoDecAdj, Comp.pure_val, Comp.pure_cost, List.count_nil, Nat.sub_zero,
      List.length_nil]
    exact ⟨fun _ => trivial, hzn, fun v => by simp, trivial⟩
  | cons w rest ih =>
    unfold topoDecAdj
    dsimp only
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost,
      Comp.emit_val, Comp.emit_cost, List.length_cons]
    set indeg1 := Function.update indeg w (indeg w - 1)
    have hw_ge1 : 1 ≤ indeg w := by
      have := hge w; simp only [List.count_cons_self] at this; omega
    have hw_not_z : w ∉ zeros := by
      intro h; have := hz0 w h; omega
    have hge1 : ∀ v, rest.count v ≤ indeg1 v := by
      intro v
      have hv := hge v
      rw [List.count_cons] at hv
      by_cases hvw : v = w
      · rw [hvw] at hv ⊢; simp [indeg1] at hv ⊢; omega
      · simp only [indeg1, Function.update_of_ne hvw]
        rw [beq_false_of_ne (Ne.symm hvw)] at hv; simpa using hv
    by_cases hzero : indeg1 w = 0
    · have hw_eq1 : indeg w = 1 := by simp [indeg1] at hzero; omega
      have hrest_cnt_w : rest.count w = 0 := by have := hge1 w; omega
      simp only [hzero, decide_true, ↓reduceIte]
      have hz0' : ∀ v, v ∈ w :: zeros → indeg1 v = 0 := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hzero
        · have hvw : v ≠ w := fun h => hw_not_z (h ▸ hv')
          simp [indeg1, Function.update_of_ne hvw, hz0 v hv']
      have hih := ih indeg1 (w :: zeros) hge1 (List.nodup_cons.mpr ⟨hw_not_z, hzn⟩) hz0'
      refine ⟨fun v => ?_, hih.2.1, fun v => ?_, by omega⟩
      · rw [hih.1 v, List.count_cons]
        by_cases hvw : v = w
        · rw [hvw]; simp [indeg1]; omega
        · simp [indeg1, Function.update_of_ne hvw, beq_false_of_ne (Ne.symm hvw)]
      · rw [hih.2.2.1 v, List.mem_cons, List.count_cons]
        by_cases hvw : v = w
        · rw [hvw]; simp [hw_eq1, hrest_cnt_w]
        · simp [indeg1, Function.update_of_ne hvw, beq_false_of_ne (Ne.symm hvw), hvw]
    · simp only [hzero, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hz0' : ∀ v, v ∈ zeros → indeg1 v = 0 := by
        intro v hv
        have hvw : v ≠ w := fun h => hw_not_z (h ▸ hv)
        simp [indeg1, Function.update_of_ne hvw, hz0 v hv]
      have hih := ih indeg1 zeros hge1 hzn hz0'
      refine ⟨fun v => ?_, hih.2.1, fun v => ?_, by omega⟩
      · rw [hih.1 v, List.count_cons]
        by_cases hvw : v = w
        · rw [hvw]; simp [indeg1]; omega
        · simp [indeg1, Function.update_of_ne hvw, beq_false_of_ne (Ne.symm hvw)]
      · rw [hih.2.2.1 v, List.count_cons]
        by_cases hvw : v = w
        · rw [hvw]
          simp only [indeg1, Function.update_self, beq_self_eq_true, ↓reduceIte, hw_not_z, false_or]
          have hw_gt1 : 1 < indeg w := by simp [indeg1] at hzero; omega
          omega
        · simp [indeg1, Function.update_of_ne hvw, beq_false_of_ne (Ne.symm hvw)]

private def topoRemEdges (G : Digraph) (revOrder : List (Fin G.k)) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun x : Fin G.k => x ∉ revOrder), (G.adj u).length

private theorem topoLoop_spec (G : Digraph) :
    ∀ fuel (indeg : Fin G.k → ℕ) (zeros revOrder : List (Fin G.k)),
      TopoInv G indeg zeros revOrder →
      G.k - revOrder.length ≤ fuel →
      let rf := (topoLoop G fuel indeg zeros revOrder).val
      (∃ indegf, TopoInv G indegf [] rf) ∧
      (topoLoop G fuel indeg zeros revOrder).cost + 5 * topoRemEdges G rf + 2 * (G.k - rf.length) ≤
        5 * topoRemEdges G revOrder + 2 * (G.k - revOrder.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro indeg zeros revOrder hinv hfuel
    have hlen_le : revOrder.length ≤ G.k := by
      have := hinv.ord_nodup.length_le_card; simpa using this
    have hlen_eq : revOrder.length = G.k := by omega
    have hall : ∀ v : Fin G.k, v ∈ revOrder := by
      intro v
      have hsub : revOrder.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hinv.ord_nodup, hlen_eq]; simp
      have : v ∈ revOrder.toFinset := by rw [hsub]; exact Finset.mem_univ v
      exact List.mem_toFinset.mp this
    have hz_nil : zeros = [] := by
      cases h : zeros with
      | nil => rfl
      | cons v _ =>
        have := (hinv.zeros_iff v).mp (by rw [h]; exact List.mem_cons_self ..)
        exact absurd (hall v) this.1
    rw [hz_nil] at hinv
    simp only [topoLoop, Comp.pure_val, Comp.pure_cost]
    exact ⟨⟨indeg, hinv⟩, by omega⟩
  | succ fuel ih =>
    intro indeg zeros revOrder hinv hfuel
    unfold topoLoop
    cases hzs : zeros with
    | nil =>
      rw [hzs] at hinv
      simp only [Comp.pure_val, Comp.pure_cost]
      exact ⟨⟨indeg, hinv⟩, by omega⟩
    | cons u rest =>
      rw [hzs] at hinv
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
      have ⟨hu_not_ord, hu_indeg0⟩ := (hinv.zeros_iff u).mp (List.mem_cons_self ..)
      have ⟨hu_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hinv.zeros_nodup
      have hge : ∀ v, (G.adj u).count v ≤ indeg v := by
        intro v
        by_cases hv : v ∈ revOrder
        · -- Wait: can v ∈ G.adj u if v ∈ revOrder?
          -- If v ∈ G.adj u and v ∈ revOrder, then by back_closed, u ∈ revOrder! Contradiction!
          have hcnt0 : (G.adj u).count v = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            exact hu_not_ord (hinv.back_closed v hv u hmem)
          omega
        · rw [hinv.indeg_eq v hv]
          have hum : u ∈ Finset.univ.filter (fun x : Fin G.k => x ∉ revOrder) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_not_ord⟩
          exact Finset.single_le_sum (f := fun x : Fin G.k => (G.adj x).count v)
            (fun _ _ => Nat.zero_le _) hum
      have hz0 : ∀ v, v ∈ rest → indeg v = 0 := fun v hv =>
        ((hinv.zeros_iff v).mp (List.mem_cons_of_mem _ hv)).2
      have hdec := topoDecAdj_spec indeg rest (G.adj u) hge hrest_nodup hz0
      set indeg1 := (topoDecAdj indeg rest (G.adj u)).val.1
      set zeros1 := (topoDecAdj indeg rest (G.adj u)).val.2
      have hdec1 : ∀ v, indeg1 v = indeg v - (G.adj u).count v := hdec.1
      have hfilt_split : (Finset.univ.filter fun x : Fin G.k => x ∉ revOrder) =
          insert u (Finset.univ.filter fun x : Fin G.k => x ∉ u :: revOrder) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_cons]
        by_cases hxu : x = u
        · rw [hxu]; simp [hu_not_ord]
        · simp [hxu]
      have hu_not_filt : u ∉ Finset.univ.filter (fun x : Fin G.k => x ∉ u :: revOrder) := by
        simp
      have hindeg1_eq : ∀ v, v ∉ u :: revOrder →
          indeg1 v = ∑ x ∈ Finset.univ.filter (fun y : Fin G.k => y ∉ u :: revOrder),
            (G.adj x).count v := by
        intro v hv
        have hv' : v ∉ revOrder := fun h => hv (List.mem_cons_of_mem _ h)
        rw [hdec1 v, hinv.indeg_eq v hv', hfilt_split, Finset.sum_insert hu_not_filt]
        omega
      have hu_no_pred : ∀ p, u ∈ G.adj p → p ∈ revOrder := by
        intro p hp
        by_contra hp_not
        have hsum0 := hinv.indeg_eq u hu_not_ord
        rw [hu_indeg0] at hsum0
        have hpos : 0 < (G.adj p).count u := List.count_pos_iff.mpr hp
        have hpm : p ∈ Finset.univ.filter (fun x : Fin G.k => x ∉ revOrder) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_not⟩
        have hle := Finset.single_le_sum (f := fun x : Fin G.k => (G.adj x).count u)
          (fun _ _ => Nat.zero_le _) hpm
        omega
      have hinv1 : TopoInv G indeg1 zeros1 (u :: revOrder) := by
        refine ⟨List.nodup_cons.mpr ⟨hu_not_ord, hinv.ord_nodup⟩, hdec.2.1, hindeg1_eq, ?_, ?_, ?_⟩
        · intro v
          rw [hdec.2.2.1 v]
          by_cases hvu : v = u
          · rw [hvu]
            simp only [List.mem_cons_self, not_true_eq_false, false_and, iff_false]
            rintro (hr | ⟨hpos, _⟩)
            · exact hu_not_rest hr
            · have := List.count_pos_iff.mp hpos
              exact hu_not_ord (hu_no_pred u this)
          · constructor
            · rintro (hr | ⟨hpos, heq⟩)
              · have ⟨hvn, hv0⟩ := (hinv.zeros_iff v).mp (List.mem_cons_of_mem _ hr)
                refine ⟨by simp [hvu, hvn], ?_⟩
                rw [hdec1 v, hv0]; simp
              · have hvn : v ∉ revOrder := by
                  intro hvr
                  have h0 : (G.adj u).count v = 0 := by
                    rw [List.count_eq_zero]
                    intro hm; exact hu_not_ord (hinv.back_closed v hvr u hm)
                  omega
                refine ⟨by simp [hvu, hvn], ?_⟩
                rw [hdec1 v, heq]; omega
            · rintro ⟨hvnu, hv0⟩
              have hvn : v ∉ revOrder := fun h => hvnu (List.mem_cons_of_mem _ h)
              rw [hdec1 v] at hv0
              by_cases hcnt : (G.adj u).count v = 0
              · left
                have hv0' : indeg v = 0 := by omega
                have := (hinv.zeros_iff v).mpr ⟨hvn, hv0'⟩
                exact (List.mem_cons.mp this).resolve_left hvu
              · right
                have hle := hge v
                omega
        · intro a ha p hp
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_cons_of_mem _ (hu_no_pred p hp)
          · exact List.mem_cons_of_mem _ (hinv.back_closed a ha' p hp)
        · intro i j hi hj harc
          cases i with
          | zero =>
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero] at harc
              exact absurd (hu_no_pred u harc) hu_not_ord
            | succ j => omega
          | succ i =>
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at harc
              have hi_mem : revOrder[i]'(by simpa using hi) ∈ revOrder := List.getElem_mem _
              exact absurd (hinv.back_closed _ hi_mem u harc) hu_not_ord
            | succ j =>
              simp only [List.getElem_cons_succ] at harc
              have := hinv.order_forward i j (by simpa using hi) (by simpa using hj) harc
              omega
      have hrem_drop : topoRemEdges G (u :: revOrder) + (G.adj u).length = topoRemEdges G revOrder := by
        unfold topoRemEdges
        rw [hfilt_split, Finset.sum_insert hu_not_filt, add_comm]
      have hlen_lt : revOrder.length < G.k := by
        have h1 : (u :: revOrder).length ≤ G.k := by
          have := hinv1.ord_nodup.length_le_card; simpa using this
        simp at h1; omega
      have hih := ih indeg1 zeros1 (u :: revOrder) hinv1 (by simp; omega)
      refine ⟨hih.1, ?_⟩
      have hcost_dec := hdec.2.2.2
      have hcost_ih := hih.2
      simp only [List.length_cons] at hcost_ih
      omega

private theorem topoSort_init_spec (G : Digraph) :
    let indeg0 : Fin G.k → ℕ := fun _ => 0
    let indeg := (computeIndeg G indeg0 (List.finRange G.k)).val
    let zeros0 := (collectZeros indeg (List.finRange G.k)).val
    TopoInv G indeg zeros0 [] ∧
    (computeIndeg G indeg0 (List.finRange G.k)).cost ≤ 3 * G.l ∧
    (collectZeros indeg (List.finRange G.k)).cost = 2 * G.k := by
  set indeg0 : Fin G.k → ℕ := fun _ => 0
  have hcomp := computeIndeg_spec G indeg0 (List.finRange G.k)
  set indeg := (computeIndeg G indeg0 (List.finRange G.k)).val
  have hcol := collectZeros_spec indeg (List.finRange G.k)
  set zeros0 := (collectZeros indeg (List.finRange G.k)).val
  have hsum_finRange : ∀ (f : Fin G.k → ℕ), ((List.finRange G.k).map f).sum = ∑ u : Fin G.k, f u := by
    intro f
    have htf : (List.finRange G.k).toFinset = Finset.univ := by ext x; simp
    rw [← htf, List.sum_toFinset _ (List.nodup_finRange G.k)]
  have hzn : zeros0.Nodup := by
    rw [show zeros0 = _ from hcol.1]
    exact (List.nodup_finRange G.k).filter _
  refine ⟨⟨List.nodup_nil, hzn, ?_, ?_, fun _ h => absurd h List.not_mem_nil,
    fun _ _ hi => by simp at hi⟩, ?_, ?_⟩
  · intro v _
    change indeg v = _
    rw [hcomp.1 v]
    simp only [indeg0, zero_add, hsum_finRange, List.not_mem_nil, not_false_eq_true, Finset.filter_true]
  · intro v
    change v ∈ zeros0 ↔ _
    rw [show zeros0 = _ from hcol.1, List.mem_filter]
    simp only [List.mem_finRange, true_and, decide_eq_true_eq, List.not_mem_nil, not_false_eq_true]
    exact Iff.rfl
  · change (computeIndeg G indeg0 (List.finRange G.k)).cost ≤ 3 * G.l
    rw [hcomp.2, hsum_finRange]
    have := G.adj_sum_len; omega
  · change (collectZeros indeg (List.finRange G.k)).cost = 2 * G.k
    rw [hcol.2, List.length_finRange]

/-- **Topological Sort Correctness and Cost (Lemma 3.1)**:
- Always costs at most `6 * k + 8 * l + 1` operations.
- Whenever `(topoSort G).val = some order`, `order` is a permutation of `List.finRange G.k`
  such that every arc `(u, v)` has `u` strictly before `v` in `order`.
- Whenever `G.IsDAG`, `(topoSort G).val` is guaranteed to be `some order`. -/
theorem topoSort_cost_le (G : Digraph) :
    (topoSort G).cost ≤ 6 * G.k + 8 * G.l + 1 := by
  obtain ⟨hinv0, hcomp_cost, hcol_cost⟩ := topoSort_init_spec G
  set indeg0 : Fin G.k → ℕ := fun _ => 0
  set indeg := (computeIndeg G indeg0 (List.finRange G.k)).val
  set zeros0 := (collectZeros indeg (List.finRange G.k)).val
  have hloop := topoLoop_spec G G.k indeg zeros0 [] hinv0 (by simp)
  set rf := (topoLoop G G.k indeg zeros0 []).val
  obtain ⟨indegf, hinvf⟩ := hloop.1
  have hrf_len : rf.length ≤ G.k := by
    have := hinvf.ord_nodup.length_le_card; simpa using this
  have hrem0 : topoRemEdges G [] ≤ G.l := by
    unfold topoRemEdges; simpa using G.adj_sum_len
  have hloop_cost := hloop.2
  simp only [List.length_nil, Nat.sub_zero] at hloop_cost
  unfold topoSort
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, Comp.emit_val,
    Comp.emit_cost, reverseComp]
  change G.k + ((computeIndeg G indeg0 (List.finRange G.k)).cost +
    ((collectZeros indeg (List.finRange G.k)).cost +
      ((topoLoop G G.k indeg zeros0 []).cost + (rf.length + (1 +
        (if decide (rf.reverse.length = G.k) then Comp.pure (some rf.reverse)
          else Comp.pure none).cost))))) ≤ _
  by_cases hok : rf.reverse.length = G.k <;> simp only [hok, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, Comp.pure_cost] <;> omega

theorem topoSort_sound (G : Digraph) (order : List (Fin G.k))
    (h : (topoSort G).val = some order) :
    order.Perm (List.finRange G.k) ∧
    ∀ u v : Fin G.k, v ∈ G.adj u → order.idxOf u < order.idxOf v := by
  obtain ⟨hinv0, _, _⟩ := topoSort_init_spec G
  set indeg0 : Fin G.k → ℕ := fun _ => 0
  set indeg := (computeIndeg G indeg0 (List.finRange G.k)).val
  set zeros0 := (collectZeros indeg (List.finRange G.k)).val
  have hloop := topoLoop_spec G G.k indeg zeros0 [] hinv0 (by simp)
  set rf := (topoLoop G G.k indeg zeros0 []).val
  obtain ⟨indegf, hinvf⟩ := hloop.1
  unfold topoSort at h
  simp only [Comp.bind_val', Comp.emitN_val, Comp.emit_val, reverseComp] at h
  change (if decide (rf.reverse.length = G.k) then Comp.pure (some rf.reverse) else Comp.pure none).val =
    some order at h
  by_cases hok : rf.reverse.length = G.k
  · simp only [hok, decide_true, ↓reduceIte, Comp.pure_val, Option.some.injEq] at h
    subst h
    have hnodup : rf.reverse.Nodup := List.nodup_reverse.mpr hinvf.ord_nodup
    have hlen_rf : rf.length = G.k := by simpa [List.length_reverse] using hok
    have hall : ∀ v : Fin G.k, v ∈ rf := by
      intro v
      have hsub : rf.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hinvf.ord_nodup, hlen_rf]; simp
      exact List.mem_toFinset.mp (by rw [hsub]; exact Finset.mem_univ v)
    have hperm : rf.reverse.Perm (List.finRange G.k) := by
      rw [List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange G.k)]
      intro v; simp [hall v]
    refine ⟨hperm, fun u v huv => ?_⟩
    have hu_mem : u ∈ rf.reverse := List.mem_reverse.mpr (hall u)
    have hv_mem : v ∈ rf.reverse := List.mem_reverse.mpr (hall v)
    have hiu : rf.reverse.idxOf u < rf.reverse.length := List.idxOf_lt_length_iff.mpr hu_mem
    have hiv : rf.reverse.idxOf v < rf.reverse.length := List.idxOf_lt_length_iff.mpr hv_mem
    have hget_u : rf.reverse[rf.reverse.idxOf u]'hiu = u := List.getElem_idxOf hiu
    have hget_v : rf.reverse[rf.reverse.idxOf v]'hiv = v := List.getElem_idxOf hiv
    have hlen_rev : rf.reverse.length = rf.length := List.length_reverse
    have hi_rf : rf.length - 1 - rf.reverse.idxOf v < rf.length := by omega
    have hj_rf : rf.length - 1 - rf.reverse.idxOf u < rf.length := by omega
    have hrf_v : rf[rf.length - 1 - rf.reverse.idxOf v]'hi_rf = v := by
      have := List.getElem_reverse (l := rf) (i := rf.reverse.idxOf v) (by omega)
      rw [← this, hget_v]
    have hrf_u : rf[rf.length - 1 - rf.reverse.idxOf u]'hj_rf = u := by
      have := List.getElem_reverse (l := rf) (i := rf.reverse.idxOf u) (by omega)
      rw [← this, hget_u]
    have harc : rf[rf.length - 1 - rf.reverse.idxOf v]'hi_rf ∈
        G.adj (rf[rf.length - 1 - rf.reverse.idxOf u]'hj_rf) := by
      rw [hrf_v, hrf_u]; exact huv
    have hlt := hinvf.order_forward _ _ hi_rf hj_rf harc
    omega
  · have hok' : rf.length ≠ G.k := by simpa using hok
    simp [hok', Comp.pure] at h

theorem topoSort_complete_of_isDAG (G : Digraph) (hdag : G.IsDAG) :
    (topoSort G).val.isSome := by
  obtain ⟨hinv0, _, _⟩ := topoSort_init_spec G
  set indeg0 : Fin G.k → ℕ := fun _ => 0
  set indeg := (computeIndeg G indeg0 (List.finRange G.k)).val
  set zeros0 := (collectZeros indeg (List.finRange G.k)).val
  have hloop := topoLoop_spec G G.k indeg zeros0 [] hinv0 (by simp)
  set rf := (topoLoop G G.k indeg zeros0 []).val
  obtain ⟨indegf, hinvf⟩ := hloop.1
  have hall : ∀ v : Fin G.k, v ∈ rf := by
    by_contra hnot
    push Not at hnot
    obtain ⟨v0, hv0⟩ := hnot
    set S : Finset (Fin G.k) := Finset.univ.filter fun x => x ∉ rf
    have hSne : S.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩⟩
    obtain ⟨v, hvS, hv_no⟩ := exists_zero_indegree_in_subset hdag S hSne
    have hvn : v ∉ rf := (Finset.mem_filter.mp hvS).2
    have hindeg0 : indegf v = 0 := by
      rw [hinvf.indeg_eq v hvn]
      apply Finset.sum_eq_zero
      intro u hu
      exact List.count_eq_zero.mpr (hv_no u hu)
    have hvz : v ∈ ([] : List (Fin G.k)) := (hinvf.zeros_iff v).mpr ⟨hvn, hindeg0⟩
    exact List.not_mem_nil hvz
  have hlen : rf.reverse.length = G.k := by
    rw [List.length_reverse]
    have hsub : rf.toFinset = Finset.univ := by ext x; simp [hall x]
    rw [← List.toFinset_card_of_nodup hinvf.ord_nodup, hsub]; simp
  unfold topoSort
  simp only [Comp.bind_val', Comp.emitN_val, Comp.emit_val, reverseComp]
  change ((if decide (rf.reverse.length = G.k) then Comp.pure (some rf.reverse)
    else Comp.pure none).val).isSome
  simp [hlen]

/-- Topological sort directly returning a `List (Fin G.k)` on a certified DAG. -/
def topoSortDAG (G : Digraph) (_hdag : G.IsDAG) : Comp (List (Fin G.k)) :=
  Comp.map (fun o => o.getD (List.finRange G.k)) (topoSort G)

theorem topoSortDAG_correct (G : Digraph) (hdag : G.IsDAG) :
    let order := (topoSortDAG G hdag).val
    order.Perm (List.finRange G.k) ∧
    ∀ u v : Fin G.k, v ∈ G.adj u → order.idxOf u < order.idxOf v := by
  obtain ⟨order, hord⟩ := Option.isSome_iff_exists.mp (topoSort_complete_of_isDAG G hdag)
  have hval : (topoSortDAG G hdag).val = order := by
    change ((topoSort G).val).getD (List.finRange G.k) = order
    rw [hord]; rfl
  rw [hval]
  exact topoSort_sound G order hord

theorem topoSortDAG_cost_le (G : Digraph) (hdag : G.IsDAG) :
    (topoSortDAG G hdag).cost ≤ 6 * G.k + 8 * G.l + 1 := by
  exact topoSort_cost_le G

/-! ## Part 3: Stable Counting Sort (Lemma 3.1) -/

private def countKeys {α : Type} {k : ℕ} (key : α → Fin k) (cnt : Fin k → ℕ) :
    List α → Comp (Fin k → ℕ)
  | [] => Comp.pure cnt
  | x :: xs =>
    Comp.bind (Comp.emitN .arrayWrite 3 (Function.update cnt (key x) (cnt (key x) + 1))) fun cnt' =>
      countKeys key cnt' xs

private def prefixSums {k : ℕ} (cnt : Fin k → ℕ) (acc : ℕ) (pref : Fin k → ℕ) :
    List (Fin k) → Comp (Fin k → ℕ)
  | [] => Comp.pure pref
  | j :: js =>
    Comp.bind (Comp.emitN .wordAdd 3 (Function.update pref j acc)) fun pref' =>
      prefixSums cnt (acc + cnt j) pref' js

private def placeBuckets {α : Type} {k : ℕ} (key : α → Fin k) :
    List α → Comp (Fin k → List α)
  | [] => Comp.pure (fun _ => [])
  | x :: xs =>
    Comp.bind (placeBuckets key xs) fun bkts =>
      Comp.emitN .arrayWrite 3 (Function.update bkts (key x) (x :: bkts (key x)))

/-- Stable counting sort of `xs : List α` on keys `key : α → Fin k`, costing `O(|xs| + k)`. -/
def countingSort {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) : Comp (List α) :=
  Comp.bind (Comp.emitN .arrayWrite k (fun _ : Fin k => 0)) fun cnt0 =>
    Comp.bind (countKeys key cnt0 xs) fun cnt =>
      Comp.bind (prefixSums cnt 0 (fun _ => 0) (List.finRange k)) fun _pref =>
        Comp.bind (placeBuckets key xs) fun bkts =>
          Comp.emitN .arrayRead (k + xs.length) ((List.finRange k).flatMap bkts)

private theorem countKeys_cost {α : Type} {k : ℕ} (key : α → Fin k) (cnt : Fin k → ℕ)
    (xs : List α) : (countKeys key cnt xs).cost = 3 * xs.length := by
  induction xs generalizing cnt with
  | nil => simp [countKeys]
  | cons x rest ih =>
    unfold countKeys
    simp only [Comp.bind_cost', Comp.emitN_cost, List.length_cons]
    rw [ih]; omega

private theorem prefixSums_cost {k : ℕ} (cnt : Fin k → ℕ) (acc : ℕ) (pref : Fin k → ℕ)
    (js : List (Fin k)) : (prefixSums cnt acc pref js).cost = 3 * js.length := by
  induction js generalizing acc pref with
  | nil => simp [prefixSums]
  | cons j rest ih =>
    unfold prefixSums
    simp only [Comp.bind_cost', Comp.emitN_cost, List.length_cons]
    rw [ih]; omega

private theorem placeBuckets_spec {α : Type} {k : ℕ} (key : α → Fin k) (xs : List α) :
    (∀ j : Fin k, (placeBuckets key xs).val j = xs.filter (fun x => decide (key x = j))) ∧
    (placeBuckets key xs).cost = 3 * xs.length := by
  induction xs with
  | nil => simp [placeBuckets]
  | cons x rest ih =>
    unfold placeBuckets
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost,
      List.filter_cons, List.length_cons]
    refine ⟨fun j => ?_, by omega⟩
    by_cases hxj : key x = j
    · rw [hxj]; simp [ih.1 j]
    · simp [Function.update_of_ne (Ne.symm hxj), hxj, ih.1 j]

private theorem flatMap_filter_perm {α : Type} {k : ℕ} (key : α → Fin k)
    (js : List (Fin k)) (hnd : js.Nodup) (xs : List α) :
    (js.flatMap fun j => xs.filter (fun x => decide (key x = j))).Perm
      (xs.filter fun x => decide (key x ∈ js)) := by
  induction js with
  | nil => simp
  | cons j rest ih =>
    obtain ⟨hj_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons]
    have h1 := ih hrest_nd
    have hperm_app : (xs.filter (fun x => decide (key x = j)) ++
        xs.filter (fun x => decide (key x ∈ rest))).Perm
        (xs.filter (fun x => decide (key x ∈ j :: rest))) := by
      clear ih h1
      induction xs with
      | nil => simp
      | cons x tl iht =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        by_cases hxj : key x = j
        · simp only [hxj, hj_not, List.mem_cons_self, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.cons_append]
          exact List.Perm.cons x iht
        · by_cases hxr : key x ∈ rest
          · have hmem : key x ∈ j :: rest := List.mem_cons.mpr (Or.inr hxr)
            simp only [hxj, hxr, hmem, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact List.perm_middle.trans (List.Perm.cons x iht)
          · have hmem : key x ∉ j :: rest := by simp [hxj, hxr]
            simp only [hxj, hxr, hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact iht
    exact (List.Perm.append_left _ h1).trans hperm_app

/-- **Counting Sort Correctness, Stability, and Cost (Lemma 3.1)**:
- Output is a permutation of `xs`.
- Output is sorted monotonically by `key`.
- Output is stable: for every key `j`, elements with key `j` appear in their original input order.
- Cost is at most `7 * (|xs| + k)` operations. -/
theorem countingSort_perm {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) :
    (countingSort k key xs).val.Perm xs := by
  unfold countingSort
  simp only [Comp.bind_val', Comp.emitN_val]
  have hb := (placeBuckets_spec key xs).1
  have heq : (List.finRange k).flatMap (placeBuckets key xs).val =
      (List.finRange k).flatMap (fun j => xs.filter (fun x => decide (key x = j))) := by
    congr 1; funext j; exact hb j
  rw [heq]
  have h := flatMap_filter_perm key (List.finRange k) (List.nodup_finRange k) xs
  have hfilt : xs.filter (fun x => decide (key x ∈ List.finRange k)) = xs := by
    rw [List.filter_eq_self]
    intro x _; simp [List.mem_finRange]
  rwa [hfilt] at h

theorem countingSort_sorted {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) :
    (countingSort k key xs).val.Pairwise (fun a b => key a ≤ key b) := by
  unfold countingSort
  simp only [Comp.bind_val', Comp.emitN_val]
  have hb := (placeBuckets_spec key xs).1
  have hpair_finRange : (List.finRange k).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact Fin.mk_le_mk.mpr (le_of_lt hij)
  have hgen : ∀ (js : List (Fin k)), js.Pairwise (· ≤ ·) →
      (js.flatMap (placeBuckets key xs).val).Pairwise (fun a b => key a ≤ key b) := by
    intro js hjs
    induction js with
    | nil => simp
    | cons j rest ih =>
      obtain ⟨hj_le, hrest_p⟩ := List.pairwise_cons.mp hjs
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih hrest_p, ?_⟩
      · rw [hb j]
        refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (by simp [List.pairwise_iff_getElem])
        intro a b ha hb' _
        have hka := of_decide_eq_true (List.mem_filter.mp ha).2
        have hkb := of_decide_eq_true (List.mem_filter.mp hb').2
        rw [hka, hkb]
      · intro a ha b hb'
        rw [hb j, List.mem_filter] at ha
        obtain ⟨j', hj', hbj'⟩ := List.mem_flatMap.mp hb'
        rw [hb j', List.mem_filter] at hbj'
        rw [of_decide_eq_true ha.2, of_decide_eq_true hbj'.2]
        exact hj_le j' hj'
  exact hgen (List.finRange k) hpair_finRange

theorem countingSort_stable {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) (j : Fin k) :
    (countingSort k key xs).val.filter (fun x => decide (key x = j)) =
      xs.filter (fun x => decide (key x = j)) := by
  unfold countingSort
  simp only [Comp.bind_val', Comp.emitN_val]
  have hb := (placeBuckets_spec key xs).1
  rw [List.filter_flatMap]
  have hgen : ∀ (js : List (Fin k)), js.Nodup → j ∈ js →
      (js.flatMap fun i => ((placeBuckets key xs).val i).filter (fun x => decide (key x = j))) =
        xs.filter (fun x => decide (key x = j)) := by
    intro js hnd hj
    induction js with
    | nil => exact absurd hj List.not_mem_nil
    | cons i rest ih =>
      obtain ⟨hi_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons]
      by_cases hij : i = j
      · subst hij
        have hhead : ((placeBuckets key xs).val i).filter (fun x => decide (key x = i)) =
            xs.filter (fun x => decide (key x = i)) := by
          rw [hb i, List.filter_filter]; congr 1; funext x; simp
        have htail : (rest.flatMap fun m =>
            ((placeBuckets key xs).val m).filter (fun x => decide (key x = i))) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro m hm
          rw [hb m, List.filter_filter, List.filter_eq_nil_iff]
          intro x _
          have hmi : m ≠ i := fun h => hi_not (h ▸ hm)
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro h1 h2; exact hmi (h2.symm.trans h1)
        rw [hhead, htail, List.append_nil]
      · have hj_rest : j ∈ rest := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
        have hhead : ((placeBuckets key xs).val i).filter (fun x => decide (key x = j)) = [] := by
          rw [hb i, List.filter_filter, List.filter_eq_nil_iff]
          intro x _
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro h1 h2; exact hij (h2.symm.trans h1)
        rw [hhead, List.nil_append, ih hrest_nd hj_rest]
  exact hgen (List.finRange k) (List.nodup_finRange k) (List.mem_finRange j)

/-- Semantic bucket-list characterization used to verify the separately
implemented retained scalar-handle counting sort. This theorem evaluates no
bucket list on that implementation's executed path. -/
theorem countingSort_reference_value {α : Type} (k : ℕ) (key : α→Fin k) (xs : List α) :
    (countingSort k key xs).val=
      (List.finRange k).flatMap (fun j=>xs.filter (fun x=>decide (key x=j))) :=by
  simp only [countingSort,Comp.bind_val',Comp.emitN_val]
  congr 1
  funext j
  exact (placeBuckets_spec key xs).1 j

theorem countingSort_cost_eq {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) :
    (countingSort k key xs).cost = 5 * k + 7 * xs.length := by
  unfold countingSort
  simp only [Comp.bind_cost', Comp.emitN_cost]
  rw [countKeys_cost, prefixSums_cost, (placeBuckets_spec key xs).2, List.length_finRange]
  omega

theorem countingSort_cost_le {α : Type} (k : ℕ) (key : α → Fin k) (xs : List α) :
    (countingSort k key xs).cost ≤ 7 * (xs.length + k) := by
  unfold countingSort
  simp only [Comp.bind_cost', Comp.emitN_cost]
  rw [countKeys_cost, prefixSums_cost, (placeBuckets_spec key xs).2, List.length_finRange]
  omega

/-! ## Part 4: Linear-Time Selection (BFPRT Median-of-Medians, Lemma 3.1) -/

section BFPRT

open Classical

/-- `v` is the 0-indexed rank-`r` order statistic of `xs : List ℝ`. -/
def IsOrderStatistic (xs : List ℝ) (r : ℕ) (v : ℝ) : Prop :=
  v ∈ xs ∧
  (xs.filter fun x => decide (x < v)).length ≤ r ∧
  r < (xs.filter fun x => decide (x ≤ v)).length

/-- The rank-`r` order statistic is unique. -/
theorem isOrderStatistic_unique {xs : List ℝ} {r : ℕ} {v1 v2 : ℝ}
    (h1 : IsOrderStatistic xs r v1) (h2 : IsOrderStatistic xs r v2) : v1 = v2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (xs.filter fun x => decide (x ≤ v1)).length ≤
        (xs.filter fun x => decide (x < v2)).length := by
      clear h1 h2 hne
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.filter_cons]
        by_cases hx1 : x ≤ v1
        · have hx2 : x < v2 := lt_of_le_of_lt hx1 hlt
          simp [hx1, hx2]; omega
        · by_cases hx2 : x < v2 <;> simp [hx1, hx2] <;> omega
    have := h1.2.2; have := h2.2.1; omega
  · have hsub : (xs.filter fun x => decide (x ≤ v2)).length ≤
        (xs.filter fun x => decide (x < v1)).length := by
      clear h1 h2 hne
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.filter_cons]
        by_cases hx2 : x ≤ v2
        · have hx1 : x < v1 := lt_of_le_of_lt hx2 hgt
          simp [hx1, hx2]; omega
        · by_cases hx1 : x < v1 <;> simp [hx1, hx2] <;> omega
    have := h2.2.2; have := h1.2.1; omega

theorem isOrderStatistic_perm {xs ys : List ℝ} {r : ℕ} {v : ℝ} (hp : xs.Perm ys)
    (h : IsOrderStatistic xs r v) : IsOrderStatistic ys r v := by
  refine ⟨hp.subset h.1, ?_, ?_⟩
  · rw [← (hp.filter _).length_eq]; exact h.2.1
  · rw [← (hp.filter _).length_eq]; exact h.2.2

theorem isOrderStatistic_of_sorted {ys : List ℝ} (hsort : ys.Pairwise (· ≤ ·))
    (r : ℕ) (hr : r < ys.length) : IsOrderStatistic ys r (ys[r]'hr) := by
  refine ⟨List.getElem_mem hr, ?_, ?_⟩
  · -- elements < ys[r] can only occur at indices < r
    have haux : ∀ (l : List ℝ) (k : ℕ) (hk : k < l.length), l.Pairwise (· ≤ ·) →
        (l.filter fun x => decide (x < l[k]'hk)).length ≤ k := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons a rest ih =>
        intro k hk hp
        obtain ⟨ha_le, hrest⟩ := List.pairwise_cons.mp hp
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false, decide_false]
          have hnil : rest.filter (fun x => decide (x < a)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            simp only [decide_eq_true_eq, not_lt]
            exact ha_le x hx
          simp [hnil]
        | succ k =>
          simp only [List.getElem_cons_succ, List.filter_cons]
          have h1 := ih k (by simpa using hk) hrest
          split_ifs <;> simp <;> omega
    exact haux ys r hr hsort
  · -- all indices ≤ r satisfy ys[i] ≤ ys[r], so at least r + 1 elements are ≤ ys[r]
    have haux : ∀ (l : List ℝ) (k : ℕ) (hk : k < l.length), l.Pairwise (· ≤ ·) →
        k < (l.filter fun x => decide (x ≤ l[k]'hk)).length := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons a rest ih =>
        intro k hk hp
        obtain ⟨ha_le, hrest⟩ := List.pairwise_cons.mp hp
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, List.filter_cons, le_refl, decide_true, ↓reduceIte,
            List.length_cons]
          omega
        | succ k =>
          simp only [List.getElem_cons_succ, List.filter_cons]
          have ha : a ≤ rest[k]'(by simpa using hk) := ha_le _ (List.getElem_mem _)
          simp only [ha, decide_true, ↓reduceIte, List.length_cons]
          have h1 := ih k (by simpa using hk) hrest
          omega
    exact haux ys r hr hsort

/-- Insertion step in `Comp` for bounded-size sorting. -/
noncomputable def insertComp (x : ℝ) : List ℝ → Comp (List ℝ)
  | [] => Comp.pure [x]
  | y :: ys =>
    Comp.bind (Comp.realLe x y) fun le =>
      if le then Comp.emit .realCopy (x :: y :: ys)
      else Comp.bind (insertComp x ys) fun rest => Comp.emit .realCopy (y :: rest)

/-- Insertion sort in `Comp`, costing at most `2 * n^2 + n` ops. -/
noncomputable def insertionSortComp : List ℝ → Comp (List ℝ)
  | [] => Comp.pure []
  | x :: xs =>
    Comp.bind (insertionSortComp xs) fun sorted => insertComp x sorted

private theorem insertComp_spec (x : ℝ) (ys : List ℝ) (hsort : ys.Pairwise (· ≤ ·)) :
    (insertComp x ys).val.Perm (x :: ys) ∧
    (insertComp x ys).val.Pairwise (· ≤ ·) ∧
    (insertComp x ys).cost ≤ 2 * ys.length + 2 := by
  induction ys with
  | nil => simp [insertComp]
  | cons y rest ih =>
    obtain ⟨hy_le, hrest⟩ := List.pairwise_cons.mp hsort
    unfold insertComp
    simp only [Comp.bind_val', Comp.bind_cost', Comp.realLe, Comp.emit_val, Comp.emit_cost,
      List.length_cons]
    by_cases hxy : x ≤ y
    · simp only [decide_eq_true hxy, ↓reduceIte, Comp.emit_val, Comp.emit_cost]
      refine ⟨List.Perm.refl _, List.pairwise_cons.mpr ⟨?_, hsort⟩, by omega⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact hxy.trans (hy_le z hz')
    · simp only [decide_eq_false hxy, Bool.false_eq_true, ↓reduceIte, Comp.bind_val',
        Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      have hyx : y ≤ x := le_of_not_ge hxy
      obtain ⟨hp, hs, hc⟩ := ih hrest
      refine ⟨(List.Perm.cons y hp).trans (List.Perm.swap x y rest),
        List.pairwise_cons.mpr ⟨?_, hs⟩, by omega⟩
      intro z hz
      rcases List.mem_cons.mp (hp.subset hz) with rfl | hz'
      · exact hyx
      · exact hy_le z hz'

theorem insertionSortComp_spec (xs : List ℝ) :
    (insertionSortComp xs).val.Perm xs ∧
    (insertionSortComp xs).val.Pairwise (· ≤ ·) ∧
    (insertionSortComp xs).cost ≤ 2 * xs.length ^ 2 + 2 * xs.length := by
  induction xs with
  | nil => simp [insertionSortComp]
  | cons x rest ih =>
    unfold insertionSortComp
    simp only [Comp.bind_val', Comp.bind_cost', List.length_cons]
    obtain ⟨hp1, hs1, hc1⟩ := ih
    obtain ⟨hp2, hs2, hc2⟩ := insertComp_spec x (insertionSortComp rest).val hs1
    have hlen : (insertionSortComp rest).val.length = rest.length := hp1.length_eq
    refine ⟨hp2.trans (List.Perm.cons x hp1), hs2, ?_⟩
    rw [hlen] at hc2
    nlinarith

/-- Partition a list into groups of 5 and at most one smaller last group. -/
def chunks5 : List ℝ → List (List ℝ)
  | a :: b :: c :: d :: e :: rest => [a, b, c, d, e] :: chunks5 rest
  | [] => []
  | xs => [xs]

theorem chunks5_flatten (xs : List ℝ) : (chunks5 xs).flatten = xs := by
  match xs with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | [a, b, c] => rfl
  | [a, b, c, d] => rfl
  | a :: b :: c :: d :: e :: rest =>
    simp only [chunks5, List.flatten_cons]
    rw [chunks5_flatten rest]; rfl

theorem chunks5_length (xs : List ℝ) : (chunks5 xs).length = (xs.length + 4) / 5 := by
  match xs with
  | [] => simp [chunks5]
  | [a] => simp [chunks5]
  | [a, b] => simp [chunks5]
  | [a, b, c] => simp [chunks5]
  | [a, b, c, d] => simp [chunks5]
  | a :: b :: c :: d :: e :: rest =>
    simp only [chunks5, List.length_cons]
    rw [chunks5_length rest]; omega

theorem chunks5_mem_bounds (xs : List ℝ) :
    ∀ c ∈ chunks5 xs, 0 < c.length ∧ c.length ≤ 5 := by
  match xs with
  | [] => simp [chunks5]
  | [a] => simp [chunks5]
  | [a, b] => simp [chunks5]
  | [a, b, c] => simp [chunks5]
  | [a, b, c, d] => simp [chunks5]
  | a :: b :: c :: d :: e :: rest =>
    intro c hc
    simp only [chunks5, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · simp
    · exact chunks5_mem_bounds rest c hc'

theorem chunks5_incomplete_le_one (xs : List ℝ) :
    ((chunks5 xs).filter fun c => decide (c.length < 5)).length ≤ 1 := by
  match xs with
  | [] => simp [chunks5]
  | [a] => simp [chunks5]
  | [a, b] => simp [chunks5]
  | [a, b, c] => simp [chunks5]
  | [a, b, c, d] => simp [chunks5]
  | a :: b :: c :: d :: e :: rest =>
    simp only [chunks5, List.filter_cons]
    exact chunks5_incomplete_le_one rest

/-- Compute the median of each chunk (sorting each chunk of size `≤ 5`). -/
noncomputable def mediansOfChunks : List (List ℝ) → Comp (List ℝ)
  | [] => Comp.pure []
  | c :: cs =>
    Comp.bind (insertionSortComp c) fun sc =>
      Comp.bind (Comp.emit .arrayRead (sc.getD (sc.length / 2) 0)) fun med =>
        Comp.bind (mediansOfChunks cs) fun rest =>
          Comp.pure (med :: rest)

private theorem mediansOfChunks_spec (cs : List (List ℝ))
    (hbd : ∀ c ∈ cs, 0 < c.length ∧ c.length ≤ 5) :
    let meds := (mediansOfChunks cs).val
    meds.length = cs.length ∧
    (∀ m ∈ meds, m ∈ cs.flatten) ∧
    (∀ piv : ℝ,
      3 * ((meds.filter fun m => decide (m ≤ piv)).length -
          (cs.filter fun c => decide (c.length < 5)).length) ≤
        (cs.flatten.filter fun x => decide (x ≤ piv)).length) ∧
    (∀ piv : ℝ,
      3 * ((meds.filter fun m => decide (piv ≤ m)).length -
          (cs.filter fun c => decide (c.length < 5)).length) ≤
        (cs.flatten.filter fun x => decide (piv ≤ x)).length) ∧
    (mediansOfChunks cs).cost ≤ 61 * cs.length := by
  induction cs with
  | nil => simp [mediansOfChunks]
  | cons c rest ih =>
    have ⟨hc_pos, hc_le5⟩ := hbd c (List.mem_cons_self ..)
    have hrest := ih (fun c' hc' => hbd c' (List.mem_cons_of_mem _ hc'))
    unfold mediansOfChunks
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, Comp.pure_val,
      Comp.pure_cost, List.length_cons, List.flatten_cons]
    obtain ⟨hp_c, hsort_c, hcost_c⟩ := insertionSortComp_spec c
    set sc := (insertionSortComp c).val
    have hlen_sc : sc.length = c.length := hp_c.length_eq
    have hmid_lt : sc.length / 2 < sc.length := by omega
    set med := sc.getD (sc.length / 2) 0
    have hmed_eq : med = sc[sc.length / 2]'hmid_lt := by
      simp [med, List.getD_eq_getElem?_getD, hmid_lt]
    have hmed_mem : med ∈ c := hp_c.subset (by rw [hmed_eq]; exact List.getElem_mem hmid_lt)
    have hfilt_app : ∀ (p : ℝ → Bool),
        ((c ++ rest.flatten).filter p).length = (c.filter p).length + (rest.flatten.filter p).length := by
      intro p; rw [List.filter_append, List.length_append]
    have h3_le : ∀ piv : ℝ, c.length = 5 → med ≤ piv →
        3 ≤ (c.filter fun x => decide (x ≤ piv)).length := by
      intro piv h5 hmp
      rw [← (hp_c.filter _).length_eq]
      have hsc5 : sc.length = 5 := by omega
      have hstat := isOrderStatistic_of_sorted hsort_c 2 (by omega)
      have hsc2 : sc[2]'(by omega) = med := by
        rw [hmed_eq]; congr 1; omega
      rw [hsc2] at hstat
      have hmono : (sc.filter fun x => decide (x ≤ med)).length ≤
          (sc.filter fun x => decide (x ≤ piv)).length := by
        clear hstat hsc2 hmed_eq h5 hsc5 hmid_lt hlen_sc hp_c hsort_c hcost_c hrest
        induction sc with
        | nil => simp
        | cons x tl iht =>
          simp only [List.filter_cons]
          by_cases h1 : x ≤ med
          · have h2 : x ≤ piv := h1.trans hmp
            simp [h1, h2]; omega
          · by_cases h2 : x ≤ piv <;> simp [h1, h2] <;> omega
      have := hstat.2.2; omega
    have h3_ge : ∀ piv : ℝ, c.length = 5 → piv ≤ med →
        3 ≤ (c.filter fun x => decide (piv ≤ x)).length := by
      intro piv h5 hpm
      rw [← (hp_c.filter _).length_eq]
      have hsc5 : sc.length = 5 := by omega
      have hstat := isOrderStatistic_of_sorted hsort_c 2 (by omega)
      have hsc2 : sc[2]'(by omega) = med := by
        rw [hmed_eq]; congr 1; omega
      rw [hsc2] at hstat
      have hcompl : (sc.filter fun x => decide (x < med)).length +
          (sc.filter fun x => decide (med ≤ x)).length = sc.length := by
        clear hstat hsc2 hmed_eq h5 hsc5 hmid_lt hlen_sc hp_c hsort_c hcost_c hrest
        induction sc with
        | nil => simp
        | cons x tl iht =>
          simp only [List.filter_cons, List.length_cons]
          by_cases h1 : x < med
          · have h2 : ¬ (med ≤ x) := not_le.mpr h1
            simp [h1, h2]; omega
          · have h2 : med ≤ x := le_of_not_gt h1
            simp [h1, h2]; omega
      have hmono : (sc.filter fun x => decide (med ≤ x)).length ≤
          (sc.filter fun x => decide (piv ≤ x)).length := by
        clear hstat hsc2 hmed_eq h5 hsc5 hmid_lt hlen_sc hp_c hsort_c hcost_c hrest hcompl
        induction sc with
        | nil => simp
        | cons x tl iht =>
          simp only [List.filter_cons]
          by_cases h1 : med ≤ x
          · have h2 : piv ≤ x := hpm.trans h1
            simp [h1, h2]; omega
          · by_cases h2 : piv ≤ x <;> simp [h1, h2] <;> omega
      have := hstat.2.1; omega
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact List.mem_append_left _ hmed_mem
      · exact List.mem_append_right _ (hrest.2.1 m hm')
    · intro piv
      rw [hfilt_app]
      change 3 * (((med :: (mediansOfChunks rest).val).filter fun m => decide (m ≤ piv)).length -
          ((c :: rest).filter fun c => decide (c.length < 5)).length) ≤ _
      simp only [List.filter_cons]
      have hrec := hrest.2.2.1 piv
      by_cases hlt5 : c.length < 5
      · simp only [hlt5, decide_true, ↓reduceIte, List.length_cons]
        by_cases hmp : med ≤ piv <;>
          simp only [hmp, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
      · have h5 : c.length = 5 := by omega
        simp only [hlt5, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hmp : med ≤ piv
        · simp only [hmp, decide_true, ↓reduceIte, List.length_cons]
          have h3 := h3_le piv h5 hmp; omega
        · simp only [hmp, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · intro piv
      rw [hfilt_app]
      change 3 * (((med :: (mediansOfChunks rest).val).filter fun m => decide (piv ≤ m)).length -
          ((c :: rest).filter fun c => decide (c.length < 5)).length) ≤ _
      simp only [List.filter_cons]
      have hrec := hrest.2.2.2.1 piv
      by_cases hlt5 : c.length < 5
      · simp only [hlt5, decide_true, ↓reduceIte, List.length_cons]
        by_cases hpm : piv ≤ med <;>
          simp only [hpm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
      · have h5 : c.length = 5 := by omega
        simp only [hlt5, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hpm : piv ≤ med
        · simp only [hpm, decide_true, ↓reduceIte, List.length_cons]
          have h3 := h3_ge piv h5 hpm; omega
        · simp only [hpm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have hcost_bound : (insertionSortComp c).cost ≤ 60 := by nlinarith
      have := hrest.2.2.2.2
      omega

/-- Three-way partition of `xs` around `piv` into `(lt, eq, gt)` in `4 * |xs|` ops. -/
noncomputable def partition3Comp (piv : ℝ) : List ℝ → Comp (List ℝ × List ℝ × List ℝ)
  | [] => Comp.pure ([], [], [])
  | x :: xs =>
    Comp.bind (partition3Comp piv xs) fun (lt, eq, gt) =>
      Comp.bind (Comp.realLt x piv) fun isLt =>
        if isLt then Comp.emitN .realCopy 3 (x :: lt, eq, gt)
        else
          Comp.bind (Comp.realLt piv x) fun isGt =>
            if isGt then Comp.emitN .realCopy 2 (lt, eq, x :: gt)
            else Comp.emitN .realCopy 2 (lt, x :: eq, gt)

private theorem partition3Comp_spec (piv : ℝ) (xs : List ℝ) :
    let res := (partition3Comp piv xs).val
    res.1 = xs.filter (fun x => decide (x < piv)) ∧
    res.2.1 = xs.filter (fun x => decide (x = piv)) ∧
    res.2.2 = xs.filter (fun x => decide (piv < x)) ∧
    (partition3Comp piv xs).cost ≤ 4 * xs.length := by
  induction xs with
  | nil => simp [partition3Comp]
  | cons x rest ih =>
    unfold partition3Comp
    simp only [Comp.bind_val', Comp.bind_cost', Comp.realLt, Comp.emit_val, Comp.emit_cost,
      List.filter_cons, List.length_cons]
    by_cases hlt : x < piv
    · have hne : x ≠ piv := ne_of_lt hlt
      have hngt : ¬ (piv < x) := not_lt.mpr (le_of_lt hlt)
      simp only [decide_eq_true hlt, ↓reduceIte, Comp.emitN_val, Comp.emitN_cost, hne, decide_false,
        hngt]
      exact ⟨by rw [ih.1], ih.2.1, ih.2.2.1, by omega⟩
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Comp.bind_val',
        Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      by_cases hgt : piv < x
      · have hne : x ≠ piv := ne_of_gt hgt
        simp only [decide_eq_true hgt, ↓reduceIte, Comp.emitN_val, Comp.emitN_cost, hne, decide_false]
        exact ⟨ih.1, ih.2.1, by rw [ih.2.2.1], by omega⟩
      · have heq : x = piv := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        simp only [heq, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.emitN_val,
          Comp.emitN_cost, decide_true]
        exact ⟨ih.1, by rw [ih.2.1], ih.2.2.1, by omega⟩

/-- **BFPRT Size Bounds (Lemma 3.1)**: when `piv` is the median of group medians of `xs`,
both strict partition sides have size at most `7p/10 + 6` and the two recursive sizes
sum to at most `9p/10 + 7`. -/
theorem bfprt_partition_size_bounds (xs : List ℝ) (piv : ℝ)
    (hpiv : IsOrderStatistic (mediansOfChunks (chunks5 xs)).val
      ((mediansOfChunks (chunks5 xs)).val.length / 2) piv) :
    let meds := (mediansOfChunks (chunks5 xs)).val
    let lt := xs.filter (fun x => decide (x < piv))
    let gt := xs.filter (fun x => decide (piv < x))
    lt.length ≤ 7 * xs.length / 10 + 6 ∧
    gt.length ≤ 7 * xs.length / 10 + 6 ∧
    meds.length + max lt.length gt.length ≤ 9 * xs.length / 10 + 7 := by
  have hmc := mediansOfChunks_spec (chunks5 xs) (chunks5_mem_bounds xs)
  have hflat := chunks5_flatten xs
  have hinc := chunks5_incomplete_le_one xs
  have hglen : (mediansOfChunks (chunks5 xs)).val.length = (xs.length + 4) / 5 := by
    rw [hmc.1, chunks5_length]
  set meds := (mediansOfChunks (chunks5 xs)).val
  set g := meds.length
  -- Complimentary filter sums
  have hcompl_lt : ∀ (l : List ℝ),
      (l.filter fun x => decide (x < piv)).length +
      (l.filter fun x => decide (piv ≤ x)).length = l.length := by
    intro l; induction l with
    | nil => simp
    | cons x rest ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases h : x < piv
      · simp [h, not_le.mpr h]; omega
      · simp [h, le_of_not_gt h]; omega
  have hcompl_gt : ∀ (l : List ℝ),
      (l.filter fun x => decide (piv < x)).length +
      (l.filter fun x => decide (x ≤ piv)).length = l.length := by
    intro l; induction l with
    | nil => simp
    | cons x rest ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases h : piv < x
      · simp [h, not_le.mpr h]; omega
      · simp [h, le_of_not_gt h]; omega
  have hle_meds : g / 2 < (meds.filter fun m => decide (m ≤ piv)).length := hpiv.2.2
  have hge_meds : g - g / 2 ≤ (meds.filter fun m => decide (piv ≤ m)).length := by
    have h1 := hpiv.2.1; have h2 := hcompl_lt meds; omega
  have hle_xs : 3 * ((meds.filter fun m => decide (m ≤ piv)).length -
      ((chunks5 xs).filter fun c => decide (c.length < 5)).length) ≤
      (xs.filter fun x => decide (x ≤ piv)).length := by
    have := hmc.2.2.1 piv; rwa [hflat] at this
  have hge_xs : 3 * ((meds.filter fun m => decide (piv ≤ m)).length -
      ((chunks5 xs).filter fun c => decide (c.length < 5)).length) ≤
      (xs.filter fun x => decide (piv ≤ x)).length := by
    have := hmc.2.2.2.1 piv; rwa [hflat] at this
  have hcl := hcompl_lt xs
  have hcg := hcompl_gt xs
  have hlt_bound : (xs.filter fun x => decide (x < piv)).length ≤ 7 * xs.length / 10 + 6 := by omega
  have hgt_bound : (xs.filter fun x => decide (piv < x)).length ≤ 7 * xs.length / 10 + 6 := by omega
  refine ⟨hlt_bound, hgt_bound, ?_⟩
  rcases le_total (xs.filter fun x => decide (x < piv)).length
      (xs.filter fun x => decide (piv < x)).length with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-- Fuel-bounded BFPRT linear-time selection algorithm with bounded-input cutoff `140`. -/
noncomputable def bfprtSelectAux : ℕ → List ℝ → ℕ → Comp ℝ
  | 0, xs, r => Comp.pure (xs.getD r 0)
  | fuel + 1, xs, r =>
    if xs.length ≤ 140 then
      Comp.bind (insertionSortComp xs) fun sorted =>
        Comp.emit .arrayRead (sorted.getD r 0)
    else
      Comp.bind (Comp.emitN .arrayRead xs.length (chunks5 xs)) fun cs =>
        Comp.bind (mediansOfChunks cs) fun meds =>
          Comp.bind (bfprtSelectAux fuel meds (meds.length / 2)) fun piv =>
            Comp.bind (partition3Comp piv xs) fun (lt, eq, gt) =>
              Comp.bind (Comp.emit .wordCmp (decide (r < lt.length))) fun inLt =>
                if inLt then bfprtSelectAux fuel lt r
                else
                  Comp.bind (Comp.emit .wordCmp (decide (r < lt.length + eq.length))) fun inEq =>
                    if inEq then Comp.pure piv
                    else bfprtSelectAux fuel gt (r - lt.length - eq.length)

/-- Linear-time BFPRT selection returning the rank-`r` order statistic of `xs`. -/
noncomputable def bfprtSelect (xs : List ℝ) (r : ℕ) (_hr : r < xs.length) : Comp ℝ :=
  bfprtSelectAux xs.length xs r

private theorem filter_trichotomy_sum (xs : List ℝ) (piv : ℝ) :
    (xs.filter fun x => decide (x < piv)).length +
    (xs.filter fun x => decide (x = piv)).length +
    (xs.filter fun x => decide (piv < x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases lt_trichotomy x piv with h1 | rfl | h3
    · simp [h1, ne_of_lt h1, not_lt.mpr (le_of_lt h1)]; omega
    · simp; omega
    · simp [h3, ne_of_gt h3, not_lt.mpr (le_of_lt h3)]; omega

private theorem filter_le_eq_lt_add_eq (xs : List ℝ) (piv : ℝ) :
    (xs.filter fun x => decide (x ≤ piv)).length =
    (xs.filter fun x => decide (x < piv)).length +
    (xs.filter fun x => decide (x = piv)).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    rcases lt_trichotomy x piv with h1 | rfl | h3
    · simp [h1, le_of_lt h1, ne_of_lt h1]; omega
    · simp; omega
    · simp [not_le.mpr h3, not_lt.mpr (le_of_lt h3), ne_of_gt h3]; omega

private theorem filter_lt_gt_split (xs : List ℝ) {piv ans : ℝ} (hpa : piv < ans) :
    (xs.filter fun x => decide (x < ans)).length =
    (xs.filter fun x => decide (x ≤ piv)).length +
    ((xs.filter fun x => decide (piv < x)).filter fun x => decide (x < ans)).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    by_cases h1 : x ≤ piv
    · have h2 : x < ans := lt_of_le_of_lt h1 hpa
      have h3 : ¬ (piv < x) := not_lt.mpr h1
      simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega
    · have h3 : piv < x := lt_of_not_ge h1
      by_cases h2 : x < ans
      · simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_cons, List.length_cons]
        omega
      · simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_cons]
        omega

private theorem filter_le_gt_split (xs : List ℝ) {piv ans : ℝ} (hpa : piv < ans) :
    (xs.filter fun x => decide (x ≤ ans)).length =
    (xs.filter fun x => decide (x ≤ piv)).length +
    ((xs.filter fun x => decide (piv < x)).filter fun x => decide (x ≤ ans)).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    by_cases h1 : x ≤ piv
    · have h2 : x ≤ ans := le_of_lt (lt_of_le_of_lt h1 hpa)
      have h3 : ¬ (piv < x) := not_lt.mpr h1
      simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega
    · have h3 : piv < x := lt_of_not_ge h1
      by_cases h2 : x ≤ ans
      · simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_cons, List.length_cons]
        omega
      · simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_cons]
        omega

private theorem bfprtSelectAux_spec :
    ∀ fuel (xs : List ℝ) (r : ℕ), xs.length ≤ fuel → r < xs.length →
      IsOrderStatistic xs r (bfprtSelectAux fuel xs r).val ∧
      (bfprtSelectAux fuel xs r).cost ≤ 500 * xs.length := by
  intro fuel
  induction fuel with
  | zero => intro xs r hle hr; omega
  | succ fuel ih =>
    intro xs r hle hr
    unfold bfprtSelectAux
    by_cases hsmall : xs.length ≤ 140
    · simp only [hsmall, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      obtain ⟨hp, hsort, hcost⟩ := insertionSortComp_spec xs
      set sc := (insertionSortComp xs).val
      have hlen : sc.length = xs.length := hp.length_eq
      have hr' : r < sc.length := by omega
      have hget : sc.getD r 0 = sc[r]'hr' := by
        simp [List.getD_eq_getElem?_getD, hr']
      rw [hget]
      refine ⟨isOrderStatistic_perm hp (isOrderStatistic_of_sorted hsort r hr'), ?_⟩
      nlinarith
    · simp only [hsmall, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val,
        Comp.emitN_cost, Comp.emit_val, Comp.emit_cost]
      have hp_gt : 140 < xs.length := Nat.lt_of_not_ge hsmall
      have hmc := mediansOfChunks_spec (chunks5 xs) (chunks5_mem_bounds xs)
      set meds := (mediansOfChunks (chunks5 xs)).val
      have hmeds_len : meds.length = (xs.length + 4) / 5 := by
        rw [hmc.1, chunks5_length]
      have hmeds_lt : meds.length < xs.length := by omega
      have hmeds_pos : 0 < meds.length := by omega
      have hih_piv := ih meds (meds.length / 2) (by omega) (by omega)
      set piv := (bfprtSelectAux fuel meds (meds.length / 2)).val
      have hpiv_mem : piv ∈ xs := by
        have := hmc.2.1 piv hih_piv.1.1
        rwa [chunks5_flatten xs] at this
      have hpart := partition3Comp_spec piv xs
      set lt := (partition3Comp piv xs).val.1
      set eq := (partition3Comp piv xs).val.2.1
      set gt := (partition3Comp piv xs).val.2.2
      have hlt_eq : lt = xs.filter (fun x => decide (x < piv)) := hpart.1
      have heq_eq : eq = xs.filter (fun x => decide (x = piv)) := hpart.2.1
      have hgt_eq : gt = xs.filter (fun x => decide (piv < x)) := hpart.2.2.1
      have hsum_len : lt.length + eq.length + gt.length = xs.length := by
        rw [hlt_eq, heq_eq, hgt_eq]; exact filter_trichotomy_sum xs piv
      have hle_eq : (xs.filter fun x => decide (x ≤ piv)).length = lt.length + eq.length := by
        rw [hlt_eq, heq_eq]; exact filter_le_eq_lt_add_eq xs piv
      have heq_pos : 0 < eq.length := by
        rw [heq_eq]
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hpiv_mem, by simp⟩)
      have hsizes := bfprt_partition_size_bounds xs piv hih_piv.1
      have hmeds_cost : (mediansOfChunks (chunks5 xs)).cost ≤ 61 * ((xs.length + 4) / 5) := by
        have := hmc.2.2.2.2; rw [chunks5_length] at this; exact this
      have hpart_cost := hpart.2.2.2
      by_cases hlt_r : r < lt.length
      · simp only [decide_eq_true hlt_r, ↓reduceIte]
        have hlt_lt : lt.length < xs.length := by omega
        have hih_rec := ih lt r (by omega) hlt_r
        set ans := (bfprtSelectAux fuel lt r).val
        have hans_mem_lt : ans ∈ lt := hih_rec.1.1
        have hans_lt_piv : ans < piv := by
          rw [hlt_eq, List.mem_filter] at hans_mem_lt
          exact of_decide_eq_true hans_mem_lt.2
        have hflt_lt : xs.filter (fun x => decide (x < ans)) = lt.filter (fun x => decide (x < ans)) := by
          rw [hlt_eq, List.filter_filter]; congr 1; funext x
          by_cases h1 : x < ans
          · simp [h1, h1.trans hans_lt_piv]
          · simp [h1]
        have hflt_le : xs.filter (fun x => decide (x ≤ ans)) = lt.filter (fun x => decide (x ≤ ans)) := by
          rw [hlt_eq, List.filter_filter]; congr 1; funext x
          by_cases h1 : x ≤ ans
          · simp [h1, lt_of_le_of_lt h1 hans_lt_piv]
          · simp [h1]
        refine ⟨⟨by rw [hlt_eq] at hans_mem_lt; exact (List.mem_filter.mp hans_mem_lt).1,
          by rw [hflt_lt]; exact hih_rec.1.2.1,
          by rw [hflt_le]; exact hih_rec.1.2.2⟩, ?_⟩
        have hsum_rec : meds.length + lt.length ≤ 9 * xs.length / 10 + 7 := by
          have := hsizes.2.2; rw [← hlt_eq] at this; exact le_trans (Nat.add_le_add_left (le_max_left _ _) _) this
        have h20 : meds.length + lt.length ≤ 19 * xs.length / 20 := by omega
        have hc1 := hih_piv.2; have hc2 := hih_rec.2
        omega
      · simp only [decide_eq_false hlt_r, Bool.false_eq_true, ↓reduceIte, Comp.bind_val',
          Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        by_cases heq_r : r < lt.length + eq.length
        · simp only [decide_eq_true heq_r, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
          refine ⟨⟨hpiv_mem, by rw [← hlt_eq]; omega, by rw [hle_eq]; omega⟩, ?_⟩
          have hc1 := hih_piv.2
          omega
        · simp only [decide_eq_false heq_r, Bool.false_eq_true, ↓reduceIte]
          have hgt_lt : gt.length < xs.length := by omega
          have hr_gt : r - lt.length - eq.length < gt.length := by omega
          have hih_rec := ih gt (r - lt.length - eq.length) (by omega) hr_gt
          set ans := (bfprtSelectAux fuel gt (r - lt.length - eq.length)).val
          have hans_mem_gt : ans ∈ gt := hih_rec.1.1
          have hpiv_lt_ans : piv < ans := by
            rw [hgt_eq, List.mem_filter] at hans_mem_gt
            exact of_decide_eq_true hans_mem_gt.2
          have hflt_lt : (xs.filter fun x => decide (x < ans)).length =
              lt.length + eq.length + (gt.filter fun x => decide (x < ans)).length := by
            rw [← hle_eq, hgt_eq]; exact filter_lt_gt_split xs hpiv_lt_ans
          have hflt_le : (xs.filter fun x => decide (x ≤ ans)).length =
              lt.length + eq.length + (gt.filter fun x => decide (x ≤ ans)).length := by
            rw [← hle_eq, hgt_eq]; exact filter_le_gt_split xs hpiv_lt_ans
          refine ⟨⟨by rw [hgt_eq] at hans_mem_gt; exact (List.mem_filter.mp hans_mem_gt).1,
            by rw [hflt_lt]; have := hih_rec.1.2.1; omega,
            by rw [hflt_le]; have := hih_rec.1.2.2; omega⟩, ?_⟩
          have hsum_rec : meds.length + gt.length ≤ 9 * xs.length / 10 + 7 := by
            have := hsizes.2.2; rw [← hgt_eq] at this; exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) this
          have h20 : meds.length + gt.length ≤ 19 * xs.length / 20 := by omega
          have hc1 := hih_piv.2; have hc2 := hih_rec.2
          omega

/-- **BFPRT Selection Correctness (Lemma 3.1)**: returns the exact rank-`r` order statistic. -/
theorem bfprtSelect_correct (xs : List ℝ) (r : ℕ) (hr : r < xs.length) :
    IsOrderStatistic xs r (bfprtSelect xs r hr).val :=
  (bfprtSelectAux_spec xs.length xs r (le_refl _) hr).1

/-- **BFPRT Selection Linear Cost Bound (Lemma 3.1)**: `O(p)` comparisons and word ops. -/
theorem bfprtSelect_cost_le (xs : List ℝ) (r : ℕ) (hr : r < xs.length) :
    (bfprtSelect xs r hr).cost ≤ 500 * xs.length :=
  (bfprtSelectAux_spec xs.length xs r (le_refl _) hr).2

/-- Convenience wrapper for BFPRT selection on an array `a : Fin p → ℝ`. -/
noncomputable def bfprtSelectFin {p : ℕ} (a : Fin p → ℝ) (r : Fin p) : Comp ℝ :=
  bfprtSelect (List.ofFn a) r.1 (by simp)

theorem bfprtSelectFin_correct {p : ℕ} (a : Fin p → ℝ) (r : Fin p) :
    IsOrderStatistic (List.ofFn a) r.1 (bfprtSelectFin a r).val :=
  bfprtSelect_correct (List.ofFn a) r.1 (by simp)

theorem bfprtSelectFin_cost_le {p : ℕ} (a : Fin p → ℝ) (r : Fin p) :
    (bfprtSelectFin a r).cost ≤ 500 * p := by
  simpa [bfprtSelectFin] using bfprtSelect_cost_le (List.ofFn a) r.1 (by simp)

end BFPRT

/-! ## Part 5: Indexed Binary Min-Heap and Dijkstra's Search (Lemma 3.2) -/

section BinaryHeap

open Classical

/-- An indexed binary min-heap on at most `k` items (`Fin k`) with real keys,
storing array entries `(vert i, key i)` for `i < size` together with each
vertex's array address `pos v`. -/
structure BinaryMinHeap (k : ℕ) where
  size : ℕ
  vert : ℕ → Option (Fin k)
  key : ℕ → ℝ
  pos : Fin k → Option ℕ

/-- Empty binary min-heap on `k` items. -/
def heapEmpty (k : ℕ) : BinaryMinHeap k :=
  ⟨0, fun _ => none, fun _ => 0, fun _ => none⟩

/-- Structural bijection invariant (without heap-order) of an indexed binary heap. -/
structure HeapBij {k : ℕ} (h : BinaryMinHeap k) : Prop where
  size_le : h.size ≤ k
  vert_some : ∀ i, i < h.size → ∃ v, h.vert i = some v
  vert_pos : ∀ i, i < h.size → ∀ v, h.vert i = some v → h.pos v = some i
  pos_vert : ∀ v i, h.pos v = some i → i < h.size ∧ h.vert i = some v

/-- Full binary min-heap invariant: bijection plus heap order. -/
structure HeapInv {k : ℕ} (h : BinaryMinHeap k) : Prop extends HeapBij h where
  heap_order : ∀ i, i < h.size → 0 < i → h.key ((i - 1) / 2) ≤ h.key i

theorem heapEmpty_inv (k : ℕ) : HeapInv (heapEmpty k) :=
  ⟨⟨Nat.zero_le k, fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ _ hp => by simp [heapEmpty] at hp⟩,
   fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- The root (`index 0`) holds a minimum key among all entries in the heap. -/
theorem HeapInv.min_at_root {k : ℕ} {h : BinaryMinHeap k} (hh : HeapInv h) :
    ∀ i, i < h.size → h.key 0 ≤ h.key i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0; exact le_refl _
    · have hpos : 0 < i := Nat.pos_of_ne_zero h0
      have hplt : (i - 1) / 2 < i := by omega
      exact (ih ((i - 1) / 2) hplt (by omega)).trans (hh.heap_order i hi hpos)

/-- Logarithm bound `Nat.log 2 (k + 1) ≤ Real.logb 2 (k + 1)`. -/
theorem natLog_le_realLogb (k : ℕ) :
    (Nat.log 2 (k + 1) : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 (k + 1)) ≤ (k : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  calc
    (Nat.log 2 (k + 1) : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 (k + 1))) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ Real.logb 2 ((k : ℝ) + 1) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow

/-- Pure swap of array indices `i` and `j` (recording moved vertices' array addresses). -/
def heapSwapVal {k : ℕ} (h : BinaryMinHeap k) (i j : ℕ) : BinaryMinHeap k :=
  if i = j then h
  else
    let vi := h.vert i
    let vj := h.vert j
    let pos1 := match vi with | some v => Function.update h.pos v (some j) | none => h.pos
    let pos2 := match vj with | some v => Function.update pos1 v (some i) | none => pos1
    { size := h.size
      vert := Function.update (Function.update h.vert i vj) j vi
      key := Function.update (Function.update h.key i (h.key j)) j (h.key i)
      pos := pos2 }

/-- Swap two entries in `Comp`, costing `6` elementary operations. -/
def heapSwap {k : ℕ} (h : BinaryMinHeap k) (i j : ℕ) : Comp (BinaryMinHeap k) :=
  Comp.emitN .arrayWrite 6 (heapSwapVal h i j)

private theorem heapSwapVal_key {k : ℕ} (h : BinaryMinHeap k) (i j x : ℕ) :
    (heapSwapVal h i j).key x = if x = j then h.key i else if x = i then h.key j else h.key x := by
  unfold heapSwapVal
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; split_ifs with h1 <;> simp [h1]
  · simp only [hij, ↓reduceIte]
    by_cases hxj : x = j
    · subst hxj; simp
    · by_cases hxi : x = i
      · subst hxi; simp [hxj]
      · simp [hxj, hxi]

private theorem heapSwapVal_bij {k : ℕ} {h : BinaryMinHeap k} (hb : HeapBij h)
    {i j : ℕ} (hi : i < h.size) (hj : j < h.size) :
    HeapBij (heapSwapVal h i j) ∧
    (∀ v, ((heapSwapVal h i j).pos v).isSome ↔ (h.pos v).isSome) ∧
    (∀ v a, (heapSwapVal h i j).pos v = some a →
      ∃ b, h.pos v = some b ∧ (heapSwapVal h i j).key a = h.key b) := by
  by_cases hij : i = j
  · subst hij
    simp only [heapSwapVal, ↓reduceIte]
    exact ⟨hb, fun _ => trivial, fun v a ha => ⟨a, ha, rfl⟩⟩
  · obtain ⟨vi, hvi⟩ := hb.vert_some i hi
    obtain ⟨vj, hvj⟩ := hb.vert_some j hj
    have hvi_pos : h.pos vi = some i := hb.vert_pos i hi vi hvi
    have hvj_pos : h.pos vj = some j := hb.vert_pos j hj vj hvj
    have hne_v : vi ≠ vj := by
      intro heq; rw [heq] at hvi_pos
      have : j = i := Option.some.inj (hvj_pos.symm.trans hvi_pos)
      exact hij this.symm
    set h' := heapSwapVal h i j
    have hsize : h'.size = h.size := by simp [h', heapSwapVal, hij]
    have hvert : ∀ x, h'.vert x = if x = j then some vi else if x = i then some vj else h.vert x := by
      intro x
      simp only [h', heapSwapVal, hij, ↓reduceIte, hvi, hvj]
      by_cases hxj : x = j
      · subst hxj; simp
      · by_cases hxi : x = i
        · subst hxi; simp [hxj]
        · simp [hxj, hxi]
    have hpos : ∀ v, h'.pos v = if v = vj then some i else if v = vi then some j else h.pos v := by
      intro v
      simp only [h', heapSwapVal, hij, ↓reduceIte, hvi, hvj]
      by_cases hv1 : v = vj
      · subst hv1; simp
      · by_cases hv2 : v = vi
        · subst hv2; simp [hv1]
        · simp [hv1, hv2]
    have hbij' : HeapBij h' := by
      refine ⟨by rw [hsize]; exact hb.size_le, ?_, ?_, ?_⟩
      · intro x hx; rw [hsize] at hx; rw [hvert x]
        split_ifs
        · exact ⟨vi, rfl⟩
        · exact ⟨vj, rfl⟩
        · exact hb.vert_some x hx
      · intro x hx v hvx
        rw [hsize] at hx; rw [hvert x] at hvx; rw [hpos v]
        split_ifs at hvx with hxj hxi
        · cases hvx; simp [hne_v, hxj]
        · cases hvx; simp [hxi]
        · have hv_ne_vj : v ≠ vj := by
            intro h; rw [h] at hvx
            have := Option.some.inj ((hb.vert_pos x hx vj hvx).symm.trans hvj_pos)
            exact hxj this
          have hv_ne_vi : v ≠ vi := by
            intro h; rw [h] at hvx
            have := Option.some.inj ((hb.vert_pos x hx vi hvx).symm.trans hvi_pos)
            exact hxi this
          simp [hv_ne_vj, hv_ne_vi, hb.vert_pos x hx v hvx]
      · intro v x hvx
        rw [hpos v] at hvx; rw [hsize, hvert x]
        split_ifs at hvx with hv1 hv2
        · cases hvx; subst hv1; exact ⟨hi, by simp [hij]⟩
        · cases hvx; subst hv2; exact ⟨hj, by simp⟩
        · obtain ⟨hx, hv⟩ := hb.pos_vert v x hvx
          have hxj : x ≠ j := by
            intro h; subst h; rw [hvj] at hv; exact hv1 (Option.some.inj hv.symm)
          have hxi : x ≠ i := by
            intro h; subst h; rw [hvi] at hv; exact hv2 (Option.some.inj hv.symm)
          exact ⟨hx, by simp [hxj, hxi, hv]⟩
    refine ⟨hbij', fun v => ?_, fun v a ha => ?_⟩
    · rw [hpos v]
      split_ifs with hv1 hv2
      · subst hv1; simp [hvj_pos]
      · subst hv2; simp [hvi_pos]
      · exact Iff.rfl
    · rw [hpos v] at ha
      split_ifs at ha with hv1 hv2
      · cases ha; subst hv1
        refine ⟨j, hvj_pos, ?_⟩
        rw [heapSwapVal_key]; simp [hij]
      · cases ha; subst hv2
        refine ⟨i, hvi_pos, ?_⟩
        rw [heapSwapVal_key]; simp
      · refine ⟨a, ha, ?_⟩
        obtain ⟨_, hv⟩ := hb.pos_vert v a ha
        have haj : a ≠ j := by intro h; subst h; rw [hvj] at hv; exact hv1 (Option.some.inj hv.symm)
        have hai : a ≠ i := by intro h; subst h; rw [hvi] at hv; exact hv2 (Option.some.inj hv.symm)
        rw [heapSwapVal_key]; simp [haj, hai]

/-- Heap order violated only possibly at the single upward edge `(parent idx, idx)`. -/
private def HeapOrderExceptUp {k : ℕ} (h : BinaryMinHeap k) (idx : ℕ) : Prop :=
  (∀ j, j < h.size → 0 < j → j ≠ idx → h.key ((j - 1) / 2) ≤ h.key j) ∧
  (∀ c, c < h.size → 0 < idx → (c - 1) / 2 = idx → h.key ((idx - 1) / 2) ≤ h.key c)

/-- Heap order violated only possibly at downward edges from `idx` to its children. -/
private def HeapOrderExceptDown {k : ℕ} (h : BinaryMinHeap k) (idx : ℕ) : Prop :=
  (∀ j, j < h.size → 0 < j → (j - 1) / 2 ≠ idx → h.key ((j - 1) / 2) ≤ h.key j) ∧
  (∀ c, c < h.size → 0 < idx → (c - 1) / 2 = idx → h.key ((idx - 1) / 2) ≤ h.key c)

/-- Sift up from index `i` with explicit fuel `Nat.log 2 (k + 1) + 1`. -/
noncomputable def heapSiftUp {k : ℕ} : ℕ → BinaryMinHeap k → ℕ → Comp (BinaryMinHeap k)
  | 0, h, _ => Comp.pure h
  | fuel + 1, h, i =>
    if i = 0 then Comp.pure h
    else
      let p := (i - 1) / 2
      Comp.bind (Comp.realLt (h.key i) (h.key p)) fun lt =>
        if lt then
          Comp.bind (heapSwap h i p) fun h' =>
            heapSiftUp fuel h' p
        else Comp.pure h

private theorem log_parent_succ {i : ℕ} (hi : 0 < i) :
    Nat.log 2 ((i - 1) / 2 + 1) + 1 = Nat.log 2 (i + 1) := by
  have heq : (i - 1) / 2 + 1 = (i + 1) / 2 := by omega
  rw [heq]
  have hge : 2 ≤ i + 1 := by omega
  rw [Nat.log_of_one_lt_of_le (by norm_num) hge]

private theorem heapSiftUp_spec {k : ℕ} :
    ∀ fuel (h : BinaryMinHeap k) (i : ℕ),
      HeapBij h → i < h.size → HeapOrderExceptUp h i →
      Nat.log 2 (i + 1) ≤ fuel →
      let h' := (heapSiftUp fuel h i).val
      HeapInv h' ∧
      h'.size = h.size ∧
      (∀ v, (h'.pos v).isSome ↔ (h.pos v).isSome) ∧
      (∀ v a, h'.pos v = some a → ∃ b, h.pos v = some b ∧ h'.key a = h.key b) ∧
      (heapSiftUp fuel h i).cost ≤ 7 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro h i hb hi hord hlog
    have hi0 : i = 0 := by
      by_contra hne
      have hge2 : 2 ≤ i + 1 := by omega
      have hpos : 1 ≤ Nat.log 2 (i + 1) := Nat.log_pos (by norm_num) hge2
      omega
    subst hi0
    simp only [heapSiftUp, Comp.pure_val, Comp.pure_cost]
    refine ⟨⟨hb, fun j hj hj0 => hord.1 j hj hj0 (Nat.ne_of_gt hj0)⟩, trivial,
      fun _ => trivial, fun _ a ha => ⟨a, ha, rfl⟩, by omega⟩
  | succ fuel ih =>
    intro h i hb hi hord hlog
    unfold heapSiftUp
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Comp.pure_val, Comp.pure_cost]
      refine ⟨⟨hb, fun j hj hj0 => hord.1 j hj hj0 (Nat.ne_of_gt hj0)⟩, trivial,
        fun _ => trivial, fun _ a ha => ⟨a, ha, rfl⟩, by omega⟩
    · simp only [hi0, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.realLt, Comp.emit_val,
        Comp.emit_cost]
      have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      set p := (i - 1) / 2
      have hp_lt_i : p < i := by omega
      have hp_lt_sz : p < h.size := lt_trans hp_lt_i hi
      by_cases hlt : h.key i < h.key p
      · simp only [decide_eq_true hlt, ↓reduceIte, heapSwap, Comp.bind_val', Comp.bind_cost',
          Comp.emitN_val, Comp.emitN_cost]
        have ⟨hb1, hpos_iff1, hkey_eq1⟩ := heapSwapVal_bij hb hi hp_lt_sz
        set h1 := heapSwapVal h i p
        have hsz1 : h1.size = h.size := by simp [h1, heapSwapVal, ne_of_gt hp_lt_i]
        have hord1 : HeapOrderExceptUp h1 p := by
          constructor
          · intro j hj hj0 hjp
            rw [hsz1] at hj
            set pj := (j - 1) / 2
            have hpj_lt : pj < h.size := by omega
            rw [heapSwapVal_key, heapSwapVal_key]
            by_cases hji : j = i
            · have hpj_eq : pj = p := by dsimp [pj, p]; rw [hji]
              rw [hpj_eq, hji]
              simp only [↓reduceIte, ne_of_gt hp_lt_i]
              exact le_of_lt hlt
            · by_cases hpj_p : pj = p
              · -- `j` is the other child of `p` (since `j ≠ i`, `j ≠ p`)
                have hji' : j ≠ i := hji
                rw [hpj_p]
                simp only [↓reduceIte, hjp, hji']
                exact (le_of_lt hlt).trans (by rw [← hpj_p]; exact hord.1 j hj hj0 hji)
              · by_cases hpj_i : pj = i
                · -- `j` is a child of `i`
                  have hjp' : j ≠ p := hjp
                  rw [hpj_i]
                  simp only [ne_of_gt hp_lt_i, ↓reduceIte, hjp', hji]
                  exact hord.2 j hj hipos hpj_i
                · -- neither `j` nor `pj` is `i` or `p`
                  simp only [hjp, hji, hpj_p, hpj_i, ↓reduceIte]
                  exact hord.1 j hj hj0 hji
          · intro c hc hp0 hcp
            rw [hsz1] at hc
            set gp := (p - 1) / 2
            have hgp_lt_p : gp < p := by omega
            have hgp_ne_p : gp ≠ p := ne_of_lt hgp_lt_p
            have hgp_ne_i : gp ≠ i := ne_of_lt (lt_trans hgp_lt_p hp_lt_i)
            have hc_ne_p : c ≠ p := by omega
            rw [heapSwapVal_key, heapSwapVal_key]
            simp only [hgp_ne_p, hgp_ne_i, hc_ne_p, ↓reduceIte]
            by_cases hci : c = i
            · simp only [hci, ↓reduceIte]
              exact hord.1 p hp_lt_sz hp0 (ne_of_lt hp_lt_i)
            · simp only [hci, ↓reduceIte]
              exact (hord.1 p hp_lt_sz hp0 (ne_of_lt hp_lt_i)).trans
                (by rw [← hcp]; exact hord.1 c hc (by omega) hci)
        have hlog_p : Nat.log 2 (p + 1) ≤ fuel := by
          have : Nat.log 2 (p + 1) + 1 = Nat.log 2 (i + 1) := log_parent_succ hipos
          omega
        have hih := ih h1 p hb1 (by omega) hord1 hlog_p
        refine ⟨hih.1, hih.2.1.trans hsz1,
          fun v => (hih.2.2.1 v).trans (hpos_iff1 v),
          fun v a ha => by
            obtain ⟨b, hb', hkb⟩ := hih.2.2.2.1 v a ha
            obtain ⟨c, hc', hkc⟩ := hkey_eq1 v b hb'
            exact ⟨c, hc', hkb.trans hkc⟩,
          by have := hih.2.2.2.2; omega⟩
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
        have hle : h.key p ≤ h.key i := le_of_not_gt hlt
        refine ⟨⟨hb, fun j hj hj0 => ?_⟩, trivial, fun _ => trivial, fun _ a ha => ⟨a, ha, rfl⟩, by omega⟩
        by_cases hji : j = i
        · subst hji; exact hle
        · exact hord.1 j hj hj0 hji

/-- Select the child of `i` with smaller key (requires `2 * i + 1 < h.size`). -/
private noncomputable def heapBestChild {k : ℕ} (h : BinaryMinHeap k) (i : ℕ) : Comp ℕ :=
  let l := 2 * i + 1
  let r := 2 * i + 2
  if r < h.size then
    Comp.bind (Comp.realLt (h.key r) (h.key l)) fun rlt =>
      Comp.pure (if rlt then r else l)
  else Comp.pure l

private theorem heapBestChild_spec {k : ℕ} (h : BinaryMinHeap k) {i : ℕ} (hl : 2 * i + 1 < h.size) :
    let best := (heapBestChild h i).val
    (best = 2 * i + 1 ∨ (2 * i + 2 < h.size ∧ best = 2 * i + 2)) ∧
    best < h.size ∧ (best - 1) / 2 = i ∧
    h.key best ≤ h.key (2 * i + 1) ∧
    (2 * i + 2 < h.size → h.key best ≤ h.key (2 * i + 2)) ∧
    (heapBestChild h i).cost ≤ 1 := by
  unfold heapBestChild
  dsimp only
  split_ifs with hr
  · simp only [Comp.bind_val', Comp.bind_cost', Comp.realLt_cost, Comp.pure_val, Comp.pure_cost]
    by_cases hrl : h.key (2 * i + 2) < h.key (2 * i + 1)
    · have hcmp : (Comp.realLt (h.key (2 * i + 2)) (h.key (2 * i + 1))).val = true := by
        simp [Comp.realLt, hrl]
      simp only [hcmp, ↓reduceIte]
      exact ⟨Or.inr ⟨hr, trivial⟩, hr, by omega, le_of_lt hrl, fun _ => le_refl _, by omega⟩
    · have hcmp : (Comp.realLt (h.key (2 * i + 2)) (h.key (2 * i + 1))).val = false := by
        simp [Comp.realLt, hrl]
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Or.inl trivial, hl, by omega, le_refl _, fun _ => le_of_not_gt hrl, by omega⟩
  · simp only [Comp.pure_val, Comp.pure_cost]
    exact ⟨Or.inl trivial, hl, by omega, le_refl _, fun h => absurd h hr, by omega⟩

/-- Sift down from index `i` with explicit fuel `Nat.log 2 (k + 1) + 1`. -/
noncomputable def heapSiftDown {k : ℕ} : ℕ → BinaryMinHeap k → ℕ → Comp (BinaryMinHeap k)
  | 0, h, _ => Comp.pure h
  | fuel + 1, h, i =>
    let l := 2 * i + 1
    if l < h.size then
      Comp.bind (heapBestChild h i) fun best =>
        Comp.bind (Comp.realLt (h.key best) (h.key i)) fun lt =>
          if lt then
            Comp.bind (heapSwap h i best) fun h' =>
              heapSiftDown fuel h' best
          else Comp.pure h
    else Comp.pure h

private theorem log_child_ge {i c : ℕ} (hc : 2 * i + 1 ≤ c) :
    Nat.log 2 (i + 1) + 1 ≤ Nat.log 2 (c + 1) := by
  have h1 : 2 * (i + 1) ≤ c + 1 := by omega
  have h2 : Nat.log 2 (2 * (i + 1)) ≤ Nat.log 2 (c + 1) := Nat.log_mono_right h1
  have h3 : Nat.log 2 (i + 1) + 1 = Nat.log 2 (2 * (i + 1)) := by
    rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
  omega

private theorem heapSiftDown_spec {k : ℕ} :
    ∀ fuel (h : BinaryMinHeap k) (i : ℕ),
      HeapBij h → i < h.size → HeapOrderExceptDown h i →
      Nat.log 2 (h.size + 1) ≤ Nat.log 2 (i + 1) + fuel →
      let h' := (heapSiftDown fuel h i).val
      HeapInv h' ∧
      h'.size = h.size ∧
      (∀ v, (h'.pos v).isSome ↔ (h.pos v).isSome) ∧
      (∀ v a, h'.pos v = some a → ∃ b, h.pos v = some b ∧ h'.key a = h.key b) ∧
      (heapSiftDown fuel h i).cost ≤ 8 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro h i hb hi hord hlog
    have hno_child : ¬ (2 * i + 1 < h.size) := by
      intro hl
      have h1 := log_child_ge (i := i) (c := 2 * i + 1) (le_refl _)
      have h2 : Nat.log 2 (2 * i + 1 + 1) ≤ Nat.log 2 (h.size + 1) := Nat.log_mono_right (by omega)
      omega
    simp only [heapSiftDown, Comp.pure_val, Comp.pure_cost]
    refine ⟨⟨hb, fun j hj hj0 => ?_⟩, trivial, fun _ => trivial, fun _ a ha => ⟨a, ha, rfl⟩, by omega⟩
    have hne : (j - 1) / 2 ≠ i := by omega
    exact hord.1 j hj hj0 hne
  | succ fuel ih =>
    intro h i hb hi hord hlog
    unfold heapSiftDown
    set l := 2 * i + 1
    set r := 2 * i + 2
    by_cases hl : l < h.size
    · simp only [hl, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.realLt, Comp.emit_val,
        Comp.emit_cost]
      have hbest_sp := heapBestChild_spec h hl
      set best := (heapBestChild h i).val
      have hbest_cost : (heapBestChild h i).cost ≤ 1 := hbest_sp.2.2.2.2.2
      have hbest_ge : 2 * i + 1 ≤ best := by rcases hbest_sp.1 with h1 | ⟨_, h2⟩ <;> omega
      have hbest_ne_i : best ≠ i := by omega
      have hbest_parent : (best - 1) / 2 = i := hbest_sp.2.2.1
      by_cases hlt : h.key best < h.key i
      · simp only [decide_eq_true hlt, ↓reduceIte, heapSwap, Comp.bind_val', Comp.bind_cost',
          Comp.emitN_val, Comp.emitN_cost]
        have ⟨hb1, hpos_iff1, hkey_eq1⟩ := heapSwapVal_bij hb hi hbest_sp.2.1
        set h1 := heapSwapVal h i best
        have hsz1 : h1.size = h.size := by simp [h1, heapSwapVal, hbest_ne_i.symm]
        have hord1 : HeapOrderExceptDown h1 best := by
          constructor
          · intro j hj hj0 hjpb
            rw [hsz1] at hj
            set pj := (j - 1) / 2
            rw [heapSwapVal_key, heapSwapVal_key]
            by_cases hji : j = i
            · have hpj_eq : pj = (i - 1) / 2 := by dsimp [pj]; rw [hji]
              have hi0 : 0 < i := by omega
              have hpj_ne_b : pj ≠ best := by omega
              have hpj_ne_i : pj ≠ i := by omega
              rw [hji]
              simp only [hpj_ne_b, hpj_ne_i, hbest_ne_i.symm, ↓reduceIte]
              rw [hpj_eq]
              exact hord.2 best hbest_sp.2.1 hi0 hbest_parent
            · by_cases hjb : j = best
              · have hpj_eq : pj = i := by dsimp [pj]; rw [hjb]; exact hbest_parent
                rw [hpj_eq, hjb]
                simp only [hbest_ne_i.symm, ↓reduceIte]
                exact le_of_lt hlt
              · by_cases hpj_i : pj = i
                · rw [hpj_i]
                  simp only [hbest_ne_i.symm, hjb, hji, ↓reduceIte]
                  have hj_lr : j = l ∨ j = r := by omega
                  rcases hj_lr with rfl | rfl
                  · exact hbest_sp.2.2.2.1
                  · exact hbest_sp.2.2.2.2.1 hj
                · simp only [hjpb, hpj_i, hjb, hji, ↓reduceIte]
                  exact hord.1 j hj hj0 hpj_i
          · intro c hc _ hcb
            rw [hsz1] at hc
            have hcb_ne_b : c ≠ best := by omega
            have hcb_ne_i : c ≠ i := by omega
            rw [hbest_parent, heapSwapVal_key, heapSwapVal_key]
            simp only [hbest_ne_i.symm, hcb_ne_b, hcb_ne_i, ↓reduceIte]
            rw [← hcb]
            exact hord.1 c hc (by omega) (by omega)
        have hlog_b : Nat.log 2 (h1.size + 1) ≤ Nat.log 2 (best + 1) + fuel := by
          rw [hsz1]
          have := log_child_ge hbest_ge
          omega
        have hih := ih h1 best hb1 (by omega) hord1 hlog_b
        refine ⟨hih.1, hih.2.1.trans hsz1,
          fun v => (hih.2.2.1 v).trans (hpos_iff1 v),
          fun v a ha => by
            obtain ⟨b, hb', hkb⟩ := hih.2.2.2.1 v a ha
            obtain ⟨c, hc', hkc⟩ := hkey_eq1 v b hb'
            exact ⟨c, hc', hkb.trans hkc⟩,
          by have := hih.2.2.2.2; omega⟩
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
        have hle_b : h.key i ≤ h.key best := le_of_not_gt hlt
        refine ⟨⟨hb, fun j hj hj0 => ?_⟩, trivial, fun _ => trivial, fun _ a ha => ⟨a, ha, rfl⟩, by omega⟩
        by_cases hpi : (j - 1) / 2 = i
        · rw [hpi]
          have hj_lr : j = l ∨ j = r := by omega
          rcases hj_lr with rfl | rfl
          · exact hle_b.trans hbest_sp.2.2.2.1
          · exact hle_b.trans (hbest_sp.2.2.2.2.1 hj)
        · exact hord.1 j hj hj0 hpi
    · simp only [hl, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
      refine ⟨⟨hb, fun j hj hj0 => ?_⟩, trivial, fun _ => trivial, fun _ a ha => ⟨a, ha, rfl⟩, by omega⟩
      have hne : (j - 1) / 2 ≠ i := by omega
      exact hord.1 j hj hj0 hne

/-- Insert vertex `v` (not currently in the heap) with key `x` in `O(1 + log(k + 1))` ops. -/
noncomputable def heapInsert {k : ℕ} (h : BinaryMinHeap k) (v : Fin k) (x : ℝ) :
    Comp (BinaryMinHeap k) :=
  Comp.bind (Comp.emitN .arrayWrite 4
    ({ size := h.size + 1
       vert := Function.update h.vert h.size (some v)
       key := Function.update h.key h.size x
       pos := Function.update h.pos v (some h.size) } : BinaryMinHeap k)) fun h1 =>
    heapSiftUp (Nat.log 2 (k + 1) + 1) h1 h.size

/-- Decrease the key of vertex `v` (currently in the heap) to `x` in `O(1 + log(k + 1))` ops. -/
noncomputable def heapDecreaseKey {k : ℕ} (h : BinaryMinHeap k) (v : Fin k) (x : ℝ) :
    Comp (BinaryMinHeap k) :=
  Comp.bind (Comp.emit .arrayRead (h.pos v)) fun pi =>
    match pi with
    | none => Comp.pure h
    | some i =>
      Comp.bind (Comp.emit .arrayWrite { h with key := Function.update h.key i x }) fun h1 =>
        heapSiftUp (Nat.log 2 (k + 1) + 1) h1 i

/-- Extract the minimum-key entry from the heap in `O(1 + log(k + 1))` ops. -/
noncomputable def heapExtractMin {k : ℕ} (h : BinaryMinHeap k) :
    Comp (Option (Fin k × ℝ) × BinaryMinHeap k) :=
  Comp.bind (Comp.emit .wordCmp (decide (h.size = 0))) fun isEmpty =>
    if isEmpty then Comp.pure (none, h)
    else
      Comp.bind (Comp.emitN .arrayRead 2 (h.vert 0, h.key 0)) fun top =>
        match top.1 with
        | none => Comp.pure (none, h)
        | some v0 =>
          if h.size = 1 then
            Comp.emitN .arrayWrite 3
              (some (v0, top.2),
               { size := 0
                 vert := fun _ => none
                 key := fun _ => 0
                 pos := Function.update h.pos v0 none })
          else
            let last := h.size - 1
            let vlast := h.vert last
            let klast := h.key last
            let pos1 := Function.update h.pos v0 none
            let pos2 := match vlast with | some vl => Function.update pos1 vl (some 0) | none => pos1
            Comp.bind (Comp.emitN .arrayWrite 6
              ({ size := last
                 vert := Function.update h.vert 0 vlast
                 key := Function.update h.key 0 klast
                 pos := pos2 } : BinaryMinHeap k)) fun h1 =>
              Comp.bind (heapSiftDown (Nat.log 2 (k + 1) + 1) h1 0) fun h2 =>
                Comp.pure (some (v0, top.2), h2)

/-- **Heap Insert Spec (Lemma 3.2)**: preserves `HeapInv`, inserts `(v, x)`, and costs
`O(1 + log(k + 1))` ops. -/
theorem heapInsert_spec {k : ℕ} {h : BinaryMinHeap k} (hh : HeapInv h)
    {v : Fin k} (hv : h.pos v = none) (x : ℝ) :
    let h' := (heapInsert h v x).val
    HeapInv h' ∧
    h'.size = h.size + 1 ∧
    (∀ u, (h'.pos u).isSome ↔ u = v ∨ (h.pos u).isSome) ∧
    (∀ u i, h'.pos u = some i →
      (u = v ∧ h'.key i = x) ∨ (u ≠ v ∧ ∃ j, h.pos u = some j ∧ h'.key i = h.key j)) ∧
    (heapInsert h v x).cost ≤ 7 * (Nat.log 2 (k + 1) + 1) + 4 := by
  have hsz_lt : h.size < k := by
    -- `h.size` vertices are in the heap (injectively via `vert`), and `v` is not among them!
    let S : Finset (Fin k) := Finset.univ.filter fun u => (h.pos u).isSome
    have hv_not : v ∉ S := by simp [S, hv]
    have hS_lt : S.card < k := by
      have h1 : S.card < (Finset.univ : Finset (Fin k)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => hv_not (by rw [heq]; exact Finset.mem_univ v))
      simpa using h1
    have hS_eq : S.card = h.size := by
      have hbij : Finset.card (Finset.range h.size) = S.card := by
        refine Finset.card_bij (fun i hi => (hh.vert_some i (Finset.mem_range.mp hi)).choose) ?_ ?_ ?_
        · intro i hi
          have hvi := (hh.vert_some i (Finset.mem_range.mp hi)).choose_spec
          have hp := hh.vert_pos i (Finset.mem_range.mp hi) _ hvi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩
        · intro i1 hi1 i2 hi2 heq
          have h1 := hh.vert_pos i1 (Finset.mem_range.mp hi1) _ (hh.vert_some i1 (Finset.mem_range.mp hi1)).choose_spec
          have h2 := hh.vert_pos i2 (Finset.mem_range.mp hi2) _ (hh.vert_some i2 (Finset.mem_range.mp hi2)).choose_spec
          rw [heq] at h1
          exact Option.some.inj (h1.symm.trans h2)
        · intro u hu
          have hsome := (Finset.mem_filter.mp hu).2
          obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
          obtain ⟨hlt, hvu⟩ := hh.pos_vert u i hi
          refine ⟨i, Finset.mem_range.mpr hlt, ?_⟩
          have hch := (hh.vert_some i hlt).choose_spec
          exact Option.some.inj (hch.symm.trans hvu)
      simpa using hbij.symm
    omega
  set h1 : BinaryMinHeap k :=
    { size := h.size + 1
      vert := Function.update h.vert h.size (some v)
      key := Function.update h.key h.size x
      pos := Function.update h.pos v (some h.size) }
  have hb1 : HeapBij h1 := by
    refine ⟨by simp [h1]; omega, ?_, ?_, ?_⟩
    · intro i hi
      by_cases his : i = h.size
      · subst his; exact ⟨v, by simp [h1]⟩
      · simp only [h1, Function.update_of_ne his]; exact hh.vert_some i (by simp [h1] at hi; omega)
    · intro i hi u hu
      by_cases his : i = h.size
      · subst his; simp [h1] at hu; subst hu; simp [h1]
      · simp only [h1, Function.update_of_ne his] at hu
        have hlt : i < h.size := by simp [h1] at hi; omega
        have huv : u ≠ v := by
          intro heq; rw [heq] at hu
          have := hh.vert_pos i hlt v hu; rw [hv] at this; simp at this
        simp [h1, Function.update_of_ne huv, hh.vert_pos i hlt u hu]
    · intro u i hu
      by_cases huv : u = v
      · subst huv; simp [h1] at hu; subst hu; exact ⟨by simp [h1], by simp [h1]⟩
      · simp only [h1, Function.update_of_ne huv] at hu
        obtain ⟨hlt, hvu⟩ := hh.pos_vert u i hu
        exact ⟨by simp [h1]; omega, by simp [h1, Function.update_of_ne (ne_of_lt hlt), hvu]⟩
  have hord1 : HeapOrderExceptUp h1 h.size := by
    refine ⟨fun j hj hj0 hjs => ?_, fun c hc _ hcp => by simp [h1] at hc; omega⟩
    have hjlt : j < h.size := by simp [h1] at hj; omega
    have hp_lt : (j - 1) / 2 < h.size := by omega
    simp only [h1, Function.update_of_ne (ne_of_lt hjlt), Function.update_of_ne (ne_of_lt hp_lt)]
    exact hh.heap_order j hjlt hj0
  have hlog : Nat.log 2 (h.size + 1) ≤ Nat.log 2 (k + 1) + 1 :=
    (Nat.log_mono_right (by omega)).trans (Nat.le_succ _)
  have hsift := heapSiftUp_spec (Nat.log 2 (k + 1) + 1) h1 h.size hb1 (by simp [h1]) hord1 hlog
  unfold heapInsert
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  refine ⟨hsift.1, hsift.2.1, fun u => ?_, fun u i hui => ?_,
    by change 4 + (heapSiftUp (Nat.log 2 (k + 1) + 1) h1 h.size).cost ≤ _; have := hsift.2.2.2.2; omega⟩
  · rw [hsift.2.2.1 u]
    by_cases huv : u = v
    · subst huv; simp [h1]
    · simp [h1, Function.update_of_ne huv, huv]
  · obtain ⟨b, hb', hkb⟩ := hsift.2.2.2.1 u i hui
    by_cases huv : u = v
    · subst huv
      left
      simp only [h1, Function.update_self, Option.some.injEq] at hb'
      subst hb'
      exact ⟨rfl, by rw [hkb]; simp [h1]⟩
    · right
      simp only [h1, Function.update_of_ne huv] at hb'
      obtain ⟨hlt, _⟩ := hh.pos_vert u b hb'
      refine ⟨huv, b, hb', ?_⟩
      rw [hkb]; simp [h1, Function.update_of_ne (ne_of_lt hlt)]

theorem heapInsert_cost_real {k : ℕ} {h : BinaryMinHeap k} (hh : HeapInv h)
    {v : Fin k} (hv : h.pos v = none) (x : ℝ) :
    ((heapInsert h v x).cost : ℝ) ≤ 11 * (1 + Real.logb 2 ((k : ℝ) + 1)) := by
  have hnat : ((heapInsert h v x).cost : ℝ) ≤ 7 * ((Nat.log 2 (k + 1) : ℝ) + 1) + 4 := by
    exact_mod_cast (heapInsert_spec hh hv x).2.2.2.2
  have hlog := natLog_le_realLogb k
  have hnn : (0 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
  linarith

/-- **Heap DecreaseKey Spec (Lemma 3.2)**: preserves `HeapInv`, lowers `v`'s key to `x`,
and costs `O(1 + log(k + 1))` ops. -/
theorem heapDecreaseKey_spec {k : ℕ} {h : BinaryMinHeap k} (hh : HeapInv h)
    {v : Fin k} {i0 : ℕ} (hv : h.pos v = some i0) {x : ℝ} (hle : x ≤ h.key i0) :
    let h' := (heapDecreaseKey h v x).val
    HeapInv h' ∧
    h'.size = h.size ∧
    (∀ u, (h'.pos u).isSome ↔ (h.pos u).isSome) ∧
    (∀ u i, h'.pos u = some i →
      (u = v ∧ h'.key i = x) ∨ (u ≠ v ∧ ∃ j, h.pos u = some j ∧ h'.key i = h.key j)) ∧
    (heapDecreaseKey h v x).cost ≤ 7 * (Nat.log 2 (k + 1) + 1) + 2 := by
  obtain ⟨hi0_lt, hvi0⟩ := hh.pos_vert v i0 hv
  set h1 : BinaryMinHeap k := { h with key := Function.update h.key i0 x }
  have hb1 : HeapBij h1 := ⟨hh.size_le, hh.vert_some, hh.vert_pos, hh.pos_vert⟩
  have hord1 : HeapOrderExceptUp h1 i0 := by
    constructor
    · intro j hj hj0 hji0
      by_cases hp : (j - 1) / 2 = i0
      · simp only [h1, hp, Function.update_self, Function.update_of_ne hji0]
        exact hle.trans (by rw [← hp]; exact hh.heap_order j hj hj0)
      · simp only [h1, Function.update_of_ne hp, Function.update_of_ne hji0]
        exact hh.heap_order j hj hj0
    · intro c hc hi0_pos hcp
      have hne_c : c ≠ i0 := by omega
      have hne_p : (i0 - 1) / 2 ≠ i0 := by omega
      simp only [h1, Function.update_of_ne hne_c, Function.update_of_ne hne_p]
      exact (hh.heap_order i0 hi0_lt hi0_pos).trans (by rw [← hcp]; exact hh.heap_order c hc (by omega))
  have hlog : Nat.log 2 (i0 + 1) ≤ Nat.log 2 (k + 1) + 1 := by
    have : i0 + 1 ≤ k + 1 := by have := hh.size_le; omega
    exact (Nat.log_mono_right this).trans (Nat.le_succ _)
  have hsift := heapSiftUp_spec (Nat.log 2 (k + 1) + 1) h1 i0 hb1 hi0_lt hord1 hlog
  unfold heapDecreaseKey
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, hv]
  refine ⟨hsift.1, hsift.2.1, hsift.2.2.1, fun u i hui => ?_,
    by change 1 + (1 + (heapSiftUp (Nat.log 2 (k + 1) + 1) h1 i0).cost) ≤ _; have := hsift.2.2.2.2; omega⟩
  obtain ⟨b, hb', hkb⟩ := hsift.2.2.2.1 u i hui
  by_cases huv : u = v
  · subst huv
    left
    have hbi0 : b = i0 := Option.some.inj (hb'.symm.trans hv)
    subst hbi0
    exact ⟨rfl, by rw [hkb]; simp [h1]⟩
  · right
    have hbi0 : b ≠ i0 := by
      intro heq; rw [heq] at hb'
      have := (hh.pos_vert u i0 hb').2
      rw [hvi0] at this; exact huv (Option.some.inj this.symm)
    exact ⟨huv, b, hb', by rw [hkb]; simp [h1, Function.update_of_ne hbi0]⟩

theorem heapDecreaseKey_cost_real {k : ℕ} {h : BinaryMinHeap k} (hh : HeapInv h)
    {v : Fin k} {i0 : ℕ} (hv : h.pos v = some i0) {x : ℝ} (hle : x ≤ h.key i0) :
    ((heapDecreaseKey h v x).cost : ℝ) ≤ 9 * (1 + Real.logb 2 ((k : ℝ) + 1)) := by
  have hnat : ((heapDecreaseKey h v x).cost : ℝ) ≤ 7 * ((Nat.log 2 (k + 1) : ℝ) + 1) + 2 := by
    exact_mod_cast (heapDecreaseKey_spec hh hv hle).2.2.2.2
  have hlog := natLog_le_realLogb k
  have hnn : (0 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
  linarith

/-- **Heap ExtractMin Spec (Lemma 3.2)**: extracts a minimum-key vertex when nonempty,
preserves `HeapInv`, and costs `O(1 + log(k + 1))` ops. -/
theorem heapExtractMin_spec {k : ℕ} {h : BinaryMinHeap k} (hh : HeapInv h) :
    let res := (heapExtractMin h).val
    HeapInv res.2 ∧
    (match res.1 with
     | none => h.size = 0 ∧ res.2 = h
     | some (v0, k0) =>
       0 < h.size ∧
       h.pos v0 = some 0 ∧
       h.key 0 = k0 ∧
       (∀ u i, h.pos u = some i → k0 ≤ h.key i) ∧
       res.2.size + 1 = h.size ∧
       res.2.pos v0 = none ∧
       (∀ u, u ≠ v0 → ((res.2.pos u).isSome ↔ (h.pos u).isSome)) ∧
       (∀ u i, res.2.pos u = some i → u ≠ v0 ∧ ∃ j, h.pos u = some j ∧ res.2.key i = h.key j)) ∧
    (heapExtractMin h).cost ≤ 8 * (Nat.log 2 (k + 1) + 1) + 9 := by
  unfold heapExtractMin
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
  by_cases hempty : h.size = 0
  · simp only [decide_eq_true hempty, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
    exact ⟨hh, ⟨hempty, trivial⟩, by omega⟩
  · have hpos_sz : 0 < h.size := Nat.pos_of_ne_zero hempty
    obtain ⟨v0, hv0⟩ := hh.vert_some 0 hpos_sz
    have hv0_pos : h.pos v0 = some 0 := hh.vert_pos 0 hpos_sz v0 hv0
    have hmin_all : ∀ u i, h.pos u = some i → h.key 0 ≤ h.key i := fun u i hi =>
      hh.min_at_root i (hh.pos_vert u i hi).1
    simp only [decide_eq_false hempty, Bool.false_eq_true, ↓reduceIte, Comp.bind_val',
      Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, hv0]
    split_ifs with h1
    · simp only [Comp.emitN_val, Comp.emitN_cost]
      set h' : BinaryMinHeap k :=
        { size := 0, vert := fun _ => none, key := fun _ => 0, pos := Function.update h.pos v0 none }
      have hinv' : HeapInv h' := by
        refine ⟨⟨Nat.zero_le k, fun _ hi => absurd hi (Nat.not_lt_zero _),
          fun _ hi => absurd hi (Nat.not_lt_zero _), fun u i hu => ?_⟩,
          fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
        by_cases huv : u = v0
        · subst huv; simp [h'] at hu
        · simp only [h', Function.update_of_ne huv] at hu
          obtain ⟨hlt, hvu⟩ := hh.pos_vert u i hu
          have hi0 : i = 0 := by omega
          subst hi0; rw [hv0] at hvu; exact absurd (Option.some.inj hvu.symm) huv
      refine ⟨hinv', ⟨hpos_sz, hv0_pos, trivial, hmin_all, by simp [h', h1], by simp [h'],
        fun u huv => ?_, fun u i hui => ?_⟩, by omega⟩
      · simp only [h', Function.update_of_ne huv]
      · exfalso
        have := (hinv'.pos_vert u i hui).1; simp [h'] at this
    · have hgt1 : 1 < h.size := by omega
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost,
        Comp.pure_val, Comp.pure_cost]
      set last := h.size - 1
      have hlast_pos : 0 < last := by omega
      have hlast_lt : last < h.size := by omega
      obtain ⟨vl, hvl⟩ := hh.vert_some last hlast_lt
      have hvl_pos : h.pos vl = some last := hh.vert_pos last hlast_lt vl hvl
      have hvl_ne_v0 : vl ≠ v0 := by
        intro heq; rw [heq, hv0_pos] at hvl_pos
        exact (ne_of_gt hlast_pos) (Option.some.inj hvl_pos.symm)
      set h1_heap : BinaryMinHeap k :=
        { size := last
          vert := Function.update h.vert 0 (h.vert last)
          key := Function.update h.key 0 (h.key last)
          pos := match h.vert last with
            | some vl' => Function.update (Function.update h.pos v0 none) vl' (some 0)
            | none => Function.update h.pos v0 none }
      have hpos1 : ∀ u, h1_heap.pos u =
          if u = vl then some 0 else if u = v0 then none else h.pos u := by
        intro u
        simp only [h1_heap, hvl]
        by_cases h1u : u = vl
        · subst h1u; simp
        · by_cases h2u : u = v0
          · subst h2u; simp [h1u]
          · simp [h1u, h2u]
      have hb1 : HeapBij h1_heap := by
        refine ⟨by have := hh.size_le; simp [h1_heap]; omega, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hi0 : i = 0
          · subst hi0; exact ⟨vl, by simp [h1_heap, hvl]⟩
          · simp only [h1_heap, Function.update_of_ne hi0]
            exact hh.vert_some i (by simp [h1_heap] at hi; omega)
        · intro i hi u hu
          by_cases hi0 : i = 0
          · subst hi0; simp [h1_heap, hvl] at hu; subst hu; rw [hpos1]; simp
          · simp only [h1_heap, Function.update_of_ne hi0] at hu
            have hilt : i < last := by simpa [h1_heap] using hi
            have hu_ne_vl : u ≠ vl := by
              intro heq; rw [heq] at hu
              have := hh.vert_pos i (by omega) vl hu
              rw [hvl_pos] at this; exact (ne_of_lt hilt) (Option.some.inj this.symm)
            have hu_ne_v0 : u ≠ v0 := by
              intro heq; rw [heq] at hu
              have := hh.vert_pos i (by omega) v0 hu
              rw [hv0_pos] at this; exact hi0 (Option.some.inj this.symm)
            rw [hpos1]; simp [hu_ne_vl, hu_ne_v0, hh.vert_pos i (by omega) u hu]
        · intro u i hu
          rw [hpos1] at hu
          split_ifs at hu with h1u h2u
          · cases hu; subst h1u; exact ⟨by simp [h1_heap]; omega, by simp [h1_heap, hvl]⟩
          · obtain ⟨hlt, hvu⟩ := hh.pos_vert u i hu
            have hi0 : i ≠ 0 := by
              intro h; subst h; rw [hv0] at hvu; exact h2u (Option.some.inj hvu.symm)
            have hilast : i ≠ last := by
              intro h; subst h; rw [hvl] at hvu; exact h1u (Option.some.inj hvu.symm)
            exact ⟨by simp [h1_heap]; omega, by simp [h1_heap, Function.update_of_ne hi0, hvu]⟩
      have hord1 : HeapOrderExceptDown h1_heap 0 := by
        refine ⟨fun j hj hj0 hjp0 => ?_, fun _ _ h0 => absurd h0 (lt_irrefl 0)⟩
        have hjlt : j < h.size := by simp [h1_heap] at hj; omega
        simp only [h1_heap, Function.update_of_ne (Nat.ne_of_gt hj0), Function.update_of_ne hjp0]
        exact hh.heap_order j hjlt hj0
      have hlog : Nat.log 2 (h1_heap.size + 1) ≤ Nat.log 2 (0 + 1) + (Nat.log 2 (k + 1) + 1) := by
        have : h1_heap.size + 1 ≤ k + 1 := by have := hh.size_le; simp [h1_heap]; omega
        have := Nat.log_mono_right (b := 2) this
        omega
      have hsift := heapSiftDown_spec (Nat.log 2 (k + 1) + 1) h1_heap 0 hb1 (by simp [h1_heap]; omega) hord1 hlog
      set h2 := (heapSiftDown (Nat.log 2 (k + 1) + 1) h1_heap 0).val
      have hv0_none : h2.pos v0 = none := by
        by_contra hne
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
        have hs1 : (h1_heap.pos v0).isSome := (hsift.2.2.1 v0).mp (by simp [ha])
        rw [hpos1] at hs1; simp [hvl_ne_v0.symm] at hs1
      refine ⟨hsift.1, ⟨hpos_sz, hv0_pos, trivial, hmin_all,
        by have := hsift.2.1; simp [h1_heap] at this; omega,
        hv0_none, fun u huv => ?_, fun u i hui => ?_⟩,
        by change 1 + (2 + (6 + ((heapSiftDown (Nat.log 2 (k + 1) + 1) h1_heap 0).cost + 0))) ≤ _
           have := hsift.2.2.2.2; omega⟩
      · rw [hsift.2.2.1 u, hpos1 u]
        by_cases huvl : u = vl
        · subst huvl; simp [hvl_pos]
        · simp [huvl, huv]
      · have huv0 : u ≠ v0 := by
          intro heq; rw [heq] at hui
          have hv0' : (heapSiftDown (Nat.log 2 (k + 1) + 1) h1_heap 0).val.pos v0 = none := hv0_none
          rw [hv0'] at hui; simp at hui
        obtain ⟨b, hb', hkb⟩ := hsift.2.2.2.1 u i hui
        rw [hpos1 u] at hb'
        by_cases huvl : u = vl
        · subst huvl
          simp only [↓reduceIte, Option.some.injEq] at hb'
          subst hb'
          exact ⟨huv0, last, hvl_pos, by rw [hkb]; simp [h1_heap]⟩
        · simp only [huvl, huv0, ↓reduceIte] at hb'
          obtain ⟨hlt, hvu⟩ := hh.pos_vert u b hb'
          have hb0 : b ≠ 0 := by intro h; subst h; rw [hv0] at hvu; exact huv0 (Option.some.inj hvu.symm)
          exact ⟨huv0, b, hb', by rw [hkb]; simp [h1_heap, Function.update_of_ne hb0]⟩

theorem heapExtractMin_cost_real {k : ℕ} {h : BinaryMinHeap k} (hh : HeapInv h) :
    ((heapExtractMin h).cost : ℝ) ≤ 17 * (1 + Real.logb 2 ((k : ℝ) + 1)) := by
  have hnat : ((heapExtractMin h).cost : ℝ) ≤ 8 * ((Nat.log 2 (k + 1) : ℝ) + 1) + 9 := by
    exact_mod_cast (heapExtractMin_spec hh).2.2
  have hlog := natLog_le_realLogb k
  have hnn : (0 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
  linarith

end BinaryHeap

/-! ### Dijkstra Core Theory (Shared Across Dense Scan and Binary Heap) -/

section DijkstraCore

open Classical

/-- Unit-cost comparison/addition wrappers on `WithTop ℝ` registers. -/
noncomputable def wtLe (a b : WithTop ℝ) : Comp Bool :=
  Comp.emit .realCompare (decide (a ≤ b))

noncomputable def wtLt (a b : WithTop ℝ) : Comp Bool :=
  Comp.emit .realCompare (decide (a < b))

noncomputable def wtAddReal (a : WithTop ℝ) (w : ℝ) : Comp (WithTop ℝ) :=
  Comp.emit .realAdd (a + (w : WithTop ℝ))

private theorem wtAddReal_val (a : WithTop ℝ) (w : ℝ) :
    (wtAddReal a w).val = a + (w : WithTop ℝ) := rfl

private theorem wtAddReal_cost (a : WithTop ℝ) (w : ℝ) : (wtAddReal a w).cost = 1 := rfl

private theorem wtLt_cost (a b : WithTop ℝ) : (wtLt a b).cost = 1 := rfl

private theorem wtLt_val_true {a b : WithTop ℝ} (h : a < b) : (wtLt a b).val = true := by
  simp [wtLt, h]

private theorem wtLt_val_false {a b : WithTop ℝ} (h : ¬ a < b) : (wtLt a b).val = false := by
  simp [wtLt, h]

private theorem wtLe_cost (a b : WithTop ℝ) : (wtLe a b).cost = 1 := rfl

private theorem wtLe_val_true {a b : WithTop ℝ} (h : a ≤ b) : (wtLe a b).val = true := by
  simp [wtLe, h]

private theorem wtLe_val_false {a b : WithTop ℝ} (h : ¬ a ≤ b) : (wtLe a b).val = false := by
  simp [wtLe, h]

/-- Result of a radius-bounded Dijkstra search on a `Multigraph`. -/
structure DijkstraResult (G : Multigraph) where
  settled : Fin G.n → Bool
  distOut : Fin G.n → WithTop ℝ
  parent : Fin G.n → Option (Fin G.n × Fin G.m)

/-- Internal state of Dijkstra's algorithm on a `Multigraph`. -/
private structure DijkstraState (G : Multigraph) where
  settled : Fin G.n → Bool
  dist : Fin G.n → WithTop ℝ
  parent : Fin G.n → Option (Fin G.n × Fin G.m)
  stepNum : Fin G.n → ℕ

/-- **Walk Crossing Lemma (Lemma 3.2)**:
If every outgoing edge of every settled vertex is relaxed, then any walk from `x` to an
unsettled vertex `y` contains an unsettled vertex `w` with `dist w ≤ dist x + p.len`. -/
theorem multigraph_walk_crossing (G : Multigraph)
    (settled : Fin G.n → Bool) (dist : Fin G.n → WithTop ℝ)
    (hrel : ∀ u, settled u = true → ∀ e ∈ G.adj u,
      dist (G.otherEnd u e) ≤ dist u + (G.w e : WithTop ℝ)) :
    ∀ {x y : Fin G.n} (p : G.Walk x y), settled y = false →
      ∃ w : Fin G.n, settled w = false ∧ dist w ≤ dist x + (p.len : WithTop ℝ) := by
  intro x y p
  induction p with
  | nil x =>
    intro hx
    refine ⟨x, hx, ?_⟩
    simp [Multigraph.Walk.len]
  | cons e hstep rest ih =>
    rename_i x z y
    intro hy
    by_cases hx : settled x = true
    · obtain ⟨w, hw_un, hw_le⟩ := ih hy
      have he_adj : e ∈ G.adj x := (G.adj_mem x e).mpr (by
        rcases hstep with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2)
      have hoth : G.otherEnd x e = z := by
        unfold Multigraph.otherEnd
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · by_cases hu : G.u e = x
          · simp only [hu, ↓reduceIte]; rw [h2, ← hu, h1]
          · simp only [hu, ↓reduceIte]; exact h1
      have hstep_le : dist z ≤ dist x + (G.w e : WithTop ℝ) := by
        rw [← hoth]; exact hrel x hx e he_adj
      refine ⟨w, hw_un, ?_⟩
      calc dist w ≤ dist z + (rest.len : WithTop ℝ) := hw_le
        _ ≤ (dist x + (G.w e : WithTop ℝ)) + (rest.len : WithTop ℝ) :=
            add_le_add hstep_le (le_refl _)
        _ = dist x + ((G.w e + rest.len : ℝ) : WithTop ℝ) := by
            rw [WithTop.coe_add, add_assoc]
        _ = dist x + ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) := rfl
    · have hxF : settled x = false := Bool.eq_false_iff.mpr hx
      refine ⟨x, hxF, ?_⟩
      have hnn : (0 : WithTop ℝ) ≤ ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (Multigraph.Walk.len_nonneg _)
      calc dist x = dist x + (0 : WithTop ℝ) := (add_zero _).symm
        _ ≤ dist x + _ := add_le_add (le_refl _) hnn

/-- Core loop invariant for Dijkstra's search on `G` from `s` with radius cutoff `R`. -/
private structure DijkstraInv (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ)
    (t : ℕ) (st : DijkstraState G) : Prop where
  dist_s : st.dist s = (0 : ℝ)
  dist_ge : ∀ v, G.dist s v ≤ st.dist v
  settled_exact : ∀ v, st.settled v = true →
    st.dist v = G.dist s v ∧ st.dist v ≠ ⊤ ∧ st.dist v ≤ R
  settled_relaxed : ∀ u, st.settled u = true → ∀ e ∈ G.adj u,
    st.dist (G.otherEnd u e) ≤ st.dist u + (G.w e : WithTop ℝ)
  step_lt : ∀ v, st.settled v = true → st.stepNum v < t
  settled_card : (Finset.univ.filter fun v : Fin G.n => st.settled v = true).card = t
  source_settled_of_pos : 0 < t → st.settled s = true
  source_step0 : st.settled s = true → st.stepNum s = 0
  parent_s : st.parent s = none
  parent_some : ∀ x, x ≠ s → ((st.parent x).isSome ↔ st.dist x ≠ ⊤)
  parent_inv : ∀ x p e, st.parent x = some (p, e) →
    st.settled p = true ∧ G.EdgeStep p x e ∧
    st.dist p + (G.w e : WithTop ℝ) = st.dist x ∧
    (st.settled x = true → st.stepNum p < st.stepNum x)

/-- Initial Dijkstra state with `dist s = 0` and all other tentative values `⊤`. -/
private def dijkstraInitState (G : Multigraph) (s : Fin G.n) : DijkstraState G :=
  { settled := fun _ => false
    dist := Function.update (fun _ => ⊤) s (0 : ℝ)
    parent := fun _ => none
    stepNum := fun _ => 0 }

private theorem dijkstraInitState_inv (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ) :
    DijkstraInv G s R 0 (dijkstraInitState G s) := by
  refine ⟨by simp [dijkstraInitState], ?_, by simp [dijkstraInitState], by simp [dijkstraInitState],
    by simp [dijkstraInitState], by simp [dijkstraInitState], fun h => absurd h (lt_irrefl 0),
    by simp [dijkstraInitState], rfl, ?_, by simp [dijkstraInitState]⟩
  · intro v
    by_cases hvs : v = s
    · subst hvs; simp [dijkstraInitState, G.dist_self]
    · simp [dijkstraInitState, Function.update_of_ne hvs]
  · intro x hxs
    simp [dijkstraInitState, Function.update_of_ne hxs]

/-- **Minimal Extraction Exactness (Lemma 3.2)**:
Extracting an unsettled vertex `u` of minimum finite tentative distance
guarantees `st.dist u = G.dist s u`. -/
private theorem dijkstra_extract_exact {G : Multigraph} {s : Fin G.n} {R : WithTop ℝ}
    {t : ℕ} {st : DijkstraState G} (hinv : DijkstraInv G s R t st)
    {u : Fin G.n} (hu_un : st.settled u = false) (hu_fin : st.dist u ≠ ⊤)
    (hmin : ∀ w, st.settled w = false → st.dist u ≤ st.dist w) :
    st.dist u = G.dist s u := by
  have hge : G.dist s u ≤ st.dist u := hinv.dist_ge u
  have hreach : G.Reachable s u := by
    by_contra hnr
    rw [(G.dist_eq_top_iff s u).mpr hnr] at hge
    exact hu_fin (top_le_iff.mp hge)
  obtain ⟨d, hd, _, ⟨p, hp⟩, _⟩ := G.dist_eq_coe_of_reachable hreach
  obtain ⟨w, hw_un, hw_le⟩ := multigraph_walk_crossing G st.settled st.dist hinv.settled_relaxed p hu_un
  have hle : st.dist u ≤ G.dist s u := by
    calc st.dist u ≤ st.dist w := hmin w hw_un
      _ ≤ st.dist s + (p.len : WithTop ℝ) := hw_le
      _ = (0 : ℝ) + (d : WithTop ℝ) := by rw [hinv.dist_s, hp]
      _ = (d : WithTop ℝ) := by rw [← WithTop.coe_add, zero_add]
      _ = G.dist s u := hd.symm
  exact le_antisymm hle hge

/-- **Radius-Cutoff Termination Theorem (Lemma 3.2)**:
If no unsettled vertex has finite distance `≤ R`, then the settled vertices are
precisely the reachable vertices at distance `≤ R`, each at its exact distance. -/
private theorem dijkstra_term_radius {G : Multigraph} {s : Fin G.n} {R : WithTop ℝ}
    {t : ℕ} {st : DijkstraState G} (hinv : DijkstraInv G s R t st)
    (hstop : ∀ w, st.settled w = false → st.dist w = ⊤ ∨ R < st.dist w) :
    (∀ v, st.settled v = true ↔ G.Reachable s v ∧ G.dist s v ≤ R) ∧
    (∀ v, st.settled v = true → st.dist v = G.dist s v) ∧
    (∀ v, G.dist s v ≤ st.dist v) := by
  refine ⟨fun v => ?_, fun v hv => (hinv.settled_exact v hv).1, hinv.dist_ge⟩
  constructor
  · intro hv
    obtain ⟨heq, hfin, hleR⟩ := hinv.settled_exact v hv
    have hreach : G.Reachable s v := by
      by_contra hnr
      exact hfin (heq.trans ((G.dist_eq_top_iff s v).mpr hnr))
    exact ⟨hreach, heq ▸ hleR⟩
  · rintro ⟨hreach, hleR⟩
    by_contra hnot
    have hvF : st.settled v = false := Bool.eq_false_iff.mpr hnot
    obtain ⟨d, hd, _, ⟨p, hp⟩, _⟩ := G.dist_eq_coe_of_reachable hreach
    obtain ⟨w, hw_un, hw_le⟩ := multigraph_walk_crossing G st.settled st.dist hinv.settled_relaxed p hvF
    have hw_le_d : st.dist w ≤ (d : WithTop ℝ) := by
      calc st.dist w ≤ st.dist s + (p.len : WithTop ℝ) := hw_le
        _ = (0 : ℝ) + (d : WithTop ℝ) := by rw [hinv.dist_s, hp]
        _ = (d : WithTop ℝ) := by rw [← WithTop.coe_add, zero_add]
    have hw_fin : st.dist w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hw_le_d
    have hw_le_R : st.dist w ≤ R := hw_le_d.trans (hd ▸ hleR)
    rcases hstop w hw_un with htop | hgt
    · exact hw_fin htop
    · exact not_lt_of_ge hw_le_R hgt

/-- **Full-Search SSSP Correctness (Lemma 3.2)**:
When `R = ⊤` and no unsettled vertex has finite distance, `st` yields exact distances
for every vertex and a valid `IsShortestPathTree G s`. -/
private theorem dijkstra_term_full {G : Multigraph} {s : Fin G.n}
    {t : ℕ} {st : DijkstraState G} (hinv : DijkstraInv G s ⊤ t st)
    (hstop : ∀ w, st.settled w = false → st.dist w = ⊤) :
    ({ distOut := st.dist, parent := st.parent } : G.SSSPOutput s).IsCorrect := by
  have hrad := dijkstra_term_radius hinv (fun w hw => Or.inl (hstop w hw))
  have hsettled_iff : ∀ v, st.settled v = true ↔ G.Reachable s v := fun v => by
    rw [hrad.1 v]; simp
  have hdist_all : ∀ v, st.dist v = G.dist s v := by
    intro v
    by_cases hv : st.settled v = true
    · exact hrad.2.1 v hv
    · have hvF : st.settled v = false := Bool.eq_false_iff.mpr hv
      have htop : st.dist v = ⊤ := hstop v hvF
      have hnr : ¬ G.Reachable s v := fun hr => hv ((hsettled_iff v).mpr hr)
      rw [htop, (G.dist_eq_top_iff s v).mpr hnr]
  have hs_settled : st.settled s = true := (hsettled_iff s).mpr (G.reachable_refl s)
  refine ⟨hdist_all, ⟨hinv.parent_s, ?_, ?_, ?_⟩⟩
  · intro x hxs
    rw [hinv.parent_some x hxs, hdist_all x, ne_eq, G.dist_eq_top_iff s x, not_not]
  · intro x p e hpe
    obtain ⟨hp_set, hstep, htight, _⟩ := hinv.parent_inv x p e hpe
    refine ⟨hstep, (hsettled_iff p).mp hp_set, ?_⟩
    rw [← hdist_all p, ← hdist_all x]; exact htight
  · refine ⟨st.stepNum, hinv.source_step0 hs_settled, fun x p e hpe => ?_⟩
    dsimp only at hpe
    have hx_fin : st.dist x ≠ ⊤ := by
      by_cases hxs : x = s
      · rw [hxs, hinv.parent_s] at hpe; simp at hpe
      · exact (hinv.parent_some x hxs).mp (by rw [hpe]; rfl)
    have hx_set : st.settled x = true := by
      by_contra hnot
      exact hx_fin (hstop x (Bool.eq_false_iff.mpr hnot))
    exact (hinv.parent_inv x p e hpe).2.2.2 hx_set

/-- Pure relaxation of a single incident edge `e` out of settled vertex `u`. -/
private noncomputable def dijkstraRelaxEdge (G : Multigraph) (u : Fin G.n)
    (st : DijkstraState G) (e : Fin G.m) : DijkstraState G :=
  let v := G.otherEnd u e
  let cand := st.dist u + (G.w e : WithTop ℝ)
  if cand < st.dist v then
    { st with
      dist := Function.update st.dist v cand
      parent := Function.update st.parent v (some (u, e)) }
  else st

/-- Settle vertex `u` at step `t` and preserve all non-relaxation fields of `DijkstraInv`. -/
private def dijkstraSettle (G : Multigraph) (st : DijkstraState G)
    (u : Fin G.n) (t : ℕ) : DijkstraState G :=
  { st with
    settled := Function.update st.settled u true
    stepNum := Function.update st.stepNum u t }

/-- Invariant during edge-relaxation of newly settled vertex `u` (all settled vertices
except possibly `u`'s unvisited edges are relaxed). -/
private structure DijkstraPreRelaxInv (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ)
    (t : ℕ) (u : Fin G.n) (st : DijkstraState G) : Prop where
  u_settled : st.settled u = true
  dist_s : st.dist s = (0 : ℝ)
  dist_ge : ∀ v, G.dist s v ≤ st.dist v
  settled_exact : ∀ v, st.settled v = true →
    st.dist v = G.dist s v ∧ st.dist v ≠ ⊤ ∧ st.dist v ≤ R
  settled_relaxed_ne : ∀ a, st.settled a = true → a ≠ u → ∀ e ∈ G.adj a,
    st.dist (G.otherEnd a e) ≤ st.dist a + (G.w e : WithTop ℝ)
  step_lt : ∀ v, st.settled v = true → st.stepNum v < t
  settled_card : (Finset.univ.filter fun v : Fin G.n => st.settled v = true).card = t
  source_settled_of_pos : 0 < t → st.settled s = true
  source_step0 : st.settled s = true → st.stepNum s = 0
  parent_s : st.parent s = none
  parent_some : ∀ x, x ≠ s → ((st.parent x).isSome ↔ st.dist x ≠ ⊤)
  parent_inv : ∀ x p e, st.parent x = some (p, e) →
    st.settled p = true ∧ G.EdgeStep p x e ∧
    st.dist p + (G.w e : WithTop ℝ) = st.dist x ∧
    (st.settled x = true → st.stepNum p < st.stepNum x)

private theorem dijkstraSettle_inv {G : Multigraph} {s : Fin G.n} {R : WithTop ℝ}
    {t : ℕ} {st : DijkstraState G} (hinv : DijkstraInv G s R t st)
    {u : Fin G.n} (hu_un : st.settled u = false) (hu_fin : st.dist u ≠ ⊤)
    (hu_leR : st.dist u ≤ R)
    (hmin : ∀ w, st.settled w = false → st.dist u ≤ st.dist w) :
    DijkstraPreRelaxInv G s R (t + 1) u (dijkstraSettle G st u t) := by
  have hu_exact : st.dist u = G.dist s u := dijkstra_extract_exact hinv hu_un hu_fin hmin
  have hu_eq_s_of_t0 : t = 0 → u = s := by
    intro ht0
    by_contra hus
    have hpsome := (hinv.parent_some u hus).mpr hu_fin
    obtain ⟨⟨p, e⟩, hpe⟩ := Option.isSome_iff_exists.mp hpsome
    have hp_set : st.settled p = true := (hinv.parent_inv u p e hpe).1
    have hpos : 0 < t := by
      rw [← hinv.settled_card]
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_set⟩⟩
    omega
  set st1 := dijkstraSettle G st u t
  have hcard1 : (Finset.univ.filter fun v : Fin G.n => st1.settled v = true).card = t + 1 := by
    have hfilt : (Finset.univ.filter fun v : Fin G.n => st1.settled v = true) =
        insert u (Finset.univ.filter fun v : Fin G.n => st.settled v = true) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, st1, dijkstraSettle]
      by_cases hvu : v = u
      · rw [hvu]; simp
      · simp [hvu, Function.update_of_ne hvu]
    have hnot : u ∉ Finset.univ.filter (fun v : Fin G.n => st.settled v = true) := by
      simp [hu_un]
    rw [hfilt, Finset.card_insert_of_notMem hnot, hinv.settled_card]
  refine ⟨by simp [st1, dijkstraSettle], hinv.dist_s, hinv.dist_ge, ?_, ?_, ?_, hcard1, ?_, ?_,
    hinv.parent_s, hinv.parent_some, ?_⟩
  · intro v hv
    by_cases hvu : v = u
    · rw [hvu]; exact ⟨hu_exact, hu_fin, hu_leR⟩
    · simp only [st1, dijkstraSettle, Function.update_of_ne hvu] at hv
      exact hinv.settled_exact v hv
  · intro a ha hau e he
    simp only [st1, dijkstraSettle, Function.update_of_ne hau] at ha
    exact hinv.settled_relaxed a ha e he
  · intro v hv
    by_cases hvu : v = u
    · rw [hvu]; simp [st1, dijkstraSettle]
    · simp only [st1, dijkstraSettle, Function.update_of_ne hvu] at hv ⊢
      have := hinv.step_lt v hv; omega
  · intro _
    by_cases ht0 : t = 0
    · have hus := hu_eq_s_of_t0 ht0
      rw [← hus]; simp [st1, dijkstraSettle]
    · have hs := hinv.source_settled_of_pos (Nat.pos_of_ne_zero ht0)
      by_cases hsu : s = u
      · rw [hsu]; simp [st1, dijkstraSettle]
      · simp [st1, dijkstraSettle, Function.update_of_ne hsu, hs]
  · intro _
    by_cases hsu : s = u
    · rw [hsu]; simp only [st1, dijkstraSettle, Function.update_self]
      by_contra ht0
      have hs := hinv.source_settled_of_pos (Nat.pos_of_ne_zero ht0)
      rw [hsu, hu_un] at hs; exact Bool.noConfusion hs
    · simp only [st1, dijkstraSettle, Function.update_of_ne hsu]
      have hs : st.settled s = true := by
        by_cases ht0 : t = 0
        · exact absurd (hu_eq_s_of_t0 ht0).symm hsu
        · exact hinv.source_settled_of_pos (Nat.pos_of_ne_zero ht0)
      exact hinv.source_step0 hs
  · intro x p e hpe
    obtain ⟨hp_set, hstep, htight, hlt_step⟩ := hinv.parent_inv x p e hpe
    have hpu : p ≠ u := by intro h; rw [h, hu_un] at hp_set; exact Bool.noConfusion hp_set
    refine ⟨by simp [st1, dijkstraSettle, Function.update_of_ne hpu, hp_set], hstep, htight, fun hx => ?_⟩
    by_cases hxu : x = u
    · rw [hxu]
      simp only [st1, dijkstraSettle, Function.update_self, Function.update_of_ne hpu]
      exact hinv.step_lt p hp_set
    · simp only [st1, dijkstraSettle, Function.update_of_ne hxu, Function.update_of_ne hpu] at hx ⊢
      exact hlt_step hx

private theorem dijkstraRelaxEdge_inv {G : Multigraph} {s : Fin G.n} {R : WithTop ℝ}
    {t : ℕ} {u : Fin G.n} {st : DijkstraState G}
    (hinv : DijkstraPreRelaxInv G s R t u st)
    {e : Fin G.m} (he : e ∈ G.adj u) :
    let st' := dijkstraRelaxEdge G u st e
    DijkstraPreRelaxInv G s R t u st' ∧
    st'.settled = st.settled ∧
    st'.stepNum = st.stepNum ∧
    (∀ w, st'.dist w ≤ st.dist w) ∧
    (∀ w, st.settled w = true → st'.dist w = st.dist w) ∧
    st'.dist (G.otherEnd u e) ≤ st'.dist u + (G.w e : WithTop ℝ) := by
  set v := G.otherEnd u e
  set cand := st.dist u + (G.w e : WithTop ℝ)
  have hstep_uv : G.EdgeStep u v e := G.edgeStep_otherEnd ((G.adj_mem u e).mp he)
  have ⟨hu_exact, hu_fin, _⟩ := hinv.settled_exact u hinv.u_settled
  unfold dijkstraRelaxEdge
  by_cases hlt : cand < st.dist v
  · rw [if_pos hlt]
    set st' : DijkstraState G :=
      { st with
        dist := Function.update st.dist v cand
        parent := Function.update st.parent v (some (u, e)) }
    have hv_un : st.settled v = false := by
      by_contra hvs
      have hvt : st.settled v = true := by cases h : st.settled v <;> simp_all
      have hv_exact := (hinv.settled_exact v hvt).1
      have htri : G.dist s v ≤ G.dist s u + (G.w e : WithTop ℝ) := G.dist_le_add_edge hstep_uv
      rw [← hu_exact, ← hv_exact] at htri
      exact not_lt_of_ge htri hlt
    have hvu : v ≠ u := by intro h; rw [h, hinv.u_settled] at hv_un; exact Bool.noConfusion hv_un
    have hvs : v ≠ s := by
      intro h; rw [h] at hlt
      have hge0 : (0 : WithTop ℝ) ≤ cand := by
        have h1 : G.dist s u ≤ st.dist u := hinv.dist_ge u
        have hreach : G.Reachable s u := by
          by_contra hnr; rw [(G.dist_eq_top_iff s u).mpr hnr] at h1
          exact hu_fin (top_le_iff.mp h1)
        obtain ⟨du, hdu, hdu0, _, _⟩ := G.dist_eq_coe_of_reachable hreach
        have hcand_eq : cand = ((du + G.w e : ℝ) : WithTop ℝ) := by
          dsimp only [cand]; rw [hu_exact, hdu, WithTop.coe_add]
        rw [hcand_eq]
        exact WithTop.coe_le_coe.mpr (add_nonneg hdu0 (G.w_nonneg e))
      rw [hinv.dist_s] at hlt
      exact not_lt_of_ge hge0 hlt
    have hcand_fin : cand ≠ ⊤ := by
      obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp hu_fin
      dsimp only [cand]; rw [← hdu, ← WithTop.coe_add]; exact WithTop.coe_ne_top
    have hdist_le : ∀ w, st'.dist w ≤ st.dist w := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]; simp only [st', Function.update_self]; exact le_of_lt hlt
      · simp [st', Function.update_of_ne hwv]
    have hdist_set : ∀ w, st.settled w = true → st'.dist w = st.dist w := by
      intro w hw
      have hwv : w ≠ v := by intro h; rw [h, hv_un] at hw; exact Bool.noConfusion hw
      simp [st', Function.update_of_ne hwv]
    have hinv' : DijkstraPreRelaxInv G s R t u st' := by
      refine ⟨hinv.u_settled, by simp [st', Function.update_of_ne hvs.symm, hinv.dist_s], ?_, ?_, ?_,
        hinv.step_lt, hinv.settled_card, hinv.source_settled_of_pos, hinv.source_step0,
        by simp [st', Function.update_of_ne hvs.symm, hinv.parent_s], ?_, ?_⟩
      · intro w
        by_cases hwv : w = v
        · rw [hwv]; simp only [st', Function.update_self]
          calc G.dist s v ≤ G.dist s u + (G.w e : WithTop ℝ) := G.dist_le_add_edge hstep_uv
            _ ≤ st.dist u + (G.w e : WithTop ℝ) := add_le_add (hinv.dist_ge u) (le_refl _)
        · simp only [st', Function.update_of_ne hwv]; exact hinv.dist_ge w
      · intro w hw
        rw [hdist_set w hw]; exact hinv.settled_exact w hw
      · intro a ha hau e' he'
        rw [hdist_set a ha]
        exact (hdist_le _).trans (hinv.settled_relaxed_ne a ha hau e' he')
      · intro x hxs
        by_cases hxv : x = v
        · rw [hxv]; simp [st', hcand_fin]
        · simp only [st', Function.update_of_ne hxv]; exact hinv.parent_some x hxs
      · intro x p e' hpe'
        by_cases hxv : x = v
        · rw [hxv] at hpe' ⊢
          simp only [st', Function.update_self, Option.some.injEq, Prod.mk.injEq] at hpe'
          rcases hpe' with ⟨rfl, rfl⟩
          refine ⟨hinv.u_settled, hstep_uv, ?_, fun hvs' => by rw [hv_un] at hvs'; exact Bool.noConfusion hvs'⟩
          simp [st', Function.update_of_ne hvu.symm, cand]
        · simp only [st', Function.update_of_ne hxv] at hpe'
          obtain ⟨hp_set, hst_p, htight, hlt_s⟩ := hinv.parent_inv x p e' hpe'
          refine ⟨hp_set, hst_p, ?_, hlt_s⟩
          rw [hdist_set p hp_set]; simp [st', Function.update_of_ne hxv, htight]
    refine ⟨hinv', rfl, rfl, hdist_le, hdist_set, ?_⟩
    simp [st', Function.update_of_ne hvu.symm, cand]
  · rw [if_neg hlt]
    exact ⟨hinv, rfl, rfl, fun _ => le_refl _, fun _ _ => rfl, le_of_not_gt hlt⟩

end DijkstraCore

/-! ### Dense Array-Scan Dijkstra (`dijkstraDenseRadius` and `dijkstraDense`) -/

section DijkstraDense

open Classical

/-- Linear scan over `vs` to find an unsettled vertex of minimum finite tentative distance. -/
private noncomputable def scanMinUnsettled (G : Multigraph) (st : DijkstraState G)
    (best : Option (Fin G.n)) : List (Fin G.n) → Comp (Option (Fin G.n))
  | [] => Comp.pure best
  | v :: vs =>
    Comp.bind (Comp.emit .arrayRead (st.settled v)) fun isSet =>
      if isSet then scanMinUnsettled G st best vs
      else
        match best with
        | none =>
          Comp.bind (wtLt (st.dist v) ⊤) fun isFin =>
            if isFin then scanMinUnsettled G st (some v) vs
            else scanMinUnsettled G st none vs
        | some b =>
          Comp.bind (wtLt (st.dist v) (st.dist b)) fun isBetter =>
            if isBetter then scanMinUnsettled G st (some v) vs
            else scanMinUnsettled G st (some b) vs

private theorem scanMinUnsettled_spec (G : Multigraph) (st : DijkstraState G) :
    ∀ (vs : List (Fin G.n)) (best : Option (Fin G.n)),
      (∀ b, best = some b → st.settled b = false ∧ st.dist b ≠ ⊤) →
      let res := (scanMinUnsettled G st best vs).val
      (match res with
       | none => best = none ∧ ∀ w ∈ vs, st.settled w = false → st.dist w = ⊤
       | some u =>
         st.settled u = false ∧ st.dist u ≠ ⊤ ∧
         (∀ b, best = some b → st.dist u ≤ st.dist b) ∧
         (∀ w ∈ vs, st.settled w = false → st.dist u ≤ st.dist w)) ∧
      (scanMinUnsettled G st best vs).cost ≤ 2 * vs.length := by
  intro vs
  induction vs with
  | nil =>
    intro best hb
    simp only [scanMinUnsettled, Comp.pure_val, Comp.pure_cost, List.length_nil]
    cases best with
    | none => exact ⟨⟨rfl, fun _ h => absurd h List.not_mem_nil⟩, by omega⟩
    | some b =>
      obtain ⟨h1, h2⟩ := hb b rfl
      exact ⟨⟨h1, h2, fun b' h => by cases h; exact le_refl _, fun _ h => absurd h List.not_mem_nil⟩, by omega⟩
  | cons v rest ih =>
    intro best hb
    unfold scanMinUnsettled
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.length_cons]
    by_cases hv : st.settled v = true
    · simp only [hv, ↓reduceIte]
      have hih := ih best hb
      refine ⟨?_, by have := hih.2; omega⟩
      cases hres : (scanMinUnsettled G st best rest).val with
      | none =>
        have h1 := hih.1; rw [hres] at h1
        refine ⟨h1.1, fun w hw hwu => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hv] at hwu; exact Bool.noConfusion hwu
        · exact h1.2 w hw' hwu
      | some u =>
        have h1 := hih.1; rw [hres] at h1
        refine ⟨h1.1, h1.2.1, h1.2.2.1, fun w hw hwu => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hv] at hwu; exact Bool.noConfusion hwu
        · exact h1.2.2.2 w hw' hwu
    · have hvF : st.settled v = false := Bool.eq_false_iff.mpr hv
      simp only [hvF, Bool.false_eq_true, ↓reduceIte]
      cases best with
      | none =>
        simp only [wtLt, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        by_cases hfin : st.dist v < ⊤
        · have hv_ne : st.dist v ≠ ⊤ := ne_of_lt hfin
          simp only [decide_eq_true hfin, ↓reduceIte]
          have hih := ih (some v) (fun b hb' => by cases hb'; exact ⟨hvF, hv_ne⟩)
          refine ⟨?_, by have := hih.2; omega⟩
          cases hres : (scanMinUnsettled G st (some v) rest).val with
          | none =>
            have h1 := hih.1; rw [hres] at h1; simp at h1
          | some u =>
            have h1 := hih.1; rw [hres] at h1
            refine ⟨h1.1, h1.2.1, fun _ h => by simp at h, fun w hw hwu => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact h1.2.2.1 w rfl
            · exact h1.2.2.2 w hw' hwu
        · have hv_top : st.dist v = ⊤ := eq_top_iff.mpr (le_of_not_gt hfin)
          simp only [decide_eq_false hfin, Bool.false_eq_true, ↓reduceIte]
          have hih := ih none (fun _ h => by simp at h)
          refine ⟨?_, by have := hih.2; omega⟩
          cases hres : (scanMinUnsettled G st none rest).val with
          | none =>
            have h1 := hih.1; rw [hres] at h1
            refine ⟨trivial, fun w hw hwu => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hv_top
            · exact h1.2 w hw' hwu
          | some u =>
            have h1 := hih.1; rw [hres] at h1
            refine ⟨h1.1, h1.2.1, fun _ h => by simp at h, fun w hw hwu => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · rw [hv_top]; exact le_top
            · exact h1.2.2.2 w hw' hwu
      | some b =>
        obtain ⟨hb_un, hb_fin⟩ := hb b rfl
        simp only [wtLt, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        by_cases hlt : st.dist v < st.dist b
        · have hv_ne : st.dist v ≠ ⊤ := ne_top_of_lt hlt
          simp only [decide_eq_true hlt, ↓reduceIte]
          have hih := ih (some v) (fun b' hb' => by cases hb'; exact ⟨hvF, hv_ne⟩)
          refine ⟨?_, by have := hih.2; omega⟩
          cases hres : (scanMinUnsettled G st (some v) rest).val with
          | none =>
            have h1 := hih.1; rw [hres] at h1; simp at h1
          | some u =>
            have h1 := hih.1; rw [hres] at h1
            refine ⟨h1.1, h1.2.1, fun b' hb' => by cases hb'; exact (h1.2.2.1 v rfl).trans (le_of_lt hlt),
              fun w hw hwu => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact h1.2.2.1 w rfl
            · exact h1.2.2.2 w hw' hwu
        · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          have hih := ih (some b) hb
          refine ⟨?_, by have := hih.2; omega⟩
          cases hres : (scanMinUnsettled G st (some b) rest).val with
          | none =>
            have h1 := hih.1; rw [hres] at h1; simp at h1
          | some u =>
            have h1 := hih.1; rw [hres] at h1
            refine ⟨h1.1, h1.2.1, h1.2.2.1, fun w hw hwu => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact (h1.2.2.1 b rfl).trans (le_of_not_gt hlt)
            · exact h1.2.2.2 w hw' hwu

/-- Relax a list of incident edges of `u` in `Comp` (dense version, `≤ 5` ops per edge). -/
private noncomputable def dijkstraDenseRelax (G : Multigraph) (u : Fin G.n)
    (st : DijkstraState G) : List (Fin G.m) → Comp (DijkstraState G)
  | [] => Comp.pure st
  | e :: es =>
    Comp.bind (wtAddReal (st.dist u) (G.w e)) fun cand =>
      Comp.bind (wtLt cand (st.dist (G.otherEnd u e))) fun better =>
        if better then
          Comp.bind (Comp.emitN .arrayWrite 3 (dijkstraRelaxEdge G u st e)) fun st' =>
            dijkstraDenseRelax G u st' es
        else
          dijkstraDenseRelax G u st es

private theorem dijkstraDenseRelax_spec {G : Multigraph} {s : Fin G.n} {R : WithTop ℝ}
    {t : ℕ} {u : Fin G.n} :
    ∀ (es : List (Fin G.m)) (st : DijkstraState G),
      DijkstraPreRelaxInv G s R t u st →
      (∀ e ∈ es, e ∈ G.adj u) →
      let st' := (dijkstraDenseRelax G u st es).val
      DijkstraPreRelaxInv G s R t u st' ∧
      st'.settled = st.settled ∧
      (∀ w, st'.dist w ≤ st.dist w) ∧
      (∀ w, st.settled w = true → st'.dist w = st.dist w) ∧
      (∀ e ∈ es, st'.dist (G.otherEnd u e) ≤ st'.dist u + (G.w e : WithTop ℝ)) ∧
      (dijkstraDenseRelax G u st es).cost ≤ 5 * es.length := by
  intro es
  induction es with
  | nil =>
    intro st hinv _
    simp only [dijkstraDenseRelax, Comp.pure_val, Comp.pure_cost, List.length_nil]
    exact ⟨hinv, trivial, fun _ => le_refl _, fun _ _ => trivial, fun _ h => absurd h List.not_mem_nil, by omega⟩
  | cons e rest ih =>
    intro st hinv hes
    have he : e ∈ G.adj u := hes e (List.mem_cons_self ..)
    have hrest_adj : ∀ e' ∈ rest, e' ∈ G.adj u := fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    unfold dijkstraDenseRelax
    simp only [Comp.bind_val', Comp.bind_cost', wtAddReal_val, wtAddReal_cost, wtLt_cost,
      List.length_cons]
    by_cases hlt : st.dist u + (G.w e : WithTop ℝ) < st.dist (G.otherEnd u e)
    · simp only [wtLt_val_true hlt, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val,
        Comp.emitN_cost]
      have hrel := dijkstraRelaxEdge_inv hinv he
      set st1 := dijkstraRelaxEdge G u st e
      have hih := ih st1 hrel.1 hrest_adj
      refine ⟨hih.1, hih.2.1.trans hrel.2.1, fun w => (hih.2.2.1 w).trans (hrel.2.2.2.1 w),
        fun w hw => (hih.2.2.2.1 w (by rw [hrel.2.1]; exact hw)).trans (hrel.2.2.2.2.1 w hw),
        fun e' he' => ?_, by have := hih.2.2.2.2.2; omega⟩
      rcases List.mem_cons.mp he' with rfl | he''
      · have hu_eq : (dijkstraDenseRelax G u st1 rest).val.dist u = st1.dist u :=
          hih.2.2.2.1 u (by rw [hrel.2.1]; exact hinv.u_settled)
        rw [hu_eq]
        exact (hih.2.2.1 _).trans hrel.2.2.2.2.2
      · exact hih.2.2.2.2.1 e' he''
    · simp only [wtLt_val_false hlt, Bool.false_eq_true, ↓reduceIte]
      have hih := ih st hinv hrest_adj
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, fun e' he' => ?_, by have := hih.2.2.2.2.2; omega⟩
      rcases List.mem_cons.mp he' with rfl | he''
      · have hu_eq : (dijkstraDenseRelax G u st rest).val.dist u = st.dist u :=
          hih.2.2.2.1 u hinv.u_settled
        rw [hu_eq]
        exact (hih.2.2.1 _).trans (le_of_not_gt hlt)
      · exact hih.2.2.2.2.1 e' he''

private def dijkstraRemEdges (G : Multigraph) (st : DijkstraState G) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun v : Fin G.n => st.settled v = false), (G.adj u).length

/-- Main loop of dense-scan Dijkstra (`fuel` iterations, at most `G.n`). -/
private noncomputable def dijkstraDenseLoop (G : Multigraph) (R : WithTop ℝ) :
    ℕ → ℕ → DijkstraState G → Comp (DijkstraState G)
  | 0, _, st => Comp.pure st
  | fuel + 1, t, st =>
    Comp.bind (scanMinUnsettled G st none (List.finRange G.n)) fun mu =>
      match mu with
      | none => Comp.pure st
      | some u =>
        Comp.bind (wtLe (st.dist u) R) fun inRad =>
          if inRad then
            Comp.bind (Comp.emitN .arrayWrite 2 (dijkstraSettle G st u t)) fun st1 =>
              Comp.bind (dijkstraDenseRelax G u st1 (G.adj u)) fun st2 =>
                dijkstraDenseLoop G R fuel (t + 1) st2
          else Comp.pure st

private theorem dijkstraDenseLoop_spec (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ) :
    ∀ fuel t (st : DijkstraState G),
      DijkstraInv G s R t st →
      G.n - t ≤ fuel →
      let stf := (dijkstraDenseLoop G R fuel t st).val
      (∃ tf, DijkstraInv G s R tf stf) ∧
      (∀ w, stf.settled w = false → stf.dist w = ⊤ ∨ R < stf.dist w) ∧
      (dijkstraDenseLoop G R fuel t st).cost + 5 * dijkstraRemEdges G stf ≤
        fuel * (2 * G.n + 3) + 5 * dijkstraRemEdges G st := by
  intro fuel
  induction fuel with
  | zero =>
    intro t st hinv hfuel
    have ht_eq : t = G.n := by
      have hle : t ≤ G.n := by
        rw [← hinv.settled_card]
        calc _ ≤ (Finset.univ : Finset (Fin G.n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = G.n := by simp
      omega
    have hall_set : ∀ w : Fin G.n, st.settled w = true := by
      intro w
      have hsub : (Finset.univ.filter fun v : Fin G.n => st.settled v = true) = Finset.univ := by
        apply Finset.eq_univ_of_card; rw [hinv.settled_card, ht_eq]; simp
      have : w ∈ Finset.univ.filter (fun v : Fin G.n => st.settled v = true) := by
        rw [hsub]; exact Finset.mem_univ w
      exact (Finset.mem_filter.mp this).2
    simp only [dijkstraDenseLoop, Comp.pure_val, Comp.pure_cost]
    exact ⟨⟨t, hinv⟩, fun w hw => by rw [hall_set w] at hw; exact Bool.noConfusion hw, by omega⟩
  | succ fuel ih =>
    intro t st hinv hfuel
    unfold dijkstraDenseLoop
    simp only [Comp.bind_val', Comp.bind_cost']
    have hscan := scanMinUnsettled_spec G st (List.finRange G.n) none (fun _ h => by simp at h)
    have hscan_cost : (scanMinUnsettled G st none (List.finRange G.n)).cost ≤ 2 * G.n := by
      have := hscan.2; rwa [List.length_finRange] at this
    cases hmu : (scanMinUnsettled G st none (List.finRange G.n)).val with
    | none =>
      have hspec := hscan.1; rw [hmu] at hspec
      simp only [Comp.pure_val, Comp.pure_cost]
      refine ⟨⟨t, hinv⟩, fun w hw => Or.inl (hspec.2 w (List.mem_finRange w) hw), ?_⟩
      have : (fuel + 1) * (2 * G.n + 3) = fuel * (2 * G.n + 3) + (2 * G.n + 3) := by ring
      omega
    | some u =>
      have hspec := hscan.1; rw [hmu] at hspec
      obtain ⟨hu_un, hu_fin, _, hu_min⟩ := hspec
      simp only [wtLe, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      by_cases hinR : st.dist u ≤ R
      · simp only [decide_eq_true hinR, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
          Comp.emitN_val, Comp.emitN_cost]
        have hpre := dijkstraSettle_inv hinv hu_un hu_fin hinR (fun w hw => hu_min w (List.mem_finRange w) hw)
        set st1 := dijkstraSettle G st u t
        have hrel := dijkstraDenseRelax_spec (G.adj u) st1 hpre (fun _ h => h)
        set st2 := (dijkstraDenseRelax G u st1 (G.adj u)).val
        have hinv2 : DijkstraInv G s R (t + 1) st2 := by
          refine ⟨hrel.1.dist_s, hrel.1.dist_ge, hrel.1.settled_exact, ?_,
            hrel.1.step_lt, hrel.1.settled_card, hrel.1.source_settled_of_pos,
            hrel.1.source_step0, hrel.1.parent_s, hrel.1.parent_some, hrel.1.parent_inv⟩
          intro a ha e he
          by_cases hau : a = u
          · rw [hau] at he ⊢; exact hrel.2.2.2.2.1 e he
          · exact hrel.1.settled_relaxed_ne a ha hau e he
        have hrem_drop : dijkstraRemEdges G st2 + (G.adj u).length = dijkstraRemEdges G st := by
          unfold dijkstraRemEdges
          have hset2 : st2.settled = Function.update st.settled u true := hrel.2.1
          have hfilt : (Finset.univ.filter fun v : Fin G.n => st.settled v = false) =
              insert u (Finset.univ.filter fun v : Fin G.n => st2.settled v = false) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hset2]
            by_cases hvu : v = u
            · rw [hvu]; simp [hu_un]
            · simp [hvu, Function.update_of_ne hvu]
          have hnot : u ∉ Finset.univ.filter (fun v : Fin G.n => st2.settled v = false) := by
            simp [hset2]
          rw [hfilt, Finset.sum_insert hnot, add_comm]
        have hih := ih (t + 1) st2 hinv2 (by omega)
        refine ⟨hih.1, hih.2.1, ?_⟩
        have hcost_rel := hrel.2.2.2.2.2
        have hcost_ih := hih.2.2
        have hmul : (fuel + 1) * (2 * G.n + 3) = fuel * (2 * G.n + 3) + (2 * G.n + 3) := by ring
        omega
      · simp only [decide_eq_false hinR, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
        refine ⟨⟨t, hinv⟩, fun w hw => Or.inr (lt_of_lt_of_le (lt_of_not_ge hinR) (hu_min w (List.mem_finRange w) hw)), ?_⟩
        have hmul : (fuel + 1) * (2 * G.n + 3) = fuel * (2 * G.n + 3) + (2 * G.n + 3) := by ring
        omega

/-- Dense array-scan Dijkstra with radius cutoff `R : WithTop ℝ`, costing `O(n^2 + m)`. -/
noncomputable def dijkstraDenseRadius (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ) :
    Comp (DijkstraResult G) :=
  Comp.bind (Comp.emitN .arrayWrite (4 * G.n + 1) (dijkstraInitState G s)) fun st0 =>
    Comp.bind (dijkstraDenseLoop G R G.n 0 st0) fun stf =>
      Comp.pure ⟨stf.settled, stf.dist, stf.parent⟩

/-- **Radius-Cutoff Correctness for Dense Dijkstra (Lemma 3.2)**:
Settles exactly the reachable vertices at distance `≤ R`, each at its true distance. -/
theorem dijkstraDenseRadius_correct (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ) :
    let res := (dijkstraDenseRadius G s R).val
    (∀ v, res.settled v = true ↔ G.Reachable s v ∧ G.dist s v ≤ R) ∧
    (∀ v, res.settled v = true → res.distOut v = G.dist s v) ∧
    (∀ v, G.dist s v ≤ res.distOut v) := by
  have hloop := dijkstraDenseLoop_spec G s R G.n 0 (dijkstraInitState G s)
    (dijkstraInitState_inv G s R) (by omega)
  obtain ⟨tf, hinvf⟩ := hloop.1
  unfold dijkstraDenseRadius
  simp only [Comp.bind_val', Comp.emitN_val, Comp.pure_val]
  exact dijkstra_term_radius hinvf hloop.2.1

theorem dijkstraDenseRadius_cost (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ) :
    (dijkstraDenseRadius G s R).cost ≤ 10 * (G.n ^ 2 + G.m + G.n) := by
  have hloop := dijkstraDenseLoop_spec G s R G.n 0 (dijkstraInitState G s)
    (dijkstraInitState_inv G s R) (by omega)
  have hrem0 : dijkstraRemEdges G (dijkstraInitState G s) ≤ 2 * G.m := by
    unfold dijkstraRemEdges
    calc _ ≤ ∑ u : Fin G.n, (G.adj u).length :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ 2 * G.m := G.adj_sum_len
  have hn_pos : 1 ≤ G.n := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ s))
  unfold dijkstraDenseRadius
  simp only [Comp.bind_cost', Comp.bind_val', Comp.emitN_cost, Comp.emitN_val, Comp.pure_cost]
  have hcost := hloop.2.2
  nlinarith

/-- Full dense array-scan Dijkstra (`R = ⊤`) returning `G.SSSPOutput s` with exact
distances and a valid `IsShortestPathTree G s`, for Section 8's bounded-size branch. -/
noncomputable def dijkstraDense (G : Multigraph) (s : Fin G.n) : Comp (G.SSSPOutput s) :=
  Comp.bind (dijkstraDenseRadius G s ⊤) fun res =>
    Comp.pure ⟨res.distOut, res.parent⟩

/-- **Dense Dijkstra Correctness (Lemma 3.2)**: exact shortest-path distances and
a valid `IsShortestPathTree G s`. -/
theorem dijkstraDense_correct (G : Multigraph) (s : Fin G.n) :
    (dijkstraDense G s).val.IsCorrect := by
  have hloop := dijkstraDenseLoop_spec G s ⊤ G.n 0 (dijkstraInitState G s)
    (dijkstraInitState_inv G s ⊤) (by omega)
  obtain ⟨tf, hinvf⟩ := hloop.1
  have hstop : ∀ w, (dijkstraDenseLoop G ⊤ G.n 0 (dijkstraInitState G s)).val.settled w = false →
      (dijkstraDenseLoop G ⊤ G.n 0 (dijkstraInitState G s)).val.dist w = ⊤ := by
    intro w hw
    rcases hloop.2.1 w hw with htop | hgt
    · exact htop
    · exact absurd hgt (not_lt_of_ge le_top)
  unfold dijkstraDense dijkstraDenseRadius
  simp only [Comp.bind_val', Comp.emitN_val, Comp.pure_val]
  exact dijkstra_term_full hinvf hstop

/-- **Dense Dijkstra Cost Bound (Lemma 3.2)**: `O(n^2 + m)` elementary operations. -/
theorem dijkstraDense_cost (G : Multigraph) (s : Fin G.n) :
    (dijkstraDense G s).cost ≤ 10 * (G.n ^ 2 + G.m + G.n) := by
  unfold dijkstraDense
  simp only [Comp.bind_cost', Comp.pure_cost, add_zero]
  exact dijkstraDenseRadius_cost G s ⊤

end DijkstraDense

/-! ### Binary-Heap Dijkstra (`dijkstraHeapRadius` and `dijkstraHeap`) -/

section DijkstraHeap

open Classical

/-- Coupling invariant between Dijkstra's state and the indexed binary min-heap:
the heap stores precisely the unsettled vertices with finite tentative distance,
keyed by their exact tentative distance. -/
private structure HeapCoupled (G : Multigraph) (st : DijkstraState G)
    (h : BinaryMinHeap G.n) : Prop where
  heap_inv : HeapInv h
  mem_iff : ∀ v : Fin G.n, (h.pos v).isSome ↔ st.settled v = false ∧ st.dist v ≠ ⊤
  key_eq : ∀ (v : Fin G.n) (i : ℕ), h.pos v = some i → st.dist v = (h.key i : WithTop ℝ)

/-- Relax incident edges of `u`, updating both `st` and the binary min-heap `h`. -/
private noncomputable def dijkstraHeapRelax (G : Multigraph) (u : Fin G.n)
    (st : DijkstraState G) (h : BinaryMinHeap G.n) :
    List (Fin G.m) → Comp (DijkstraState G × BinaryMinHeap G.n)
  | [] => Comp.pure (st, h)
  | e :: es =>
    Comp.bind (wtAddReal (st.dist u) (G.w e)) fun cand =>
      let v := G.otherEnd u e
      Comp.bind (wtLt cand (st.dist v)) fun better =>
        if better then
          Comp.bind (Comp.emitN .arrayWrite 3 (dijkstraRelaxEdge G u st e)) fun st1 =>
            let candR : ℝ := cand.untopD 0
            Comp.bind (Comp.emit .arrayRead (h.pos v)) fun pv =>
              Comp.bind
                (match pv with
                 | none => heapInsert h v candR
                 | some _ => heapDecreaseKey h v candR) fun h1 =>
                dijkstraHeapRelax G u st1 h1 es
        else
          dijkstraHeapRelax G u st h es

private theorem dijkstraHeapRelax_spec {G : Multigraph} {s : Fin G.n} {R : WithTop ℝ}
    {t : ℕ} {u : Fin G.n} :
    ∀ (es : List (Fin G.m)) (st : DijkstraState G) (h : BinaryMinHeap G.n),
      DijkstraPreRelaxInv G s R t u st →
      HeapCoupled G st h →
      (∀ e ∈ es, e ∈ G.adj u) →
      let res := (dijkstraHeapRelax G u st h es).val
      DijkstraPreRelaxInv G s R t u res.1 ∧
      HeapCoupled G res.1 res.2 ∧
      res.1.settled = st.settled ∧
      (∀ w, res.1.dist w ≤ st.dist w) ∧
      (∀ w, st.settled w = true → res.1.dist w = st.dist w) ∧
      (∀ e ∈ es, res.1.dist (G.otherEnd u e) ≤ res.1.dist u + (G.w e : WithTop ℝ)) ∧
      (dijkstraHeapRelax G u st h es).cost ≤ es.length * (7 * (Nat.log 2 (G.n + 1) + 1) + 10) := by
  intro es
  induction es with
  | nil =>
    intro st h hinv hc _
    simp only [dijkstraHeapRelax, Comp.pure_val, Comp.pure_cost, List.length_nil, zero_mul]
    exact ⟨hinv, hc, trivial, fun _ => le_refl _, fun _ _ => trivial,
      fun _ h => absurd h List.not_mem_nil, by omega⟩
  | cons e rest ih =>
    intro st h hinv hc hes
    have he : e ∈ G.adj u := hes e (List.mem_cons_self ..)
    have hrest_adj : ∀ e' ∈ rest, e' ∈ G.adj u := fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    set v := G.otherEnd u e
    set cand := st.dist u + (G.w e : WithTop ℝ)
    unfold dijkstraHeapRelax
    simp only [Comp.bind_val', Comp.bind_cost', wtAddReal_val, wtAddReal_cost, wtLt_cost,
      List.length_cons]
    by_cases hlt : st.dist u + (G.w e : WithTop ℝ) < st.dist (G.otherEnd u e)
    · simp only [wtLt_val_true hlt, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val,
        Comp.emitN_cost, Comp.emit_val, Comp.emit_cost]
      have hrel := dijkstraRelaxEdge_inv hinv he
      set st1 := dijkstraRelaxEdge G u st e
      have hst1_dist : ∀ w, st1.dist w = if w = v then cand else st.dist w := by
        intro w; dsimp only [st1, dijkstraRelaxEdge]; rw [if_pos hlt]
        by_cases hwv : w = v <;> simp [hwv, cand, v]
      have hv_un : st.settled v = false := by
        by_contra hvs
        have hvt : st.settled v = true := by cases h' : st.settled v <;> simp_all
        have := hrel.2.2.2.2.1 v hvt
        rw [hst1_dist v, if_pos rfl] at this
        exact ne_of_lt hlt this
      have hcand_fin : cand ≠ ⊤ := by
        obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp (hinv.settled_exact u hinv.u_settled).2.1
        dsimp only [cand]; rw [← hdu, ← WithTop.coe_add]; exact WithTop.coe_ne_top
      have hcandR : ((cand.untopD 0 : ℝ) : WithTop ℝ) = cand := by
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hcand_fin
        rw [← hr]; rfl
      set candR := cand.untopD 0
      cases hpv : h.pos v with
      | none =>
        dsimp only
        have hins := heapInsert_spec hc.heap_inv hpv candR
        set h1 := (heapInsert h v candR).val
        have hc1 : HeapCoupled G st1 h1 := by
          refine ⟨hins.1, fun w => ?_, fun w i hwi => ?_⟩
          · rw [hins.2.2.1 w, hc.mem_iff w, hrel.2.1, hst1_dist w]
            by_cases hwv : w = v
            · subst hwv; simp [hv_un, hcand_fin]
            · simp [hwv]
          · rcases hins.2.2.2.1 w i hwi with ⟨rfl, hki⟩ | ⟨hwv, j, hj, hki⟩
            · rw [hst1_dist v, if_pos rfl, hki, hcandR]
            · rw [hst1_dist w, if_neg hwv, hki]; exact hc.key_eq w j hj
        have hih := ih st1 h1 hrel.1 hc1 hrest_adj
        refine ⟨hih.1, hih.2.1, hih.2.2.1.trans hrel.2.1,
          fun w => (hih.2.2.2.1 w).trans (hrel.2.2.2.1 w),
          fun w hw => (hih.2.2.2.2.1 w (by rw [hrel.2.1]; exact hw)).trans (hrel.2.2.2.2.1 w hw),
          fun e' he' => ?_, ?_⟩
        · rcases List.mem_cons.mp he' with rfl | he''
          · have hu_eq := hih.2.2.2.2.1 u (by rw [hrel.2.1]; exact hinv.u_settled)
            rw [hu_eq]; exact (hih.2.2.2.1 _).trans hrel.2.2.2.2.2
          · exact hih.2.2.2.2.2.1 e' he''
        · have hc_ins := hins.2.2.2.2
          have hc_ih := hih.2.2.2.2.2.2
          dsimp only [v] at hc_ins
          have hmul : (rest.length + 1) * (7 * (Nat.log 2 (G.n + 1) + 1) + 10) =
              rest.length * (7 * (Nat.log 2 (G.n + 1) + 1) + 10) +
              (7 * (Nat.log 2 (G.n + 1) + 1) + 10) := by ring
          omega
      | some iv =>
        dsimp only
        have hkey_iv : st.dist v = (h.key iv : WithTop ℝ) := hc.key_eq v iv hpv
        have hle_iv : candR ≤ h.key iv := by
          have : (candR : WithTop ℝ) < (h.key iv : WithTop ℝ) := by rw [hcandR, ← hkey_iv]; exact hlt
          exact le_of_lt (WithTop.coe_lt_coe.mp this)
        have hdec := heapDecreaseKey_spec hc.heap_inv hpv hle_iv
        set h1 := (heapDecreaseKey h v candR).val
        have hc1 : HeapCoupled G st1 h1 := by
          refine ⟨hdec.1, fun w => ?_, fun w i hwi => ?_⟩
          · rw [hdec.2.2.1 w, hc.mem_iff w, hrel.2.1, hst1_dist w]
            by_cases hwv : w = v
            · subst hwv; simp [hv_un, hcand_fin, hkey_iv]
            · simp [hwv]
          · rcases hdec.2.2.2.1 w i hwi with ⟨rfl, hki⟩ | ⟨hwv, j, hj, hki⟩
            · rw [hst1_dist v, if_pos rfl, hki, hcandR]
            · rw [hst1_dist w, if_neg hwv, hki]; exact hc.key_eq w j hj
        have hih := ih st1 h1 hrel.1 hc1 hrest_adj
        refine ⟨hih.1, hih.2.1, hih.2.2.1.trans hrel.2.1,
          fun w => (hih.2.2.2.1 w).trans (hrel.2.2.2.1 w),
          fun w hw => (hih.2.2.2.2.1 w (by rw [hrel.2.1]; exact hw)).trans (hrel.2.2.2.2.1 w hw),
          fun e' he' => ?_, ?_⟩
        · rcases List.mem_cons.mp he' with rfl | he''
          · have hu_eq := hih.2.2.2.2.1 u (by rw [hrel.2.1]; exact hinv.u_settled)
            rw [hu_eq]; exact (hih.2.2.2.1 _).trans hrel.2.2.2.2.2
          · exact hih.2.2.2.2.2.1 e' he''
        · have hc_dec := hdec.2.2.2.2
          have hc_ih := hih.2.2.2.2.2.2
          dsimp only [v] at hc_dec
          have hmul : (rest.length + 1) * (7 * (Nat.log 2 (G.n + 1) + 1) + 10) =
              rest.length * (7 * (Nat.log 2 (G.n + 1) + 1) + 10) +
              (7 * (Nat.log 2 (G.n + 1) + 1) + 10) := by ring
          omega
    · simp only [wtLt_val_false hlt, Bool.false_eq_true, ↓reduceIte]
      have hih := ih st h hinv hc hrest_adj
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, fun e' he' => ?_, ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he''
        · have hu_eq := hih.2.2.2.2.1 u hinv.u_settled
          rw [hu_eq]; exact (hih.2.2.2.1 _).trans (le_of_not_gt hlt)
        · exact hih.2.2.2.2.2.1 e' he''
      · have hc_ih := hih.2.2.2.2.2.2
        have hmul : (rest.length + 1) * (7 * (Nat.log 2 (G.n + 1) + 1) + 10) =
            rest.length * (7 * (Nat.log 2 (G.n + 1) + 1) + 10) +
            (7 * (Nat.log 2 (G.n + 1) + 1) + 10) := by ring
        omega

/-- Main loop of binary-heap Dijkstra (`fuel` iterations, at most `G.n`). -/
private noncomputable def dijkstraHeapLoop (G : Multigraph) (R : WithTop ℝ) :
    ℕ → ℕ → DijkstraState G → BinaryMinHeap G.n → Comp (DijkstraState G)
  | 0, _, st, _ => Comp.pure st
  | fuel + 1, t, st, h =>
    Comp.bind (heapExtractMin h) fun res =>
      match res.1 with
      | none => Comp.pure st
      | some (u, du) =>
        Comp.bind (wtLe (du : WithTop ℝ) R) fun inRad =>
          if inRad then
            Comp.bind (Comp.emitN .arrayWrite 2 (dijkstraSettle G st u t)) fun st1 =>
              Comp.bind (dijkstraHeapRelax G u st1 res.2 (G.adj u)) fun res2 =>
                dijkstraHeapLoop G R fuel (t + 1) res2.1 res2.2
          else Comp.pure st

private theorem dijkstraHeapLoop_spec (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ) :
    ∀ fuel t (st : DijkstraState G) (h : BinaryMinHeap G.n),
      DijkstraInv G s R t st →
      HeapCoupled G st h →
      G.n - t ≤ fuel →
      let stf := (dijkstraHeapLoop G R fuel t st h).val
      (∃ tf, DijkstraInv G s R tf stf) ∧
      (∀ w, stf.settled w = false → stf.dist w = ⊤ ∨ R < stf.dist w) ∧
      (dijkstraHeapLoop G R fuel t st h).cost +
          dijkstraRemEdges G stf * (7 * (Nat.log 2 (G.n + 1) + 1) + 10) ≤
        fuel * (8 * (Nat.log 2 (G.n + 1) + 1) + 12) +
          dijkstraRemEdges G st * (7 * (Nat.log 2 (G.n + 1) + 1) + 10) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t st h hinv _ hfuel
    have ht_eq : t = G.n := by
      have hle : t ≤ G.n := by
        rw [← hinv.settled_card]
        calc _ ≤ (Finset.univ : Finset (Fin G.n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = G.n := by simp
      omega
    have hall_set : ∀ w : Fin G.n, st.settled w = true := by
      intro w
      have hsub : (Finset.univ.filter fun v : Fin G.n => st.settled v = true) = Finset.univ := by
        apply Finset.eq_univ_of_card; rw [hinv.settled_card, ht_eq]; simp
      have hw : w ∈ Finset.univ.filter (fun v : Fin G.n => st.settled v = true) := by
        rw [hsub]; exact Finset.mem_univ w
      exact (Finset.mem_filter.mp hw).2
    simp only [dijkstraHeapLoop, Comp.pure_val, Comp.pure_cost]
    exact ⟨⟨t, hinv⟩, fun w hw => by rw [hall_set w] at hw; exact Bool.noConfusion hw, by omega⟩
  | succ fuel ih =>
    intro t st h hinv hc hfuel
    unfold dijkstraHeapLoop
    simp only [Comp.bind_val', Comp.bind_cost']
    have hext := heapExtractMin_spec hc.heap_inv
    set h' := (heapExtractMin h).val.2
    cases htop : (heapExtractMin h).val.1 with
    | none =>
      have hspec := hext.2.1; rw [htop] at hspec
      simp only [Comp.pure_val, Comp.pure_cost]
      refine ⟨⟨t, hinv⟩, fun w hw => Or.inl ?_, ?_⟩
      · by_contra hfin
        have hs : (h.pos w).isSome := (hc.mem_iff w).mpr ⟨hw, hfin⟩
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
        have hlt := (hc.heap_inv.pos_vert w i hi).1
        rw [hspec.1] at hlt; exact Nat.not_lt_zero _ hlt
      · have hc_ext := hext.2.2
        have hmul : (fuel + 1) * (8 * (Nat.log 2 (G.n + 1) + 1) + 12) =
            fuel * (8 * (Nat.log 2 (G.n + 1) + 1) + 12) +
            (8 * (Nat.log 2 (G.n + 1) + 1) + 12) := by ring
        omega
    | some p =>
      rcases p with ⟨u, du⟩
      have hspec := hext.2.1; rw [htop] at hspec
      obtain ⟨_, hu_pos0, hkey0, hmin_all, _, hu_none', hpos_iff', hkey_eq'⟩ := hspec
      have ⟨hu_un, hu_fin⟩ : st.settled u = false ∧ st.dist u ≠ ⊤ :=
        (hc.mem_iff u).mp (by simp [hu_pos0])
      have hu_dist : st.dist u = (du : WithTop ℝ) := by
        rw [← hkey0]; exact hc.key_eq u 0 hu_pos0
      have hu_min : ∀ w, st.settled w = false → st.dist u ≤ st.dist w := by
        intro w hw
        by_cases hwf : st.dist w = ⊤
        · rw [hwf]; exact le_top
        · obtain ⟨iw, hiw⟩ := Option.isSome_iff_exists.mp ((hc.mem_iff w).mpr ⟨hw, hwf⟩)
          rw [hu_dist, hc.key_eq w iw hiw]
          exact WithTop.coe_le_coe.mpr (hmin_all w iw hiw)
      simp only [wtLe, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      by_cases hinR : (du : WithTop ℝ) ≤ R
      · simp only [decide_eq_true hinR, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
          Comp.emitN_val, Comp.emitN_cost]
        have hu_leR : st.dist u ≤ R := hu_dist ▸ hinR
        have hpre := dijkstraSettle_inv hinv hu_un hu_fin hu_leR hu_min
        set st1 := dijkstraSettle G st u t
        have hc1 : HeapCoupled G st1 h' := by
          refine ⟨hext.1, fun w => ?_, fun w i hwi => ?_⟩
          · by_cases hwu : w = u
            · rw [hwu, show h'.pos u = none from hu_none']; simp [st1, dijkstraSettle]
            · rw [hpos_iff' w hwu, hc.mem_iff w]
              simp [st1, dijkstraSettle, Function.update_of_ne hwu]
          · obtain ⟨hwu, j, hj, hki⟩ := hkey_eq' w i hwi
            rw [hki]; exact hc.key_eq w j hj
        have hrel := dijkstraHeapRelax_spec (G.adj u) st1 h' hpre hc1 (fun _ h => h)
        set st2 := (dijkstraHeapRelax G u st1 h' (G.adj u)).val.1
        set h2 := (dijkstraHeapRelax G u st1 h' (G.adj u)).val.2
        have hinv2 : DijkstraInv G s R (t + 1) st2 := by
          refine ⟨hrel.1.dist_s, hrel.1.dist_ge, hrel.1.settled_exact, ?_,
            hrel.1.step_lt, hrel.1.settled_card, hrel.1.source_settled_of_pos,
            hrel.1.source_step0, hrel.1.parent_s, hrel.1.parent_some, hrel.1.parent_inv⟩
          intro a ha e he
          by_cases hau : a = u
          · rw [hau] at he ⊢; exact hrel.2.2.2.2.2.1 e he
          · exact hrel.1.settled_relaxed_ne a ha hau e he
        have hrem_drop : dijkstraRemEdges G st2 + (G.adj u).length = dijkstraRemEdges G st := by
          unfold dijkstraRemEdges
          have hset2 : st2.settled = Function.update st.settled u true := hrel.2.2.1
          have hfilt : (Finset.univ.filter fun v : Fin G.n => st.settled v = false) =
              insert u (Finset.univ.filter fun v : Fin G.n => st2.settled v = false) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hset2]
            by_cases hvu : v = u
            · rw [hvu]; simp [hu_un]
            · simp [hvu, Function.update_of_ne hvu]
          have hnot : u ∉ Finset.univ.filter (fun v : Fin G.n => st2.settled v = false) := by
            simp [hset2]
          rw [hfilt, Finset.sum_insert hnot, add_comm]
        have hih := ih (t + 1) st2 h2 hinv2 hrel.2.1 (by omega)
        refine ⟨hih.1, hih.2.1, ?_⟩
        have hc_ext := hext.2.2
        have hc_rel := hrel.2.2.2.2.2.2
        have hc_ih := hih.2.2
        set A := 7 * (Nat.log 2 (G.n + 1) + 1) + 10
        set B := 8 * (Nat.log 2 (G.n + 1) + 1) + 12
        have hmul1 : (fuel + 1) * B = fuel * B + B := by ring
        have hmul2 : dijkstraRemEdges G st * A = dijkstraRemEdges G st2 * A + (G.adj u).length * A := by
          rw [← hrem_drop]; ring
        omega
      · simp only [decide_eq_false hinR, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
        refine ⟨⟨t, hinv⟩, fun w hw => Or.inr (lt_of_lt_of_le (lt_of_not_ge (hu_dist ▸ hinR)) (hu_min w hw)), ?_⟩
        have hc_ext := hext.2.2
        have hmul : (fuel + 1) * (8 * (Nat.log 2 (G.n + 1) + 1) + 12) =
            fuel * (8 * (Nat.log 2 (G.n + 1) + 1) + 12) +
            (8 * (Nat.log 2 (G.n + 1) + 1) + 12) := by ring
        omega

/-- Binary-heap Dijkstra with radius cutoff `R : WithTop ℝ`, costing
`O((n + m) * (1 + log(n + 1)))` elementary operations. -/
noncomputable def dijkstraHeapRadius (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ) :
    Comp (DijkstraResult G) :=
  Comp.bind (Comp.emitN .arrayWrite (4 * G.n + 1) (dijkstraInitState G s)) fun st0 =>
    Comp.bind (heapInsert (heapEmpty G.n) s 0) fun h0 =>
      Comp.bind (dijkstraHeapLoop G R G.n 0 st0 h0) fun stf =>
        Comp.pure ⟨stf.settled, stf.dist, stf.parent⟩

private theorem dijkstraHeap_init_coupled (G : Multigraph) (s : Fin G.n) :
    HeapCoupled G (dijkstraInitState G s) (heapInsert (heapEmpty G.n) s 0).val := by
  have hins := heapInsert_spec (heapEmpty_inv G.n) (v := s) rfl 0
  refine ⟨hins.1, fun v => ?_, fun v i hvi => ?_⟩
  · rw [hins.2.2.1 v]
    by_cases hvs : v = s
    · subst hvs; simp [dijkstraInitState, heapEmpty]
    · simp [dijkstraInitState, heapEmpty, Function.update_of_ne hvs, hvs]
  · rcases hins.2.2.2.1 v i hvi with ⟨rfl, hki⟩ | ⟨_, _, hj, _⟩
    · simp [dijkstraInitState, hki]
    · simp [heapEmpty] at hj

/-- **Radius-Cutoff Correctness for Binary-Heap Dijkstra (Lemma 3.2)**:
Settles exactly the reachable vertices at distance `≤ R`, each at its true distance. -/
theorem dijkstraHeapRadius_correct (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ) :
    let res := (dijkstraHeapRadius G s R).val
    (∀ v, res.settled v = true ↔ G.Reachable s v ∧ G.dist s v ≤ R) ∧
    (∀ v, res.settled v = true → res.distOut v = G.dist s v) ∧
    (∀ v, G.dist s v ≤ res.distOut v) := by
  have hloop := dijkstraHeapLoop_spec G s R G.n 0 (dijkstraInitState G s)
    (heapInsert (heapEmpty G.n) s 0).val (dijkstraInitState_inv G s R)
    (dijkstraHeap_init_coupled G s) (by omega)
  obtain ⟨tf, hinvf⟩ := hloop.1
  unfold dijkstraHeapRadius
  simp only [Comp.bind_val', Comp.emitN_val, Comp.pure_val]
  exact dijkstra_term_radius hinvf hloop.2.1

/-- **Binary-Heap Dijkstra Cost Bound (Lemma 3.2)**: `O((n + m) * (1 + log(n + 1)))`. -/
theorem dijkstraHeapRadius_cost_le (G : Multigraph) (s : Fin G.n) (R : WithTop ℝ) :
    ((dijkstraHeapRadius G s R).cost : ℝ) ≤
      36 * ((G.n : ℝ) + (G.m : ℝ)) * (1 + Real.logb 2 ((G.n : ℝ) + 1)) := by
  have hins := heapInsert_spec (heapEmpty_inv G.n) (v := s) rfl 0
  have hloop := dijkstraHeapLoop_spec G s R G.n 0 (dijkstraInitState G s)
    (heapInsert (heapEmpty G.n) s 0).val (dijkstraInitState_inv G s R)
    (dijkstraHeap_init_coupled G s) (by omega)
  have hrem0 : dijkstraRemEdges G (dijkstraInitState G s) ≤ 2 * G.m := by
    unfold dijkstraRemEdges
    calc _ ≤ ∑ u : Fin G.n, (G.adj u).length :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ 2 * G.m := G.adj_sum_len
  have hn_pos : 1 ≤ G.n := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ s))
  set lg := Nat.log 2 (G.n + 1)
  have hnat : (dijkstraHeapRadius G s R).cost ≤ 36 * (G.n + G.m) * (lg + 1) := by
    unfold dijkstraHeapRadius
    simp only [Comp.bind_cost', Comp.bind_val', Comp.emitN_cost, Comp.emitN_val, Comp.pure_cost]
    have h1 := hins.2.2.2.2
    have h2 := hloop.2.2
    have h3 : dijkstraRemEdges G (dijkstraInitState G s) * (7 * (lg + 1) + 10) ≤
        2 * G.m * (7 * (lg + 1) + 10) := Nat.mul_le_mul_right _ hrem0
    nlinarith
  have hcast : ((dijkstraHeapRadius G s R).cost : ℝ) ≤ 36 * ((G.n : ℝ) + (G.m : ℝ)) * ((lg : ℝ) + 1) := by
    exact_mod_cast hnat
  have hlog : (lg : ℝ) ≤ Real.logb 2 ((G.n : ℝ) + 1) := natLog_le_realLogb G.n
  have hnm_nn : (0 : ℝ) ≤ (G.n : ℝ) + (G.m : ℝ) := by positivity
  nlinarith

/-- Full binary-heap Dijkstra (`R = ⊤`) returning `G.SSSPOutput s` with exact
distances and a valid `IsShortestPathTree G s`. -/
noncomputable def dijkstraHeap (G : Multigraph) (s : Fin G.n) : Comp (G.SSSPOutput s) :=
  Comp.bind (dijkstraHeapRadius G s ⊤) fun res =>
    Comp.pure ⟨res.distOut, res.parent⟩

theorem dijkstraHeap_correct (G : Multigraph) (s : Fin G.n) :
    (dijkstraHeap G s).val.IsCorrect := by
  have hloop := dijkstraHeapLoop_spec G s ⊤ G.n 0 (dijkstraInitState G s)
    (heapInsert (heapEmpty G.n) s 0).val (dijkstraInitState_inv G s ⊤)
    (dijkstraHeap_init_coupled G s) (by omega)
  obtain ⟨tf, hinvf⟩ := hloop.1
  have hstop : ∀ w, (dijkstraHeapLoop G ⊤ G.n 0 (dijkstraInitState G s)
      (heapInsert (heapEmpty G.n) s 0).val).val.settled w = false →
      (dijkstraHeapLoop G ⊤ G.n 0 (dijkstraInitState G s)
      (heapInsert (heapEmpty G.n) s 0).val).val.dist w = ⊤ := by
    intro w hw
    rcases hloop.2.1 w hw with htop | hgt
    · exact htop
    · exact absurd hgt (not_lt_of_ge le_top)
  unfold dijkstraHeap dijkstraHeapRadius
  simp only [Comp.bind_val', Comp.emitN_val, Comp.pure_val]
  exact dijkstra_term_full hinvf hstop

theorem dijkstraHeap_cost_le (G : Multigraph) (s : Fin G.n) :
    ((dijkstraHeap G s).cost : ℝ) ≤
      36 * ((G.n : ℝ) + (G.m : ℝ)) * (1 + Real.logb 2 ((G.n : ℝ) + 1)) := by
  have h : (dijkstraHeap G s).cost = (dijkstraHeapRadius G s ⊤).cost := by
    simp [dijkstraHeap]
  rw [h]
  exact dijkstraHeapRadius_cost_le G s ⊤

end DijkstraHeap

/-! ### Directed Nonnegative-Weighted Graph Dijkstra (`WeightedDigraph`) -/

section DirectedDijkstra

open Classical

/-- A directed graph on `k` vertices and at most `l` nonnegative-weighted arcs. -/
structure WeightedDigraph where
  k : ℕ
  l : ℕ
  adj : Fin k → List (Fin k × ℝ)
  w_nonneg : ∀ x p, p ∈ adj x → 0 ≤ p.2
  adj_sum_len : (∑ x : Fin k, (adj x).length) ≤ l

namespace WeightedDigraph

/-- A directed walk in a `WeightedDigraph`. -/
inductive Walk (G : WeightedDigraph) : Fin G.k → Fin G.k → Type
  | nil (x : Fin G.k) : Walk G x x
  | cons {x y z : Fin G.k} (w : ℝ) (h : (y, w) ∈ G.adj x) (rest : Walk G y z) : Walk G x z

def Walk.len {G : WeightedDigraph} : ∀ {x y : Fin G.k}, G.Walk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .cons w _ rest => w + rest.len

theorem Walk.len_nonneg {G : WeightedDigraph} : ∀ {x y : Fin G.k} (p : G.Walk x y), 0 ≤ p.len
  | _, _, .nil _ => le_refl 0
  | _, _, .cons _ h rest => add_nonneg (G.w_nonneg _ _ h) rest.len_nonneg

def Walk.support {G : WeightedDigraph} : ∀ {x y : Fin G.k}, G.Walk x y → List (Fin G.k)
  | _, _, .nil x => [x]
  | x, _, .cons _ _ rest => x :: rest.support

def Walk.suffixFrom {G : WeightedDigraph} :
    ∀ {x y : Fin G.k} (p : G.Walk x y) (z : Fin G.k), z ∈ p.support → G.Walk z y
  | x, _, .nil _, z, hz => by
    simp only [Walk.support, List.mem_singleton] at hz; subst hz; exact .nil z
  | x, _, .cons w h rest, z, hz =>
    if hzx : z = x then hzx ▸ .cons w h rest
    else rest.suffixFrom z ((List.mem_cons.mp hz).resolve_left hzx)

theorem Walk.suffixFrom_len_le {G : WeightedDigraph} :
    ∀ {x y : Fin G.k} (p : G.Walk x y) (z : Fin G.k) (hz : z ∈ p.support),
      (p.suffixFrom z hz).len ≤ p.len
  | x, _, .nil _, z, hz => by
    simp only [Walk.support, List.mem_singleton] at hz; subst hz; simp [Walk.suffixFrom]
  | x, _, .cons w h rest, z, hz => by
    unfold Walk.suffixFrom
    split_ifs with hzx
    · subst hzx; exact le_refl _
    · have ih := rest.suffixFrom_len_le z ((List.mem_cons.mp hz).resolve_left hzx)
      have hw := G.w_nonneg _ _ h
      simp only [Walk.len]; linarith

theorem Walk.suffixFrom_nodup {G : WeightedDigraph} :
    ∀ {x y : Fin G.k} (p : G.Walk x y) (z : Fin G.k) (hz : z ∈ p.support),
      p.support.Nodup → (p.suffixFrom z hz).support.Nodup
  | x, _, .nil _, z, hz, hn => by
    simp only [Walk.support, List.mem_singleton] at hz; subst hz; exact hn
  | x, _, .cons _ _ rest, z, hz, hn => by
    unfold Walk.suffixFrom
    split_ifs with hzx
    · subst hzx; exact hn
    · exact rest.suffixFrom_nodup z _ (List.nodup_cons.mp hn).2

def Walk.toPath {G : WeightedDigraph} :
    ∀ {x y : Fin G.k} (p : G.Walk x y), { q : G.Walk x y // q.support.Nodup ∧ q.len ≤ p.len }
  | _, _, .nil x => ⟨.nil x, List.nodup_singleton x, le_refl 0⟩
  | x, _, .cons w h rest =>
    let ⟨q, hn, hl⟩ := rest.toPath
    if hx : x ∈ q.support then
      ⟨q.suffixFrom x hx, q.suffixFrom_nodup x hx hn, by
        have := q.suffixFrom_len_le x hx; have := G.w_nonneg _ _ h; simp only [Walk.len]; linarith⟩
    else
      ⟨.cons w h q, List.nodup_cons.mpr ⟨hx, hn⟩, by simp only [Walk.len]; linarith⟩

/-- Directed reachability in `G`. -/
def Reachable (G : WeightedDigraph) (x y : Fin G.k) : Prop := Nonempty (G.Walk x y)

def Walk.arcList {G : WeightedDigraph} : ∀ {x y : Fin G.k}, G.Walk x y → List (Fin G.k × ℝ)
  | _, _, .nil _ => []
  | _, _, .cons (y := y) w _ rest => (y, w) :: rest.arcList

theorem Walk.len_eq_arcList_sum {G : WeightedDigraph} :
    ∀ {x y : Fin G.k} (p : G.Walk x y), p.len = (p.arcList.map Prod.snd).sum
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by simp [Walk.len, Walk.arcList, rest.len_eq_arcList_sum]

private theorem Walk.support_length {G : WeightedDigraph} :
    ∀ {x y : Fin G.k} (p : G.Walk x y), p.support.length = p.arcList.length + 1
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ rest => by
    simp only [Walk.support, Walk.arcList, List.length_cons, rest.support_length]

theorem Walk.arcList_len_lt {G : WeightedDigraph} {x y : Fin G.k} (p : G.Walk x y)
    (hn : p.support.Nodup) : p.arcList.length < G.k := by
  have hlen : p.support.length = p.arcList.length + 1 := p.support_length
  have hcard : p.support.length ≤ Fintype.card (Fin G.k) := hn.length_le_card
  rw [Fintype.card_fin, hlen] at hcard; omega

/-- Every reachable pair in a finite nonnegative `WeightedDigraph` admits a shortest walk. -/
theorem exists_geodesic (G : WeightedDigraph) {x y : Fin G.k} (hr : G.Reachable x y) :
    ∃ p : G.Walk x y, ∀ q : G.Walk x y, p.len ≤ q.len := by
  let allArcs : Finset (Fin G.k × ℝ) := Finset.univ.biUnion fun u : Fin G.k => (G.adj u).toFinset
  let validLists : Finset (List (Fin G.k × ℝ)) :=
    (Finset.range G.k).biUnion fun len =>
      (Fintype.piFinset fun _ : Fin len => allArcs).image fun f => List.ofFn f
  let realized : Finset (List (Fin G.k × ℝ)) :=
    validLists.filter fun ls => ∃ p : G.Walk x y, p.arcList = ls
  have hmem_arcs : ∀ {a b : Fin G.k} (r : G.Walk a b), ∀ e ∈ r.arcList, e ∈ allArcs := by
    intro a b r
    induction r with
    | nil _ => intro _ h; exact absurd h List.not_mem_nil
    | cons w h rest ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, List.mem_toFinset.mpr h⟩
      · exact ih e he'
  have hmem_valid : ∀ (r : G.Walk x y), r.support.Nodup → r.arcList ∈ realized := by
    intro r hn
    refine Finset.mem_filter.mpr ⟨?_, ⟨r, rfl⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨r.arcList.length, Finset.mem_range.mpr (r.arcList_len_lt hn), ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin r.arcList.length => r.arcList[i], ?_, List.ofFn_getElem⟩
    rw [Fintype.mem_piFinset]
    intro i; exact hmem_arcs r _ (List.getElem_mem i.isLt)
  have hne : realized.Nonempty := by
    obtain ⟨p0⟩ := hr
    let ⟨q, hn, _⟩ := p0.toPath
    exact ⟨q.arcList, hmem_valid q hn⟩
  obtain ⟨lmin, hlmin, hmin⟩ := realized.exists_min_image (fun ls => (ls.map Prod.snd).sum) hne
  obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp hlmin
  refine ⟨p, fun q => ?_⟩
  let ⟨q', hn, hql⟩ := q.toPath
  calc p.len = (lmin.map Prod.snd).sum := by rw [p.len_eq_arcList_sum, hp]
    _ ≤ (q'.arcList.map Prod.snd).sum := hmin q'.arcList (hmem_valid q' hn)
    _ = q'.len := q'.len_eq_arcList_sum.symm
    _ ≤ q.len := hql

/-- Exact directed shortest-path distance in `WithTop ℝ`. -/
noncomputable def dist (G : WeightedDigraph) (x y : Fin G.k) : WithTop ℝ :=
  if h : G.Reachable x y then ((G.exists_geodesic h).choose.len : ℝ) else ⊤

theorem dist_eq_coe_of_reachable (G : WeightedDigraph) {x y : Fin G.k} (h : G.Reachable x y) :
    ∃ d : ℝ, G.dist x y = (d : WithTop ℝ) ∧ 0 ≤ d ∧
      (∃ p : G.Walk x y, p.len = d) ∧ (∀ q : G.Walk x y, d ≤ q.len) :=
  ⟨(G.exists_geodesic h).choose.len, by simp [dist, h], (G.exists_geodesic h).choose.len_nonneg,
    ⟨_, rfl⟩, (G.exists_geodesic h).choose_spec⟩

theorem dist_eq_top_iff (G : WeightedDigraph) (x y : Fin G.k) :
    G.dist x y = ⊤ ↔ ¬ G.Reachable x y := by
  unfold dist; by_cases h : G.Reachable x y <;> simp [h]

theorem dist_self (G : WeightedDigraph) (x : Fin G.k) : G.dist x x = (0 : ℝ) := by
  obtain ⟨d, hd, hd0, _, hmin⟩ := G.dist_eq_coe_of_reachable ⟨.nil x⟩
  have hle : d ≤ 0 := hmin (.nil x)
  rw [hd]; congr; linarith

def Walk.append {G : WeightedDigraph} :
    ∀ {x y z : Fin G.k}, G.Walk x y → G.Walk y z → G.Walk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons w h r, q => .cons w h (r.append q)

theorem Walk.len_append {G : WeightedDigraph} :
    ∀ {x y z : Fin G.k} (p : G.Walk x y) (q : G.Walk y z), (p.append q).len = p.len + q.len
  | _, _, _, .nil _, q => by simp [Walk.append, Walk.len]
  | _, _, _, .cons w h r, q => by simp [Walk.append, Walk.len, r.len_append q, add_assoc]

theorem dist_le_add_arc (G : WeightedDigraph) {s x y : Fin G.k} {w : ℝ}
    (h : (y, w) ∈ G.adj x) : G.dist s y ≤ G.dist s x + (w : WithTop ℝ) := by
  by_cases hrx : G.Reachable s x
  · obtain ⟨dx, hdx, _, ⟨px, hpx⟩, _⟩ := G.dist_eq_coe_of_reachable hrx
    have hry : G.Reachable s y := ⟨px.append (.cons w h (.nil y))⟩
    obtain ⟨dy, hdy, _, _, hminy⟩ := G.dist_eq_coe_of_reachable hry
    rw [hdx, hdy, ← WithTop.coe_add]
    apply WithTop.coe_le_coe.mpr
    have hq := hminy (px.append (.cons w h (.nil y)))
    have hlen := px.len_append (.cons w h (.nil y))
    simp only [Walk.len, add_zero] at hlen
    linarith
  · rw [(G.dist_eq_top_iff s x).mpr hrx, top_add]; exact le_top

end WeightedDigraph

/-- Result of directed Dijkstra with radius cutoff `R`. -/
structure DigraphDijkstraResult (G : WeightedDigraph) where
  settled : Fin G.k → Bool
  distOut : Fin G.k → WithTop ℝ

private structure DigraphDState (G : WeightedDigraph) where
  settled : Fin G.k → Bool
  dist : Fin G.k → WithTop ℝ

private theorem digraph_walk_crossing (G : WeightedDigraph)
    (settled : Fin G.k → Bool) (dist : Fin G.k → WithTop ℝ)
    (hrel : ∀ u, settled u = true → ∀ p ∈ G.adj u, dist p.1 ≤ dist u + (p.2 : WithTop ℝ)) :
    ∀ {x y : Fin G.k} (p : G.Walk x y), settled y = false →
      ∃ w : Fin G.k, settled w = false ∧ dist w ≤ dist x + (p.len : WithTop ℝ) := by
  intro x y p
  induction p with
  | nil x => intro hx; exact ⟨x, hx, by simp [WeightedDigraph.Walk.len]⟩
  | cons w h rest ih =>
    rename_i x z y
    intro hy
    by_cases hx : settled x = true
    · obtain ⟨v, hv_un, hv_le⟩ := ih hy
      have hstep_le : dist z ≤ dist x + (w : WithTop ℝ) := hrel x hx (z, w) h
      refine ⟨v, hv_un, ?_⟩
      calc dist v ≤ dist z + (rest.len : WithTop ℝ) := hv_le
        _ ≤ (dist x + (w : WithTop ℝ)) + (rest.len : WithTop ℝ) := add_le_add hstep_le (le_refl _)
        _ = dist x + ((w + rest.len : ℝ) : WithTop ℝ) := by rw [WithTop.coe_add, add_assoc]
        _ = dist x + ((WeightedDigraph.Walk.cons w h rest).len : WithTop ℝ) := rfl
    · refine ⟨x, Bool.eq_false_iff.mpr hx, ?_⟩
      have hnn : (0 : WithTop ℝ) ≤ ((WeightedDigraph.Walk.cons w h rest).len : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (WeightedDigraph.Walk.len_nonneg _)
      calc dist x = dist x + (0 : WithTop ℝ) := (add_zero _).symm
        _ ≤ dist x + _ := add_le_add (le_refl _) hnn

private structure DigraphDInv (G : WeightedDigraph) (s : Fin G.k) (R : WithTop ℝ)
    (t : ℕ) (st : DigraphDState G) : Prop where
  dist_s : st.dist s = (0 : ℝ)
  dist_ge : ∀ v, G.dist s v ≤ st.dist v
  settled_exact : ∀ v, st.settled v = true →
    st.dist v = G.dist s v ∧ st.dist v ≠ ⊤ ∧ st.dist v ≤ R
  settled_relaxed : ∀ u, st.settled u = true → ∀ p ∈ G.adj u,
    st.dist p.1 ≤ st.dist u + (p.2 : WithTop ℝ)
  settled_card : (Finset.univ.filter fun v : Fin G.k => st.settled v = true).card = t

private structure DigraphHeapCoupled (G : WeightedDigraph) (st : DigraphDState G)
    (h : BinaryMinHeap G.k) : Prop where
  heap_inv : HeapInv h
  mem_iff : ∀ v : Fin G.k, (h.pos v).isSome ↔ st.settled v = false ∧ st.dist v ≠ ⊤
  key_eq : ∀ (v : Fin G.k) (i : ℕ), h.pos v = some i → st.dist v = (h.key i : WithTop ℝ)

private noncomputable def digraphHeapRelax (G : WeightedDigraph) (u : Fin G.k)
    (st : DigraphDState G) (h : BinaryMinHeap G.k) :
    List (Fin G.k × ℝ) → Comp (DigraphDState G × BinaryMinHeap G.k)
  | [] => Comp.pure (st, h)
  | (v, w) :: es =>
    Comp.bind (wtAddReal (st.dist u) w) fun cand =>
      Comp.bind (wtLt cand (st.dist v)) fun better =>
        if better then
          Comp.bind (Comp.emitN .arrayWrite 2 { st with dist := Function.update st.dist v cand }) fun st1 =>
            let candR : ℝ := cand.untopD 0
            Comp.bind (Comp.emit .arrayRead (h.pos v)) fun pv =>
              Comp.bind
                (match pv with
                 | none => heapInsert h v candR
                 | some _ => heapDecreaseKey h v candR) fun h1 =>
                digraphHeapRelax G u st1 h1 es
        else
          digraphHeapRelax G u st h es

private def digraphRemEdges (G : WeightedDigraph) (st : DigraphDState G) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun v : Fin G.k => st.settled v = false), (G.adj u).length

private noncomputable def digraphHeapLoop (G : WeightedDigraph) (R : WithTop ℝ) :
    ℕ → DigraphDState G → BinaryMinHeap G.k → Comp (DigraphDState G)
  | 0, st, _ => Comp.pure st
  | fuel + 1, st, h =>
    Comp.bind (heapExtractMin h) fun res =>
      match res.1 with
      | none => Comp.pure st
      | some (u, du) =>
        Comp.bind (wtLe (du : WithTop ℝ) R) fun inRad =>
          if inRad then
            Comp.bind (Comp.emit .arrayWrite { st with settled := Function.update st.settled u true }) fun st1 =>
              Comp.bind (digraphHeapRelax G u st1 res.2 (G.adj u)) fun res2 =>
                digraphHeapLoop G R fuel res2.1 res2.2
          else Comp.pure st

private def digraphInitState (G : WeightedDigraph) (s : Fin G.k) : DigraphDState G :=
  { settled := fun _ => false, dist := Function.update (fun _ => ⊤) s (0 : ℝ) }

/-- Binary-heap Dijkstra on a nonnegative `WeightedDigraph` with radius cutoff `R`,
costing `O((k + l) * (1 + log(k + 1)))` ops. -/
noncomputable def dijkstraDigraphHeapRadius (G : WeightedDigraph) (s : Fin G.k) (R : WithTop ℝ) :
    Comp (DigraphDijkstraResult G) :=
  Comp.bind (Comp.emitN .arrayWrite (2 * G.k + 1) (digraphInitState G s)) fun st0 =>
    Comp.bind (heapInsert (heapEmpty G.k) s 0) fun h0 =>
      Comp.bind (digraphHeapLoop G R G.k st0 h0) fun stf =>
        Comp.pure ⟨stf.settled, stf.dist⟩

private theorem digraphHeapRelax_spec {G : WeightedDigraph} {s : Fin G.k} {R : WithTop ℝ}
    {t : ℕ} {u : Fin G.k} :
    ∀ (es : List (Fin G.k × ℝ)) (st : DigraphDState G) (h : BinaryMinHeap G.k),
      st.settled u = true →
      st.dist s = (0 : ℝ) →
      (∀ v, G.dist s v ≤ st.dist v) →
      (∀ v, st.settled v = true → st.dist v = G.dist s v ∧ st.dist v ≠ ⊤ ∧ st.dist v ≤ R) →
      (∀ a, st.settled a = true → a ≠ u → ∀ p ∈ G.adj a, st.dist p.1 ≤ st.dist a + (p.2 : WithTop ℝ)) →
      (Finset.univ.filter fun v : Fin G.k => st.settled v = true).card = t →
      DigraphHeapCoupled G st h →
      (∀ p ∈ es, p ∈ G.adj u) →
      let res := (digraphHeapRelax G u st h es).val
      res.1.settled = st.settled ∧
      res.1.dist s = (0 : ℝ) ∧
      (∀ v, G.dist s v ≤ res.1.dist v) ∧
      (∀ v, res.1.settled v = true → res.1.dist v = G.dist s v ∧ res.1.dist v ≠ ⊤ ∧ res.1.dist v ≤ R) ∧
      (∀ a, res.1.settled a = true → a ≠ u → ∀ p ∈ G.adj a, res.1.dist p.1 ≤ res.1.dist a + (p.2 : WithTop ℝ)) ∧
      DigraphHeapCoupled G res.1 res.2 ∧
      (∀ w, res.1.dist w ≤ st.dist w) ∧
      (∀ w, st.settled w = true → res.1.dist w = st.dist w) ∧
      (∀ p ∈ es, res.1.dist p.1 ≤ res.1.dist u + (p.2 : WithTop ℝ)) ∧
      (digraphHeapRelax G u st h es).cost ≤ es.length * (7 * (Nat.log 2 (G.k + 1) + 1) + 9) := by
  intro es
  induction es with
  | nil =>
    intro st h _ hds hge hse hsr _ hc _
    simp only [digraphHeapRelax, Comp.pure_val, Comp.pure_cost, List.length_nil, zero_mul]
    exact ⟨trivial, hds, hge, hse, hsr, hc, fun _ => le_refl _, fun _ _ => trivial,
      fun _ h => absurd h List.not_mem_nil, by omega⟩
  | cons p rest ih =>
    rcases p with ⟨v, w⟩
    intro st h hu_set hds hge hse hsr hcard hc hes
    have hp : (v, w) ∈ G.adj u := hes (v, w) (List.mem_cons_self ..)
    have hrest_adj : ∀ q ∈ rest, q ∈ G.adj u := fun q hq => hes q (List.mem_cons_of_mem _ hq)
    set cand := st.dist u + (w : WithTop ℝ)
    unfold digraphHeapRelax
    simp only [Comp.bind_val', Comp.bind_cost', wtAddReal_val, wtAddReal_cost, wtLt_cost,
      List.length_cons]
    by_cases hlt : st.dist u + (w : WithTop ℝ) < st.dist v
    · simp only [wtLt_val_true hlt, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val,
        Comp.emitN_cost, Comp.emit_val, Comp.emit_cost]
      have ⟨hu_exact, hu_fin, _⟩ := hse u hu_set
      have hv_un : st.settled v = false := by
        by_contra hvs
        have hvt : st.settled v = true := by cases h' : st.settled v <;> simp_all
        have hv_exact := (hse v hvt).1
        have htri : G.dist s v ≤ G.dist s u + (w : WithTop ℝ) := G.dist_le_add_arc hp
        rw [← hu_exact, ← hv_exact] at htri
        exact not_lt_of_ge htri hlt
      have hvs : v ≠ s := by
        intro heq; rw [heq, hds] at hlt
        have hreach : G.Reachable s u := by
          by_contra hnr; have := hge u; rw [(G.dist_eq_top_iff s u).mpr hnr] at this
          exact hu_fin (top_le_iff.mp this)
        obtain ⟨du, hdu, hdu0, _, _⟩ := G.dist_eq_coe_of_reachable hreach
        have hge0 : (0 : WithTop ℝ) ≤ cand := by
          dsimp only [cand]; rw [hu_exact, hdu, ← WithTop.coe_add]
          exact WithTop.coe_le_coe.mpr (add_nonneg hdu0 (G.w_nonneg u (v, w) hp))
        exact not_lt_of_ge hge0 hlt
      have hcand_fin : cand ≠ ⊤ := by
        obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp hu_fin
        dsimp only [cand]; rw [← hdu, ← WithTop.coe_add]; exact WithTop.coe_ne_top
      have hcandR : ((cand.untopD 0 : ℝ) : WithTop ℝ) = cand := by
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hcand_fin; rw [← hr]; rfl
      set st1 : DigraphDState G := { st with dist := Function.update st.dist v cand }
      have hdist_le1 : ∀ x, st1.dist x ≤ st.dist x := by
        intro x; by_cases hxv : x = v
        · rw [hxv]; simp only [st1, Function.update_self]; exact le_of_lt hlt
        · simp [st1, Function.update_of_ne hxv]
      have hdist_set1 : ∀ x, st.settled x = true → st1.dist x = st.dist x := by
        intro x hx
        have hxv : x ≠ v := by intro h; rw [h, hv_un] at hx; exact Bool.noConfusion hx
        simp [st1, Function.update_of_ne hxv]
      have hge1 : ∀ x, G.dist s x ≤ st1.dist x := by
        intro x; by_cases hxv : x = v
        · rw [hxv]; simp only [st1, Function.update_self]
          exact (G.dist_le_add_arc hp).trans (add_le_add (hge u) (le_refl _))
        · simp only [st1, Function.update_of_ne hxv]; exact hge x
      have hse1 : ∀ x, st1.settled x = true → st1.dist x = G.dist s x ∧ st1.dist x ≠ ⊤ ∧ st1.dist x ≤ R :=
        fun x hx => by rw [hdist_set1 x hx]; exact hse x hx
      have hsr1 : ∀ a, st1.settled a = true → a ≠ u → ∀ q ∈ G.adj a, st1.dist q.1 ≤ st1.dist a + (q.2 : WithTop ℝ) :=
        fun a ha hau q hq => by rw [hdist_set1 a ha]; exact (hdist_le1 _).trans (hsr a ha hau q hq)
      have hds1 : st1.dist s = (0 : ℝ) := by simp [st1, Function.update_of_ne hvs.symm, hds]
      set candR := cand.untopD 0
      cases hpv : h.pos v with
      | none =>
        dsimp only
        have hins := heapInsert_spec hc.heap_inv hpv candR
        set h1 := (heapInsert h v candR).val
        have hc1 : DigraphHeapCoupled G st1 h1 := by
          refine ⟨hins.1, fun x => ?_, fun x i hxi => ?_⟩
          · rw [hins.2.2.1 x, hc.mem_iff x]
            by_cases hxv : x = v
            · subst hxv; simp [st1, hv_un, hcand_fin]
            · simp [st1, Function.update_of_ne hxv, hxv]
          · rcases hins.2.2.2.1 x i hxi with ⟨rfl, hki⟩ | ⟨hxv, j, hj, hki⟩
            · simp [st1, hki, hcandR]
            · simp [st1, Function.update_of_ne hxv, hki, hc.key_eq x j hj]
        have hih := ih st1 h1 hu_set hds1 hge1 hse1 hsr1 hcard hc1 hrest_adj
        refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
          fun x => (hih.2.2.2.2.2.2.1 x).trans (hdist_le1 x),
          fun x hx => (hih.2.2.2.2.2.2.2.1 x hx).trans (hdist_set1 x hx),
          fun q hq => ?_, ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · rw [hih.2.2.2.2.2.2.2.1 u hu_set, hdist_set1 u hu_set]
            exact (hih.2.2.2.2.2.2.1 v).trans (by simp [st1, cand])
          · exact hih.2.2.2.2.2.2.2.2.1 q hq'
        · have hc_ins := hins.2.2.2.2
          have hc_ih := hih.2.2.2.2.2.2.2.2.2
          have hmul : (rest.length + 1) * (7 * (Nat.log 2 (G.k + 1) + 1) + 9) =
              rest.length * (7 * (Nat.log 2 (G.k + 1) + 1) + 9) +
              (7 * (Nat.log 2 (G.k + 1) + 1) + 9) := by ring
          omega
      | some iv =>
        dsimp only
        have hkey_iv : st.dist v = (h.key iv : WithTop ℝ) := hc.key_eq v iv hpv
        have hle_iv : candR ≤ h.key iv := by
          have : (candR : WithTop ℝ) < (h.key iv : WithTop ℝ) := by rw [hcandR, ← hkey_iv]; exact hlt
          exact le_of_lt (WithTop.coe_lt_coe.mp this)
        have hdec := heapDecreaseKey_spec hc.heap_inv hpv hle_iv
        set h1 := (heapDecreaseKey h v candR).val
        have hc1 : DigraphHeapCoupled G st1 h1 := by
          refine ⟨hdec.1, fun x => ?_, fun x i hxi => ?_⟩
          · rw [hdec.2.2.1 x, hc.mem_iff x]
            by_cases hxv : x = v
            · subst hxv; simp [st1, hv_un, hcand_fin, hkey_iv]
            · simp [st1, Function.update_of_ne hxv, hxv]
          · rcases hdec.2.2.2.1 x i hxi with ⟨rfl, hki⟩ | ⟨hxv, j, hj, hki⟩
            · simp [st1, hki, hcandR]
            · simp [st1, Function.update_of_ne hxv, hki, hc.key_eq x j hj]
        have hih := ih st1 h1 hu_set hds1 hge1 hse1 hsr1 hcard hc1 hrest_adj
        refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
          fun x => (hih.2.2.2.2.2.2.1 x).trans (hdist_le1 x),
          fun x hx => (hih.2.2.2.2.2.2.2.1 x hx).trans (hdist_set1 x hx),
          fun q hq => ?_, ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · rw [hih.2.2.2.2.2.2.2.1 u hu_set, hdist_set1 u hu_set]
            exact (hih.2.2.2.2.2.2.1 v).trans (by simp [st1, cand])
          · exact hih.2.2.2.2.2.2.2.2.1 q hq'
        · have hc_dec := hdec.2.2.2.2
          have hc_ih := hih.2.2.2.2.2.2.2.2.2
          have hmul : (rest.length + 1) * (7 * (Nat.log 2 (G.k + 1) + 1) + 9) =
              rest.length * (7 * (Nat.log 2 (G.k + 1) + 1) + 9) +
              (7 * (Nat.log 2 (G.k + 1) + 1) + 9) := by ring
          omega
    · simp only [wtLt_val_false hlt, Bool.false_eq_true, ↓reduceIte]
      have hih := ih st h hu_set hds hge hse hsr hcard hc hrest_adj
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
        hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, fun q hq => ?_, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · rw [hih.2.2.2.2.2.2.2.1 u hu_set]
          exact (hih.2.2.2.2.2.2.1 v).trans (le_of_not_gt hlt)
        · exact hih.2.2.2.2.2.2.2.2.1 q hq'
      · have hc_ih := hih.2.2.2.2.2.2.2.2.2
        have hmul : (rest.length + 1) * (7 * (Nat.log 2 (G.k + 1) + 1) + 9) =
            rest.length * (7 * (Nat.log 2 (G.k + 1) + 1) + 9) +
            (7 * (Nat.log 2 (G.k + 1) + 1) + 9) := by ring
        omega

private theorem digraphHeapLoop_spec (G : WeightedDigraph) (s : Fin G.k) (R : WithTop ℝ) :
    ∀ fuel t (st : DigraphDState G) (h : BinaryMinHeap G.k),
      DigraphDInv G s R t st →
      DigraphHeapCoupled G st h →
      G.k - t ≤ fuel →
      let stf := (digraphHeapLoop G R fuel st h).val
      (∃ tf, DigraphDInv G s R tf stf) ∧
      (∀ w, stf.settled w = false → stf.dist w = ⊤ ∨ R < stf.dist w) ∧
      (digraphHeapLoop G R fuel st h).cost +
          digraphRemEdges G stf * (7 * (Nat.log 2 (G.k + 1) + 1) + 9) ≤
        fuel * (8 * (Nat.log 2 (G.k + 1) + 1) + 11) +
          digraphRemEdges G st * (7 * (Nat.log 2 (G.k + 1) + 1) + 9) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t st h hinv _ hfuel
    have ht_eq : t = G.k := by
      have hle : t ≤ G.k := by
        rw [← hinv.settled_card]
        calc _ ≤ (Finset.univ : Finset (Fin G.k)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = G.k := by simp
      omega
    have hall_set : ∀ w : Fin G.k, st.settled w = true := by
      intro w
      have hsub : (Finset.univ.filter fun v : Fin G.k => st.settled v = true) = Finset.univ := by
        apply Finset.eq_univ_of_card; rw [hinv.settled_card, ht_eq]; simp
      have hw : w ∈ Finset.univ.filter (fun v : Fin G.k => st.settled v = true) := by
        rw [hsub]; exact Finset.mem_univ w
      exact (Finset.mem_filter.mp hw).2
    simp only [digraphHeapLoop, Comp.pure_val, Comp.pure_cost]
    exact ⟨⟨t, hinv⟩, fun w hw => by rw [hall_set w] at hw; exact Bool.noConfusion hw, by omega⟩
  | succ fuel ih =>
    intro t st h hinv hc hfuel
    unfold digraphHeapLoop
    simp only [Comp.bind_val', Comp.bind_cost']
    have hext := heapExtractMin_spec hc.heap_inv
    set h' := (heapExtractMin h).val.2
    cases htop : (heapExtractMin h).val.1 with
    | none =>
      have hspec := hext.2.1; rw [htop] at hspec
      simp only [Comp.pure_val, Comp.pure_cost]
      refine ⟨⟨t, hinv⟩, fun w hw => Or.inl ?_, ?_⟩
      · by_contra hfin
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ((hc.mem_iff w).mpr ⟨hw, hfin⟩)
        have hlt := (hc.heap_inv.pos_vert w i hi).1
        rw [hspec.1] at hlt; exact Nat.not_lt_zero _ hlt
      · have hc_ext := hext.2.2
        have hmul : (fuel + 1) * (8 * (Nat.log 2 (G.k + 1) + 1) + 11) =
            fuel * (8 * (Nat.log 2 (G.k + 1) + 1) + 11) +
            (8 * (Nat.log 2 (G.k + 1) + 1) + 11) := by ring
        omega
    | some p =>
      rcases p with ⟨u, du⟩
      have hspec := hext.2.1; rw [htop] at hspec
      obtain ⟨_, hu_pos0, hkey0, hmin_all, _, hu_none', hpos_iff', hkey_eq'⟩ := hspec
      have ⟨hu_un, hu_fin⟩ : st.settled u = false ∧ st.dist u ≠ ⊤ :=
        (hc.mem_iff u).mp (by simp [hu_pos0])
      have hu_dist : st.dist u = (du : WithTop ℝ) := by
        rw [← hkey0]; exact hc.key_eq u 0 hu_pos0
      have hu_min : ∀ w, st.settled w = false → st.dist u ≤ st.dist w := by
        intro w hw
        by_cases hwf : st.dist w = ⊤
        · rw [hwf]; exact le_top
        · obtain ⟨iw, hiw⟩ := Option.isSome_iff_exists.mp ((hc.mem_iff w).mpr ⟨hw, hwf⟩)
          rw [hu_dist, hc.key_eq w iw hiw]
          exact WithTop.coe_le_coe.mpr (hmin_all w iw hiw)
      simp only [wtLe, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      by_cases hinR : (du : WithTop ℝ) ≤ R
      · simp only [decide_eq_true hinR, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
          Comp.emit_val, Comp.emit_cost]
        have hu_exact : st.dist u = G.dist s u := by
          have hge := hinv.dist_ge u
          have hreach : G.Reachable s u := by
            by_contra hnr; rw [(G.dist_eq_top_iff s u).mpr hnr] at hge
            exact hu_fin (top_le_iff.mp hge)
          obtain ⟨d, hd, _, ⟨q, hq⟩, _⟩ := G.dist_eq_coe_of_reachable hreach
          obtain ⟨w, hw_un, hw_le⟩ := digraph_walk_crossing G st.settled st.dist hinv.settled_relaxed q hu_un
          have hle : st.dist u ≤ G.dist s u := by
            calc st.dist u ≤ st.dist w := hu_min w hw_un
              _ ≤ st.dist s + (q.len : WithTop ℝ) := hw_le
              _ = (0 : ℝ) + (d : WithTop ℝ) := by rw [hinv.dist_s, hq]
              _ = (d : WithTop ℝ) := by rw [← WithTop.coe_add, zero_add]
              _ = G.dist s u := hd.symm
          exact le_antisymm hle hge
        set st1 : DigraphDState G := { st with settled := Function.update st.settled u true }
        have hcard1 : (Finset.univ.filter fun v : Fin G.k => st1.settled v = true).card = t + 1 := by
          have hfilt : (Finset.univ.filter fun v : Fin G.k => st1.settled v = true) =
              insert u (Finset.univ.filter fun v : Fin G.k => st.settled v = true) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, st1]
            by_cases hvu : v = u
            · rw [hvu]; simp
            · simp [hvu, Function.update_of_ne hvu]
          rw [hfilt, Finset.card_insert_of_notMem (by simp [hu_un]), hinv.settled_card]
        have hc1 : DigraphHeapCoupled G st1 h' := by
          refine ⟨hext.1, fun w => ?_, fun w i hwi => ?_⟩
          · by_cases hwu : w = u
            · rw [hwu, show h'.pos u = none from hu_none']; simp [st1]
            · rw [hpos_iff' w hwu, hc.mem_iff w]; simp [st1, Function.update_of_ne hwu]
          · obtain ⟨_, j, hj, hki⟩ := hkey_eq' w i hwi
            rw [hki]; exact hc.key_eq w j hj
        have hrel := digraphHeapRelax_spec (G.adj u) st1 h' (by simp [st1]) hinv.dist_s hinv.dist_ge
          (fun v hv => by
            by_cases hvu : v = u
            · rw [hvu]; exact ⟨hu_exact, hu_fin, hu_dist ▸ hinR⟩
            · simp only [st1, Function.update_of_ne hvu] at hv; exact hinv.settled_exact v hv)
          (fun a ha hau q hq => by
            simp only [st1, Function.update_of_ne hau] at ha; exact hinv.settled_relaxed a ha q hq)
          hcard1 hc1 (fun _ h => h)
        set st2 := (digraphHeapRelax G u st1 h' (G.adj u)).val.1
        set h2 := (digraphHeapRelax G u st1 h' (G.adj u)).val.2
        have hinv2 : DigraphDInv G s R (t + 1) st2 := by
          refine ⟨hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, ?_, by rw [hrel.1]; exact hcard1⟩
          intro a ha q hq
          by_cases hau : a = u
          · rw [hau] at hq ⊢; exact hrel.2.2.2.2.2.2.2.2.1 q hq
          · exact hrel.2.2.2.2.1 a ha hau q hq
        have hrem_drop : digraphRemEdges G st2 + (G.adj u).length = digraphRemEdges G st := by
          unfold digraphRemEdges
          have hset2 : st2.settled = Function.update st.settled u true := hrel.1
          have hfilt : (Finset.univ.filter fun v : Fin G.k => st.settled v = false) =
              insert u (Finset.univ.filter fun v : Fin G.k => st2.settled v = false) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hset2]
            by_cases hvu : v = u
            · rw [hvu]; simp [hu_un]
            · simp [hvu, Function.update_of_ne hvu]
          rw [hfilt, Finset.sum_insert (by simp [hset2]), add_comm]
        have hih := ih (t + 1) st2 h2 hinv2 hrel.2.2.2.2.2.1 (by omega)
        refine ⟨hih.1, hih.2.1, ?_⟩
        have hc_ext := hext.2.2
        have hc_rel := hrel.2.2.2.2.2.2.2.2.2
        have hc_ih := hih.2.2
        set A := 7 * (Nat.log 2 (G.k + 1) + 1) + 9
        set B := 8 * (Nat.log 2 (G.k + 1) + 1) + 11
        have hmul1 : (fuel + 1) * B = fuel * B + B := by ring
        have hmul2 : digraphRemEdges G st * A = digraphRemEdges G st2 * A + (G.adj u).length * A := by
          rw [← hrem_drop]; ring
        omega
      · simp only [decide_eq_false hinR, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
        refine ⟨⟨t, hinv⟩, fun w hw => Or.inr (lt_of_lt_of_le (lt_of_not_ge (hu_dist ▸ hinR)) (hu_min w hw)), ?_⟩
        have hc_ext := hext.2.2
        have hmul : (fuel + 1) * (8 * (Nat.log 2 (G.k + 1) + 1) + 11) =
            fuel * (8 * (Nat.log 2 (G.k + 1) + 1) + 11) +
            (8 * (Nat.log 2 (G.k + 1) + 1) + 11) := by ring
        omega

/-- **Directed Dijkstra Correctness and Cost (Lemma 3.2)**:
On a nonnegative-weighted `WeightedDigraph`, `dijkstraDigraphHeapRadius` settles
exactly the reachable vertices at distance `≤ R` at their exact distance, in
`O((k + l) * (1 + log(k + 1)))` ops. -/
theorem dijkstraDigraphHeapRadius_spec (G : WeightedDigraph) (s : Fin G.k) (R : WithTop ℝ) :
    let res := (dijkstraDigraphHeapRadius G s R).val
    (∀ v, res.settled v = true ↔ G.Reachable s v ∧ G.dist s v ≤ R) ∧
    (∀ v, res.settled v = true → res.distOut v = G.dist s v) ∧
    ((dijkstraDigraphHeapRadius G s R).cost : ℝ) ≤
      34 * ((G.k : ℝ) + (G.l : ℝ)) * (1 + Real.logb 2 ((G.k : ℝ) + 1)) := by
  set st0 : DigraphDState G := digraphInitState G s
  have hinv0 : DigraphDInv G s R 0 st0 := by
    refine ⟨by simp [st0, digraphInitState], fun v => ?_, by simp [st0, digraphInitState],
      by simp [st0, digraphInitState], by simp [st0, digraphInitState]⟩
    by_cases hvs : v = s
    · subst hvs; simp [st0, digraphInitState, G.dist_self]
    · simp [st0, digraphInitState, Function.update_of_ne hvs]
  have hins := heapInsert_spec (heapEmpty_inv G.k) (v := s) rfl 0
  have hc0 : DigraphHeapCoupled G st0 (heapInsert (heapEmpty G.k) s 0).val := by
    refine ⟨hins.1, fun v => ?_, fun v i hvi => ?_⟩
    · rw [hins.2.2.1 v]
      by_cases hvs : v = s
      · subst hvs; simp [st0, digraphInitState, heapEmpty]
      · simp [st0, digraphInitState, heapEmpty, Function.update_of_ne hvs, hvs]
    · rcases hins.2.2.2.1 v i hvi with ⟨rfl, hki⟩ | ⟨_, _, hj, _⟩
      · simp [st0, digraphInitState, hki]
      · simp [heapEmpty] at hj
  have hloop := digraphHeapLoop_spec G s R G.k 0 st0 (heapInsert (heapEmpty G.k) s 0).val
    hinv0 hc0 (by omega)
  obtain ⟨tf, hinvf⟩ := hloop.1
  set stf := (digraphHeapLoop G R G.k st0 (heapInsert (heapEmpty G.k) s 0).val).val
  have hrad : ∀ v, stf.settled v = true ↔ G.Reachable s v ∧ G.dist s v ≤ R := by
    intro v
    constructor
    · intro hv
      obtain ⟨heq, hfin, hleR⟩ := hinvf.settled_exact v hv
      have hreach : G.Reachable s v := by
        by_contra hnr; exact hfin (heq.trans ((G.dist_eq_top_iff s v).mpr hnr))
      exact ⟨hreach, heq ▸ hleR⟩
    · rintro ⟨hreach, hleR⟩
      by_contra hnot
      have hvF : stf.settled v = false := Bool.eq_false_iff.mpr hnot
      obtain ⟨d, hd, _, ⟨p, hp⟩, _⟩ := G.dist_eq_coe_of_reachable hreach
      obtain ⟨w, hw_un, hw_le⟩ := digraph_walk_crossing G stf.settled stf.dist hinvf.settled_relaxed p hvF
      have hw_le_d : stf.dist w ≤ (d : WithTop ℝ) := by
        calc stf.dist w ≤ stf.dist s + (p.len : WithTop ℝ) := hw_le
          _ = (0 : ℝ) + (d : WithTop ℝ) := by rw [hinvf.dist_s, hp]
          _ = (d : WithTop ℝ) := by rw [← WithTop.coe_add, zero_add]
      have hw_fin : stf.dist w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hw_le_d
      have hw_le_R : stf.dist w ≤ R := hw_le_d.trans (hd ▸ hleR)
      rcases hloop.2.1 w hw_un with htop | hgt
      · exact hw_fin htop
      · exact not_lt_of_ge hw_le_R hgt
  have hrem0 : digraphRemEdges G st0 ≤ G.l := by
    unfold digraphRemEdges
    calc _ ≤ ∑ u : Fin G.k, (G.adj u).length :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ G.l := G.adj_sum_len
  have hk_pos : 1 ≤ G.k := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ s))
  set lg := Nat.log 2 (G.k + 1)
  have hnat : (dijkstraDigraphHeapRadius G s R).cost ≤ 34 * (G.k + G.l) * (lg + 1) := by
    unfold dijkstraDigraphHeapRadius
    simp only [Comp.bind_cost', Comp.emitN_cost, Comp.emitN_val, Comp.pure_cost]
    have h1 := hins.2.2.2.2
    have h2 := hloop.2.2
    have h3 : digraphRemEdges G st0 * (7 * (lg + 1) + 9) ≤ G.l * (7 * (lg + 1) + 9) :=
      Nat.mul_le_mul_right _ hrem0
    dsimp only [st0] at h2 h3
    nlinarith
  have hcast : ((dijkstraDigraphHeapRadius G s R).cost : ℝ) ≤
      34 * ((G.k : ℝ) + (G.l : ℝ)) * ((lg : ℝ) + 1) := by exact_mod_cast hnat
  have hlog : (lg : ℝ) ≤ Real.logb 2 ((G.k : ℝ) + 1) := natLog_le_realLogb G.k
  have hkl_nn : (0 : ℝ) ≤ (G.k : ℝ) + (G.l : ℝ) := by positivity
  unfold dijkstraDigraphHeapRadius
  simp only [Comp.bind_val', Comp.emitN_val, Comp.pure_val]
  refine ⟨hrad, fun v hv => (hinvf.settled_exact v hv).1, ?_⟩
  change ((dijkstraDigraphHeapRadius G s R).cost : ℝ) ≤ _
  nlinarith

end DirectedDijkstra

end SSSP.Primitives


/-! ## Seeded component search

The supplied seeds are traversed with one shared visited array. Each connected
component is searched once, preserving the linear forest-search bound. -/
namespace SSSP.Primitives
open SSSP.Model

private theorem bfsLoop_root_origin (G : Digraph) (R : Fin G.k → Prop)
    (st : BFSState G.k) (hinv : BFSForestInv G (fun _ => True) st)
    (horigin : ∀ v, st.visited v = true → st.parent v = none → R v) :
    ∀ v, (bfsLoop G G.k st).val.visited v = true →
      (bfsLoop G G.k st).val.parent v = none → R v := by
  have hcount : bfsUnprocCount st ≤ G.k := by
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin G.k)
  have hs := bfsLoop_spec G (fun _ => True) G.k st hinv hcount
  intro v hv hp
  cases hvisit : st.visited v with
  | true =>
    apply horigin v hvisit
    rw [← hs.2.2.2.2.1 v hvisit]
    exact hp
  | false =>
    have hh := hs.2.2.2.2.2.1 v hvisit hv
    rw [hp] at hh
    simp at hh

private theorem seededForestAux_root_origin (G : Digraph) (R : Fin G.k → Prop) :
    ∀ (seeds : List (Fin G.k)) (st : BFSState G.k),
      BFSForestInv G (fun _ => True) st → st.front = [] → st.back = [] →
      (∀ v, st.visited v = true → st.parent v = none → R v) →
      (∀ v ∈ seeds, R v) →
      ∀ v, (spanningForestAux G st seeds).val.visited v = true →
        (spanningForestAux G st seeds).val.parent v = none → R v := by
  intro seeds
  induction seeds with
  | nil => intro st hinv hf hb ho hs; exact ho
  | cons v rest ih =>
    intro st hinv hf hb ho hs
    simp only [spanningForestAux, Comp.bind_val', Comp.emit_val]
    cases hv : st.visited v with
    | true =>
      simp only [hv, ↓reduceIte]
      exact ih st hinv hf hb ho (fun w hw => hs w (List.mem_cons_of_mem v hw))
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emitN_val]
      let st1 : BFSState G.k := {st with visited := Function.update st.visited v true, front := [v]}
      have hroot : ∀ w, st1.visited w = true → st1.parent w = none → R w := by
        intro w hw hp
        by_cases hwv : w = v
        · subst w; exact hs v (List.mem_cons_self)
        · apply ho w _ hp
          simpa only [st1, Function.update_of_ne hwv] using hw
      have hi : BFSForestInv G (fun _ => True) st1 := by
        refine ⟨by simp, hinv.R_closed, ?_, ?_, ?_, ?_, hinv.order_nodup,
          hinv.order_mem, ?_, hinv.parent_arc⟩
        · intro w hw
          by_cases hwv : w = v
          · subst w; simp [st1]
          · simpa only [st1, Function.update_of_ne hwv] using hinv.proc_vis w hw
        · intro u hu w hw
          by_cases hwv : w = v
          · subst w; simp [st1]
          · simpa only [st1, Function.update_of_ne hwv] using hinv.proc_closed u hu w hw
        · simpa [st1,hb] using (List.nodup_singleton v)
        · intro w
          have hproc : st.processed v = false := by
            cases hh : st.processed v with
            | false => rfl
            | true => have hbad := hinv.proc_vis v hh; rw [hv] at hbad; contradiction
          by_cases hwv : w = v
          · subst w; simp [st1,hb,hproc]
          · have hnot : ¬(st.visited w = true ∧ st.processed w = false) := by
              intro hh
              have hm := (hinv.queue_mem w).mpr hh
              simp [hf,hb] at hm
            simpa [st1,hb,hwv,Function.update_of_ne hwv] using hnot
        · intro w p hp
          obtain ⟨hw,hp'⟩ := hinv.parent_vis w p hp
          constructor
          · by_cases h : w = v
            · subst w; simp [st1]
            · simpa only [st1,Function.update_of_ne h] using hw
          · by_cases h : p = v
            · subst p; simp [st1]
            · simpa only [st1,Function.update_of_ne h] using hp'
      have hcount : bfsUnprocCount st1 ≤ G.k := by
        exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin G.k)
      have hlo := bfsLoop_spec G (fun _ => True) G.k st1 hi hcount
      exact ih _ hlo.1 hlo.2.1 hlo.2.2.1 (bfsLoop_root_origin G R st1 hi hroot)
        (fun w hw => hs w (List.mem_cons_of_mem v hw))

/-- Search supplied components with one shared visited array. -/
def seededForest (G : Digraph) (seeds : List (Fin G.k)) : Comp (SearchResult G.k) :=
  Comp.bind (Comp.emitN .arrayWrite (3 * G.k) (forestInitState G)) fun initial =>
  Comp.bind (spanningForestAux G initial seeds) fun finalState =>
  Comp.bind (reverseComp finalState.orderRev) fun order =>
    Comp.pure ⟨finalState.visited, order, finalState.parent⟩


theorem seededForest_spec (G : Digraph) (seeds : List (Fin G.k)) :
    let result := (seededForest G seeds).val
    (∀ v ∈ seeds, result.visited v = true) ∧
    (∀ u, result.visited u = true → ∀ v ∈ G.adj u, result.visited v = true) ∧
    (∀ v, result.visited v = true → result.parent v = none → v ∈ seeds) ∧
    result.order.Nodup ∧
    (∀ v, v ∈ result.order ↔ result.visited v = true) ∧
    (∃ rank : Fin G.k → ℕ, ∀ v p, result.parent v = some p →
      v ∈ G.adj p ∧ rank p < rank v) ∧
    (seededForest G seeds).cost ≤ 8 * G.k + seeds.length + 5 * G.l := by
  have hinv : BFSForestInv G (fun _ => True) (forestInitState G) :=
    ⟨by simp [forestInitState], fun _ _ _ _ => trivial, by simp [forestInitState],
      by simp [forestInitState], by simp [forestInitState], by simp [forestInitState],
      by simp [forestInitState], by simp [forestInitState], by simp [forestInitState],
      by simp [forestInitState]⟩
  have hs := spanningForestAux_spec G seeds (forestInitState G) hinv rfl rfl
  let st := (spanningForestAux G (forestInitState G) seeds).val
  have hproc : ∀ v, st.visited v = true → st.processed v = true := by
    intro v hv
    cases hp : st.processed v with
    | true => rfl
    | false =>
      have hm := (hs.1.queue_mem v).mpr ⟨hv,hp⟩
      rw [hs.2.1,hs.2.2.1] at hm
      simp at hm
  have horigin := seededForestAux_root_origin G (fun v => v ∈ seeds) seeds
    (forestInitState G) hinv rfl rfl (by simp [forestInitState]) (fun _ h => h)
  have hunvis : bfsUnvisCount (forestInitState G) ≤ G.k := by
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin G.k)
  have hunproc : bfsUnprocCount (forestInitState G) ≤ G.k := by
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin G.k)
  have hrem : bfsRemEdges G (forestInitState G) ≤ G.l := by
    unfold bfsRemEdges
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans G.adj_sum_len
  have hlen : st.orderRev.length ≤ G.k := by
    simpa only [Fintype.card_fin] using hs.1.order_nodup.length_le_card
  unfold seededForest
  simp only [Comp.bind_val',Comp.emitN_val,reverseComp,Comp.emitN_val,Comp.pure_val]
  refine ⟨hs.2.2.2.2.1, ?_, horigin, List.nodup_reverse.mpr hs.1.order_nodup, ?_,
    ⟨st.depth,hs.1.parent_arc⟩, ?_⟩
  · intro u hu v hv
    exact hs.1.proc_closed u (hproc u hu) v hv
  · intro v
    rw [List.mem_reverse,hs.1.order_mem v]
    exact ⟨hs.1.proc_vis v,hproc v⟩
  · have hc := hs.2.2.2.2.2
    simp only [Comp.bind_cost',Comp.emitN_cost,Comp.pure_cost]
    change 3 * G.k + ((spanningForestAux G (forestInitState G) seeds).cost +
      (st.orderRev.length + 0)) ≤ _
    omega


theorem seededForest_visited_of_reachable (G : Digraph) (seeds : List (Fin G.k))
    {s v : Fin G.k} (hs : s ∈ seeds) (hreach : G.Reachable s v) :
    (seededForest G seeds).val.visited v = true := by
  have spec := seededForest_spec G seeds
  have hwalk : ∀ {u w} (q : G.Walk u w),
      (seededForest G seeds).val.visited u = true →
      (seededForest G seeds).val.visited w = true := by
    intro u w q
    induction q with
    | nil => exact id
    | @cons u a w ha rest ih =>
      intro hu
      exact ih (spec.2.1 u hu a ha)
  exact hwalk hreach.some (spec.1 s hs)

theorem seededForest_allVisited (G : Digraph) (seeds : List (Fin G.k))
    (hcover : ∀ v, ∃ s ∈ seeds, G.Reachable s v) :
    ∀ v, (seededForest G seeds).val.visited v = true := by
  intro v
  obtain ⟨s,hs,hreach⟩ := hcover v
  exact seededForest_visited_of_reachable G seeds hs hreach

end SSSP.Primitives
