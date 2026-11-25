import SSSP.Primitives.AdjacencyConstruction
import SSSP.Primitives.SearchSelect
import SSSP.Local.OwnerDecomposition

/-! Acyclic search parents in a spanning tree coincide with its canonical rooted parents. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

private def walkParent {G : Multigraph} {v root : Fin G.n} (p : G.Walk v root) : Option (Fin G.n) :=
  match p with
  | .nil _ => none
  | @Multigraph.Walk.cons _ _ u _ _ _ _ => some u

theorem searchParent_eq_treeParent {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    (parent : Fin G.n → Option (Fin G.n)) (rank : Fin G.n → ℕ)
    (hroot : parent root = none)
    (hparent : ∀ v, v ≠ root → (parent v).isSome)
    (harc : ∀ v p, parent v = some p → ∃ e ∈ T.edges, G.EdgeStep v p e)
    (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    parent = treeParent T root := by
  have hpaths : ∀ k (v : Fin G.n), rank v = k →
      ∃ p : G.Walk v root, WalkUsesOnly T.edges p ∧ p.support.Nodup ∧
        (∀ x ∈ p.support, rank x ≤ rank v) ∧ walkParent p = parent v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hvr : v = root
      · subst v
        refine ⟨.nil root, trivial, List.nodup_singleton _, ?_, ?_⟩
        · intro x hx
          have hxroot : x = root := by simpa only [Multigraph.Walk.support, List.mem_singleton] using hx
          subst x
          exact le_refl _
        · exact hroot.symm
      · obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (hparent v hvr)
        obtain ⟨e,he,hstep⟩ := harc v p hp
        have hlt := hrank v p hp
        obtain ⟨q,hq,hnd,hqrank,hhead⟩ := ih (rank p) (by omega) p rfl
        refine ⟨.cons e hstep q, ⟨he,hq⟩, ?_, ?_, ?_⟩
        · apply List.nodup_cons.mpr
          constructor
          · intro hmem
            have hh := hqrank v hmem
            omega
          · exact hnd
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_refl _
          · exact (hqrank x hx).trans hlt.le
        · exact hp.symm
  funext v
  obtain ⟨p,huse,hnd,_,hhead⟩ := hpaths (rank v) v rfl
  have heq := treePath_unique T p hnd huse
  rw [heq] at hhead
  change treeParent T root v = parent v at hhead
  exact hhead.symm

structure TreeSearchNetwork {G : Multigraph} (T : SpanningTree G) where
  adj : Fin G.n → List (Fin G.n)
  adj_mem : ∀ u v, v ∈ adj u ↔ ∃ e ∈ T.edges, G.EdgeStep u v e
  adj_size : (∑ u : Fin G.n, (adj u).length) ≤ 2 * T.edges.card

namespace TreeSearchNetwork
variable {G : Multigraph} {T : SpanningTree G} (N : TreeSearchNetwork T)

abbrev graph : Digraph where
  k := G.n
  l := 2 * T.edges.card
  adj := N.adj
  adj_sum_len := N.adj_size

private def liftWalk : ∀ {u v} (p : G.Walk u v), WalkUsesOnly T.edges p → N.graph.Walk u v
  | _, _, .nil _, _ => .nil _
  | _, _, .cons e h p, hp => .cons ((N.adj_mem _ _).mpr ⟨e,hp.1,h⟩) (liftWalk p hp.2)

theorem connected (root v : Fin G.n) : N.graph.Reachable root v :=
  ⟨N.liftWalk (treePath T root v) (treePath_usesOnly T root v)⟩

theorem bfs_parent_eq (root : Fin G.n) : (bfs N.graph root).val.parent = treeParent T root := by
  obtain ⟨_,_,_,hroot,hpar,rank,hr⟩ := bfs_correct N.graph root
  apply searchParent_eq_treeParent T root _ rank hroot
  · intro v hv
    exact (hpar v hv).mpr (N.connected root v)
  · intro v p hp
    obtain ⟨e,he,hs⟩ := (N.adj_mem p v).mp (hr v p hp).1
    exact ⟨e,he,G.edgeStep_symm hs⟩
  · intro v p hp
    exact (hr v p hp).2

end TreeSearchNetwork

private theorem incidence_total_le {n m : ℕ} (src dst : Fin m → Fin n)
    (edges : List (Fin m)) :
    (∑ v : Fin n, (edges.filter fun e => decide (src e = v ∨ dst e = v)).length) ≤ 2 * edges.length := by
  classical
  induction edges with
  | nil => simp
  | cons e es ih =>
    have hf : (fun v : Fin n => ((e :: es).filter fun j => decide (src j = v ∨ dst j = v)).length) =
        (fun v => (if src e = v ∨ dst e = v then 1 else 0) +
          (es.filter fun j => decide (src j = v ∨ dst j = v)).length) := by
      funext v
      by_cases h : src e = v ∨ dst e = v <;> simp [List.filter_cons,h,Nat.add_comm]
    rw [hf, Finset.sum_add_distrib]
    have he : (∑ v : Fin n, if src e = v ∨ dst e = v then 1 else 0) ≤ 2 := by
      calc
        _ ≤ ∑ v : Fin n, ((if src e = v then 1 else 0) + (if dst e = v then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro v _
          split_ifs <;> omega
        _ = 2 := by rw [Finset.sum_add_distrib]; simp
    simp only [List.length_cons]
    omega

noncomputable def mapOtherEnds (G : Multigraph) (v : Fin G.n) : List (Fin G.m) → Comp (List (Fin G.n))
  | [] => Comp.pure []
  | e :: es => Comp.bind (mapOtherEnds G v es) fun tail =>
      Comp.bind (Comp.emit .arrayRead (G.u e)) fun x =>
        Comp.bind (Comp.emit .arrayRead (G.v e)) fun y =>
          Comp.bind (Comp.emit .wordCmp (decide (x = v))) fun useRight =>
            Comp.bind (Comp.emit .branch useRight) fun useRight' =>
              Comp.emit .arrayWrite ((if useRight' then y else x) :: tail)

@[simp] theorem mapOtherEnds_val (G : Multigraph) (v : Fin G.n) (es : List (Fin G.m)) :
    (mapOtherEnds G v es).val = es.map (G.otherEnd v) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [mapOtherEnds, Comp.bind_val', Comp.emit_val, ih, List.map_cons, Multigraph.otherEnd]
    by_cases h : G.u e = v <;> simp [h]

@[simp] theorem mapOtherEnds_cost (G : Multigraph) (v : Fin G.n) (es : List (Fin G.m)) :
    (mapOtherEnds G v es).cost = 5 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [mapOtherEnds, Comp.bind_cost', Comp.emit_cost, ih, List.length_cons]
    omega

noncomputable def buildNeighborArrays (G : Multigraph) (inc : Fin G.n → List (Fin G.m)) :
    List (Fin G.n) → Comp (Fin G.n → List (Fin G.n))
  | [] => Comp.emitN .arrayWrite G.n (fun _ => [])
  | v :: vs => Comp.bind (buildNeighborArrays G inc vs) fun arrays =>
      Comp.bind (Comp.emit .arrayRead (inc v)) fun edges =>
        Comp.bind (mapOtherEnds G v edges) fun neighbors =>
          Comp.emit .arrayWrite (Function.update arrays v neighbors)

theorem buildNeighborArrays_val (G : Multigraph) (inc : Fin G.n → List (Fin G.m))
    (vs : List (Fin G.n)) (v : Fin G.n) :
    (buildNeighborArrays G inc vs).val v = if v ∈ vs then (inc v).map (G.otherEnd v) else [] := by
  classical
  induction vs with
  | nil => simp [buildNeighborArrays]
  | cons u us ih =>
    simp only [buildNeighborArrays, Comp.bind_val', Comp.emit_val, mapOtherEnds_val]
    by_cases hv : v = u
    · subst v; simp
    · simp [Function.update_of_ne hv, ih, hv]

theorem buildNeighborArrays_cost (G : Multigraph) (inc : Fin G.n → List (Fin G.m))
    (vs : List (Fin G.n)) :
    (buildNeighborArrays G inc vs).cost = G.n + 2 * vs.length + 5 * (vs.map fun v => (inc v).length).sum := by
  induction vs with
  | nil => simp [buildNeighborArrays]
  | cons v vs ih =>
    simp only [buildNeighborArrays, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, mapOtherEnds_cost,
      ih, List.length_cons, List.map_cons, List.sum_cons]
    omega

noncomputable def buildTreeSearchNetwork {G : Multigraph} (T : SpanningTree G) :
    Comp (TreeSearchNetwork T) := by
  classical
  let inc := buildIncidences G.u G.v T.edges.toList
  let adj := buildNeighborArrays G inc.val (List.finRange G.n)
  have hadj : ∀ v, adj.val v =
      (T.edges.toList.filter fun e => decide (G.u e = v ∨ G.v e = v)).map (G.otherEnd v) := by
    intro v
    dsimp only [adj]
    rw [buildNeighborArrays_val]
    simp only [List.mem_finRange, ↓reduceIte]
    dsimp only [inc]
    rw [buildIncidences_val]
  exact
    { val :=
        { adj := adj.val
          adj_mem := by
            intro u v
            rw [hadj]
            constructor
            · intro h
              obtain ⟨e,he,hev⟩ := List.mem_map.mp h
              obtain ⟨he,hi⟩ := List.mem_filter.mp he
              have hstep := G.edgeStep_otherEnd (of_decide_eq_true hi)
              rw [hev] at hstep
              exact ⟨e,Finset.mem_toList.mp he,hstep⟩
            · rintro ⟨e,he,hstep⟩
              have hi : G.u e = u ∨ G.v e = u := by
                rcases hstep with ⟨h,_⟩ | ⟨_,h⟩
                · exact Or.inl h
                · exact Or.inr h
              have ho : G.otherEnd u e = v := by
                unfold Multigraph.otherEnd
                rcases hstep with ⟨h1,h2⟩ | ⟨h1,h2⟩
                · simp [h1,h2]
                · by_cases hx : G.u e = u
                  · simp only [hx, ↓reduceIte]; rw [h2, ← hx, h1]
                  · simp only [hx, ↓reduceIte]; exact h1
              exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨Finset.mem_toList.mpr he,decide_eq_true hi⟩,ho⟩
          adj_size := by
            simp_rw [hadj, List.length_map]
            simpa only [Finset.length_toList] using incidence_total_le G.u G.v T.edges.toList }
      trace := inc.trace ++ adj.trace }

theorem buildTreeSearchNetwork_cost {G : Multigraph} (T : SpanningTree G) :
    (buildTreeSearchNetwork T).cost ≤ 4 * G.n + 17 * T.edges.card := by
  classical
  let inc := buildIncidences G.u G.v T.edges.toList
  have hi := buildIncidences_cost G.u G.v T.edges.toList
  have ha := buildNeighborArrays_cost G inc.val (List.finRange G.n)
  have hsum : ((List.finRange G.n).map fun v => (inc.val v).length).sum ≤ 2 * T.edges.card := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    dsimp only [inc]
    simp_rw [buildIncidences_val]
    simpa only [Finset.length_toList] using incidence_total_le G.u G.v T.edges.toList
  simp only [Finset.length_toList] at hi
  change inc.cost ≤ G.n + 7 * T.edges.card at hi
  simp only [List.length_finRange] at ha
  change (inc.trace ++ (buildNeighborArrays G inc.val (List.finRange G.n)).trace).length ≤ _
  rw [List.length_append]
  change inc.cost + (buildNeighborArrays G inc.val (List.finRange G.n)).cost ≤ _
  omega

/-- Root the actual tree edge adjacency by BFS. The depth field is a ghost
certificate; the returned parent array is the actual BFS result. -/
noncomputable def buildRootedTree {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) :
    Comp (RootedTree G.n) := by
  let prepared := buildTreeSearchNetwork T
  let search := bfs prepared.val.graph root
  have hparent := prepared.val.bfs_parent_eq root
  exact
    { val :=
        { parent := search.val.parent
          depth := (rootedOfTree T root).depth
          depth_root := by
            intro v hv
            rw [hparent] at hv
            exact (rootedOfTree T root).depth_root v hv
          depth_parent := by
            intro v p hp
            rw [hparent] at hp
            exact (rootedOfTree T root).depth_parent v p hp }
      trace := prepared.trace ++ search.trace }

private theorem rootedTree_eq {n : ℕ} (F H : RootedTree n)
    (hp : F.parent = H.parent) (hd : F.depth = H.depth) : F = H := by
  cases F
  cases H
  cases hp
  cases hd
  rfl

@[simp] theorem buildRootedTree_val {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) :
    (buildRootedTree T root).val = rootedOfTree T root := by
  apply rootedTree_eq
  · exact (buildTreeSearchNetwork T).val.bfs_parent_eq root
  · rfl

theorem buildRootedTree_cost {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) :
    (buildRootedTree T root).cost ≤ 39 * G.n + 2 := by
  have hp := buildTreeSearchNetwork_cost T
  have hb := bfs_cost_le (buildTreeSearchNetwork T).val.graph root
  change (bfs (buildTreeSearchNetwork T).val.graph root).cost ≤
    8 * G.n + 5 * (2 * T.edges.card) + 2 at hb
  have hn : 1 ≤ G.n := by have := root.isLt; omega
  have ht := T.card_edges hn
  change ((buildTreeSearchNetwork T).trace ++ (bfs (buildTreeSearchNetwork T).val.graph root).trace).length ≤ _
  rw [List.length_append]
  change (buildTreeSearchNetwork T).cost + (bfs (buildTreeSearchNetwork T).val.graph root).cost ≤ _
  omega

end SSSP.Outer
