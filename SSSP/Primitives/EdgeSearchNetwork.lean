import SSSP.Outer.TreeRooting
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Outer
open scoped Classical

structure EdgeSearchNetwork (G : Multigraph) (edges : List (Fin G.m)) where
  adj : Fin G.n → List (Fin G.n)
  adj_mem : ∀ u v, v ∈ adj u ↔ ∃ e ∈ edges, G.EdgeStep u v e
  adj_size : (∑ u : Fin G.n, (adj u).length) ≤ 2 * edges.length

namespace EdgeSearchNetwork
variable {G : Multigraph} {edges : List (Fin G.m)} (N : EdgeSearchNetwork G edges)
def graph : Digraph where
  k := G.n
  l := 2 * edges.length
  adj := N.adj
  adj_sum_len := N.adj_size

private def liftWalk : ∀ {u v} (p : G.Walk u v), WalkUsesOnly edges.toFinset p → N.graph.Walk u v
  | _, _, .nil _, _ => .nil _
  | _, _, .cons e h p, hp => .cons
      ((N.adj_mem _ _).mpr ⟨e,List.mem_toFinset.mp hp.1,h⟩) (liftWalk p hp.2)

theorem reachable_of_reachableIn {u v : Fin G.n}
    (h : ReachableIn G edges.toFinset u v) : N.graph.Reachable u v := by
  obtain ⟨p,hp⟩ := h
  exact ⟨N.liftWalk p hp⟩
end EdgeSearchNetwork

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

noncomputable def buildEdgeSearchNetwork (G : Multigraph) (edges : List (Fin G.m)) :
    Comp (EdgeSearchNetwork G edges) := by
  classical
  let inc := buildIncidences G.u G.v edges
  let adj := buildNeighborArrays G inc.val (List.finRange G.n)
  have hadj : ∀ v, adj.val v =
      (edges.filter fun e => decide (G.u e = v ∨ G.v e = v)).map (G.otherEnd v) := by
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
              exact ⟨e,he,hstep⟩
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
              exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true hi⟩,ho⟩
          adj_size := by
            simp_rw [hadj, List.length_map]
            simpa only [] using incidence_total_le G.u G.v edges }
      trace := inc.trace ++ adj.trace }

theorem buildEdgeSearchNetwork_cost (G : Multigraph) (edges : List (Fin G.m)) :
    (buildEdgeSearchNetwork G edges).cost ≤ 4 * G.n + 17 * edges.length := by
  classical
  let inc := buildIncidences G.u G.v edges
  have hi := buildIncidences_cost G.u G.v edges
  have ha := buildNeighborArrays_cost G inc.val (List.finRange G.n)
  have hsum : ((List.finRange G.n).map fun v => (inc.val v).length).sum ≤ 2 * edges.length := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    dsimp only [inc]
    simp_rw [buildIncidences_val]
    simpa only [] using incidence_total_le G.u G.v edges
  change inc.cost ≤ G.n + 7 * edges.length at hi
  simp only [List.length_finRange] at ha
  change (inc.trace ++ (buildNeighborArrays G inc.val (List.finRange G.n)).trace).length ≤ _
  rw [List.length_append]
  change inc.cost + (buildNeighborArrays G inc.val (List.finRange G.n)).cost ≤ _
  omega


end SSSP.Primitives
