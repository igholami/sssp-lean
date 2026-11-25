import SSSP.Primitives.SearchSelect

namespace SSSP.Primitives
open SSSP.Model

/-- Build directed incidence lists in one traversal, retaining parallel arcs. -/
def buildDirectedAdjacency {α : Type} {n : ℕ} (src dst : α → Fin n) :
    List α → Comp (Fin n → List (Fin n))
  | [] => Comp.emitN .arrayWrite n (fun _ => [])
  | e :: rest =>
    Comp.bind (buildDirectedAdjacency src dst rest) fun adj =>
    Comp.bind (Comp.emit .arrayRead (src e)) fun x =>
    Comp.bind (Comp.emit .arrayRead (dst e)) fun y =>
    Comp.bind (Comp.emit .arrayRead (adj x)) fun old =>
      Comp.emit .arrayWrite (Function.update adj x (y :: old))

theorem buildDirectedAdjacency_val {α : Type} {n : ℕ} (src dst : α → Fin n)
    (edges : List α) (z : Fin n) :
    (buildDirectedAdjacency src dst edges).val z =
      (edges.filter (fun e => decide (src e = z))).map dst := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [buildDirectedAdjacency, Comp.bind_val', Comp.emit_val]
    by_cases hz : z = src e
    · subst z
      simp [ih]
    · simp [Function.update_of_ne hz, Ne.symm hz, ih]

theorem buildDirectedAdjacency_cost {α : Type} {n : ℕ} (src dst : α → Fin n)
    (edges : List α) : (buildDirectedAdjacency src dst edges).cost = n + 4 * edges.length := by
  induction edges with
  | nil => simp [buildDirectedAdjacency, Comp.emitN_cost]
  | cons e rest ih =>
    simp only [buildDirectedAdjacency, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, ih, List.length_cons]
    omega

theorem directedAdjacency_sum_length {α : Type} {n : ℕ} (src dst : α → Fin n)
    (edges : List α) :
    (∑ z : Fin n, ((edges.filter (fun e => decide (src e = z))).map dst).length) = edges.length := by
  induction edges with
  | nil => simp
  | cons e rest ih =>
    have heq : ∀ z : Fin n,
        (((e :: rest).filter (fun a => decide (src a = z))).map dst).length =
        (if src e = z then 1 else 0) + ((rest.filter (fun a => decide (src a = z))).map dst).length := by
      intro z
      by_cases hz : src e = z <;> simp [hz, Nat.add_comm]
    simp_rw [heq]
    rw [Finset.sum_add_distrib, ih]
    simp [Nat.add_comm]

theorem buildDirectedAdjacency_mem {α : Type} {n : ℕ} (src dst : α → Fin n)
    (edges : List α) (x y : Fin n) :
    y ∈ (buildDirectedAdjacency src dst edges).val x ↔
      ∃ e ∈ edges, src e = x ∧ dst e = y := by
  rw [buildDirectedAdjacency_val]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, hx⟩, hy⟩
    exact ⟨e, he, hx, hy⟩
  · rintro ⟨e, he, hx, hy⟩
    exact ⟨e, ⟨he, hx⟩, hy⟩

/-- The directed graph uses exactly the adjacency array returned by the scan. -/
def buildDirectedGraph {α : Type} {n : ℕ} (src dst : α → Fin n)
    (edges : List α) : Comp (Digraph) :=
  let adj := buildDirectedAdjacency src dst edges
  {val :=
    { k := n
      l := edges.length
      adj := adj.val
      adj_sum_len := by
        change (∑ z : Fin n, ((buildDirectedAdjacency src dst edges).val z).length) ≤ edges.length
        simp_rw [buildDirectedAdjacency_val]
        exact le_of_eq (directedAdjacency_sum_length src dst edges) }
   trace := adj.trace}

@[simp] theorem buildDirectedGraph_cost {α : Type} {n : ℕ} (src dst : α → Fin n)
    (edges : List α) : (buildDirectedGraph src dst edges).cost = n + 4 * edges.length :=
  buildDirectedAdjacency_cost src dst edges

end SSSP.Primitives
