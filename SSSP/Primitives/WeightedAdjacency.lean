import SSSP.Primitives.SearchSelect
import SSSP.Primitives.BucketConstruction

namespace SSSP.Primitives
open SSSP.Model

/-- Construct weighted outgoing lists using actual endpoint and weight reads. -/
noncomputable def buildWeightedAdjacency {α : Type} {n : ℕ}
    (src dst : α → Fin n) (weight : α → ℝ) : List α → Comp (Fin n → List (Fin n × ℝ))
  | [] => Comp.emitN .arrayWrite n (fun _ => [])
  | e :: rest =>
    Comp.bind (buildWeightedAdjacency src dst weight rest) fun adj =>
    Comp.bind (Comp.emit .arrayRead (src e)) fun x =>
    Comp.bind (Comp.emit .arrayRead (dst e)) fun y =>
    Comp.bind (Comp.emit .realCopy (weight e)) fun w =>
    Comp.bind (Comp.emit .arrayRead (adj x)) fun old =>
      Comp.emit .arrayWrite (Function.update adj x ((y,w) :: old))

theorem buildWeightedAdjacency_val {α : Type} {n : ℕ}
    (src dst : α → Fin n) (weight : α → ℝ) (edges : List α) (x : Fin n) :
    (buildWeightedAdjacency src dst weight edges).val x =
      (edges.filter (fun e => decide (src e = x))).map (fun e => (dst e,weight e)) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [buildWeightedAdjacency, Comp.bind_val', Comp.emit_val]
    by_cases hx : x = src e
    · subst x; simp [ih]
    · simp [Function.update_of_ne hx, Ne.symm hx, ih]

theorem buildWeightedAdjacency_cost {α : Type} {n : ℕ}
    (src dst : α → Fin n) (weight : α → ℝ) (edges : List α) :
    (buildWeightedAdjacency src dst weight edges).cost = n + 5 * edges.length := by
  induction edges with
  | nil => simp [buildWeightedAdjacency, Comp.emitN_cost]
  | cons e rest ih =>
    simp only [buildWeightedAdjacency, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, ih, List.length_cons]
    omega

noncomputable def buildWeightedGraph {α : Type} {n : ℕ}
    (src dst : α → Fin n) (weight : α → ℝ) (edges : List α)
    (hweight : ∀ e ∈ edges, 0 ≤ weight e) : Comp WeightedDigraph :=
  let adj := buildWeightedAdjacency src dst weight edges
  { val :=
      { k := n
        l := edges.length
        adj := adj.val
        w_nonneg := by
          intro x p hp
          change p ∈ (buildWeightedAdjacency src dst weight edges).val x at hp
          rw [buildWeightedAdjacency_val] at hp
          obtain ⟨e, he, hpair⟩ := List.mem_map.mp hp
          have he0 := (List.mem_filter.mp he).1
          have hpw : weight e = p.2 := congrArg Prod.snd hpair
          rw [← hpw]
          exact hweight e he0
        adj_sum_len := by
          change (∑ x : Fin n, ((buildWeightedAdjacency src dst weight edges).val x).length) ≤ edges.length
          simp_rw [buildWeightedAdjacency_val]
          exact le_of_eq (bucket_sum_length src (fun e => (dst e,weight e)) edges) }
    trace := adj.trace }

@[simp] theorem buildWeightedGraph_cost {α : Type} {n : ℕ}
    (src dst : α → Fin n) (weight : α → ℝ) (edges : List α) (hweight) :
    (buildWeightedGraph src dst weight edges hweight).cost = n + 5 * edges.length :=
  buildWeightedAdjacency_cost src dst weight edges

theorem buildWeightedGraph_mem {α : Type} {n : ℕ}
    (src dst : α → Fin n) (weight : α → ℝ) (edges : List α) (hweight)
    (x y : Fin n) (w : ℝ) :
    (y,w) ∈ (buildWeightedGraph src dst weight edges hweight).val.adj x ↔
      ∃ e ∈ edges, src e = x ∧ dst e = y ∧ weight e = w := by
  change (y,w) ∈ (buildWeightedAdjacency src dst weight edges).val x ↔ _
  rw [buildWeightedAdjacency_val]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨e, ⟨he,hx⟩, hy, hw⟩
    exact ⟨e,he,hx,hy,hw⟩
  · rintro ⟨e,he,hx,hy,hw⟩
    exact ⟨e,⟨he,hx⟩,hy,hw⟩

end SSSP.Primitives
