import SSSP.Primitives.DirectedAdjacency

/-! Construct a parent-first order from the returned parent array. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def collectParentArcs {n : ℕ} (parent : Fin n → Option (Fin n)) :
    List (Fin n) → Comp (List (Fin n × Fin n))
  | [] => Comp.pure []
  | v :: rest => Comp.bind (collectParentArcs parent rest) fun arcs =>
      Comp.bind (Comp.emit .arrayRead (parent v)) fun p =>
        match p with
        | none => Comp.pure arcs
        | some p => Comp.emit .arrayWrite ((p, v) :: arcs)

theorem collectParentArcs_val {n : ℕ} (parent : Fin n → Option (Fin n)) (vs : List (Fin n)) :
    (collectParentArcs parent vs).val = vs.filterMap (fun v => (parent v).map (fun p => (p,v))) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [collectParentArcs, Comp.bind_val', Comp.emit_val, ih, List.filterMap_cons]
    cases parent v <;> rfl

theorem collectParentArcs_cost {n : ℕ} (parent : Fin n → Option (Fin n)) (vs : List (Fin n)) :
    (collectParentArcs parent vs).cost ≤ 2 * vs.length := by
  induction vs with
  | nil => simp [collectParentArcs]
  | cons v rest ih =>
    simp only [collectParentArcs, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    cases parent v <;> simp only [Comp.pure_cost, Comp.emit_cost] <;> omega

structure ParentGraphData {n : ℕ} (parent : Fin n → Option (Fin n)) where
  adj : Fin n → List (Fin n)
  mem_iff : ∀ p v, v ∈ adj p ↔ parent v = some p
  size_le : (∑ p : Fin n, (adj p).length) ≤ n

namespace ParentGraphData
variable {n : ℕ} {parent : Fin n → Option (Fin n)}
def graph (data : ParentGraphData parent) : Digraph where
  k := n
  l := n
  adj := data.adj
  adj_sum_len := data.size_le

theorem isDAG (data : ParentGraphData parent) (rank : Fin n → ℕ)
    (hrank : ∀ v p, parent v = some p → rank p < rank v) : data.graph.IsDAG := by
  have hwalk : ∀ {u v} (q : data.graph.Walk u v), rank u + q.edges ≤ rank v := by
    intro u v q
    induction q with
    | nil => simp [Digraph.Walk.edges]
    | @cons u v z h rest ih =>
      have hp := (data.mem_iff u v).mp h
      have hh := hrank v u hp
      simp only [Digraph.Walk.edges]
      omega
  intro v q
  have h := hwalk q
  omega
end ParentGraphData

noncomputable def buildParentGraph {n : ℕ} (parent : Fin n → Option (Fin n)) :
    Comp (ParentGraphData parent) :=
  let arcRun := collectParentArcs parent (List.finRange n)
  let arcs : {xs : List (Fin n × Fin n) // xs =
      (List.finRange n).filterMap (fun v => (parent v).map (fun p => (p,v)))} :=
    ⟨arcRun.val, collectParentArcs_val parent _⟩
  Comp.bind (⟨arcs, arcRun.trace⟩ : Comp {xs : List (Fin n × Fin n) // xs =
      (List.finRange n).filterMap (fun v => (parent v).map (fun p => (p,v)))}) fun edges =>
    let adjRun := buildDirectedAdjacency Prod.fst Prod.snd edges.val
    {val := {
      adj := adjRun.val
      mem_iff := by
        intro p v
        rw [buildDirectedAdjacency_mem]
        rw [edges.property]
        simp only [List.mem_filterMap, List.mem_finRange, true_and]
        constructor
        · rintro ⟨⟨a,b⟩, ⟨x,hx⟩, ha,hb⟩
          cases hp : parent x with
          | none => simp [hp] at hx
          | some q =>
            simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
            rcases hx with ⟨hqa,hxb⟩
            simpa only [hqa.trans ha,hxb.trans hb] using hp
        · intro hp
          exact ⟨(p,v),⟨v,by simp [hp]⟩,rfl,rfl⟩
      size_le := by
        change (∑ p : Fin n, ((buildDirectedAdjacency Prod.fst Prod.snd edges.val).val p).length) ≤ n
        simp_rw [buildDirectedAdjacency_val]
        rw [directedAdjacency_sum_length, edges.property]
        exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange (n := n))
    }, trace := adjRun.trace}

theorem buildParentGraph_cost {n : ℕ} (parent : Fin n → Option (Fin n)) :
    (buildParentGraph parent).cost ≤ 7 * n := by
  have hc := collectParentArcs_cost parent (List.finRange n)
  have hl : (collectParentArcs parent (List.finRange n)).val.length ≤ n := by
    rw [collectParentArcs_val]
    exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange (n := n))
  have ha := buildDirectedAdjacency_cost Prod.fst Prod.snd
    (collectParentArcs parent (List.finRange n)).val
  simp only [List.length_finRange] at hc
  unfold buildParentGraph
  rw [Comp.bind_cost']
  change (collectParentArcs parent (List.finRange n)).cost +
    (buildDirectedAdjacency Prod.fst Prod.snd
      (collectParentArcs parent (List.finRange n)).val).cost ≤ _
  omega

structure ParentOrder {n : ℕ} (parent : Fin n → Option (Fin n)) where
  vertices : List (Fin n)
  perm : vertices.Perm (List.finRange n)
  before : ∀ v p, parent v = some p → vertices.idxOf p < vertices.idxOf v

noncomputable def buildParentOrder {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    Comp (ParentOrder parent) :=
  Comp.bind (buildParentGraph parent) fun data =>
    let run := topoSortDAG data.graph (data.isDAG rank hrank)
    let spec := topoSortDAG_correct data.graph (data.isDAG rank hrank)
    {val := {
      vertices := run.val
      perm := spec.1
      before := fun v p hp => spec.2 p v ((data.mem_iff p v).mpr hp)
    }, trace := run.trace}

theorem buildParentOrder_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    (buildParentOrder parent rank hrank).cost ≤ 21 * n + 1 := by
  have hg := buildParentGraph_cost parent
  let data := (buildParentGraph parent).val
  have ht := topoSortDAG_cost_le data.graph (data.isDAG rank hrank)
  unfold buildParentOrder
  rw [Comp.bind_cost']
  change (buildParentGraph parent).cost +
    (topoSortDAG data.graph (data.isDAG rank hrank)).cost ≤ _
  change (topoSortDAG data.graph (data.isDAG rank hrank)).cost ≤ 6 * n + 8 * n + 1 at ht
  omega

end SSSP.Primitives
