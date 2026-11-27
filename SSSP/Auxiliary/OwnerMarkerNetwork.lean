import SSSP.Auxiliary.OwnerMarkerConstruction
import SSSP.Primitives.DirectedAdjacency

/-! Marker-chain edges and topological sorting on actual allocated IDs.
Inputs must supply the retained interpiece edges and their timing certificate;
the builder does not read adjacency from the semantic `markerDAG` definition. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

def copyMarkerChainEdges {size : ℕ} :
    List (Fin size) → List (Fin size × Fin size) → Comp (List (Fin size × Fin size))
  | [], tail => Comp.pure tail
  | [_], tail => Comp.pure tail
  | a :: b :: rest, tail =>
      Comp.bind (Comp.emitN .arrayRead 2 (a,b)) fun edge =>
      Comp.bind (copyMarkerChainEdges (b :: rest) tail) fun remaining =>
        Comp.emit .arrayWrite (edge :: remaining)

theorem copyMarkerChainEdges_val {size : ℕ} (chain : List (Fin size))
    (tail : List (Fin size × Fin size)) :
    (copyMarkerChainEdges chain tail).val = chain.zip chain.tail ++ tail := by
  induction chain with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest =>
          simp only [copyMarkerChainEdges,Comp.bind_val',Comp.emitN_val,Comp.emit_val,
            ih,List.zip_cons_cons,List.tail_cons,List.cons_append]

theorem copyMarkerChainEdges_cost {size : ℕ} (chain : List (Fin size))
    (tail : List (Fin size × Fin size)) :
    (copyMarkerChainEdges chain tail).cost = 3 * (chain.length - 1) := by
  induction chain with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest =>
          simp only [copyMarkerChainEdges,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,
            Comp.emit_cost,ih,List.length_cons]
          omega

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def ownerStoredMarkerGraph
    (arrays : OwnerMarkerArrays (D := D) (cert := cert))
    (edges : List (Fin arrays.size × Fin arrays.size)) : Digraph :=
  (buildDirectedGraph Prod.fst Prod.snd edges).val

theorem ownerStoredMarkerGraph_adj
    (arrays : OwnerMarkerArrays (D := D) (cert := cert))
    (edges : List (Fin arrays.size × Fin arrays.size)) (x y : Fin arrays.size) :
    y ∈ (ownerStoredMarkerGraph arrays edges).adj x ↔ (x,y) ∈ edges := by
  change y ∈ (buildDirectedAdjacency Prod.fst Prod.snd edges).val x ↔ _
  rw [buildDirectedAdjacency_mem]
  constructor
  · rintro ⟨⟨a,c⟩,he,ha,hc⟩
    dsimp only at ha hc
    simpa only [ha,hc] using he
  · intro he
    exact ⟨(x,y),he,rfl,rfl⟩

theorem ownerStoredMarkerGraph_isDAG
    (arrays : OwnerMarkerArrays (D := D) (cert := cert))
    (edges : List (Fin arrays.size × Fin arrays.size))
    (htime : ∀ edge ∈ edges, (arrays.labels edge.1).2 < (arrays.labels edge.2).2) :
    (ownerStoredMarkerGraph arrays edges).IsDAG := by
  let Q := ownerStoredMarkerGraph arrays edges
  have hwalk : ∀ {x y : Fin Q.k} (walk : Q.Walk x y),
      0 < walk.edges → (arrays.labels x).2 < (arrays.labels y).2 := by
    intro x y walk
    induction walk with
    | nil => simp [Digraph.Walk.edges]
    | @cons x y z edge rest ih =>
        intro hpos
        have hhead := htime (x,y) ((ownerStoredMarkerGraph_adj arrays edges x y).mp edge)
        cases rest with
        | nil => exact hhead
        | cons next tail => exact hhead.trans (ih (by simp [Digraph.Walk.edges]))
  intro x walk
  by_contra hn
  exact (lt_irrefl (arrays.labels x).2) (hwalk walk (by omega))

structure OwnerMarkerNetwork (size : ℕ) where
  adjacency : Fin size → List (Fin size)
  edgeCount : ℕ
  adjacency_size : (∑ i, (adjacency i).length) ≤ edgeCount
  order : List (Fin size)
  order_perm : order.Perm (List.finRange size)
  order_topo : ∀ i j, j ∈ adjacency i → order.idxOf i < order.idxOf j

noncomputable def buildOwnerMarkerNetwork
    (arrays : OwnerMarkerArrays (D := D) (cert := cert))
    (edges : List (Fin arrays.size × Fin arrays.size))
    (htime : ∀ edge ∈ edges, (arrays.labels edge.1).2 < (arrays.labels edge.2).2) :
    Comp (OwnerMarkerNetwork arrays.size) :=
  let graph := buildDirectedGraph Prod.fst Prod.snd edges
  let order := topoSortDAG graph.val (ownerStoredMarkerGraph_isDAG arrays edges htime)
  { val :=
      { adjacency := graph.val.adj
        edgeCount := edges.length
        adjacency_size := graph.val.adj_sum_len
        order := order.val
        order_perm := (topoSortDAG_correct graph.val (ownerStoredMarkerGraph_isDAG arrays edges htime)).1
        order_topo := (topoSortDAG_correct graph.val (ownerStoredMarkerGraph_isDAG arrays edges htime)).2 }
    trace := graph.trace ++ order.trace }

theorem buildOwnerMarkerNetwork_cost
    (arrays : OwnerMarkerArrays (D := D) (cert := cert))
    (edges : List (Fin arrays.size × Fin arrays.size))
    (htime : ∀ edge ∈ edges, (arrays.labels edge.1).2 < (arrays.labels edge.2).2) :
    (buildOwnerMarkerNetwork arrays edges htime).cost ≤ 8 * arrays.size + 12 * edges.length + 1 := by
  have hg := buildDirectedGraph_cost Prod.fst Prod.snd edges
  have ht := topoSortDAG_cost_le (ownerStoredMarkerGraph arrays edges)
    (ownerStoredMarkerGraph_isDAG arrays edges htime)
  unfold buildOwnerMarkerNetwork
  simp only [Comp.cost,List.length_append]
  change (buildDirectedGraph Prod.fst Prod.snd edges).cost +
    (topoSortDAG (ownerStoredMarkerGraph arrays edges) (ownerStoredMarkerGraph_isDAG arrays edges htime)).cost ≤ _
  change (topoSortDAG (ownerStoredMarkerGraph arrays edges) _).cost ≤
    6 * arrays.size + 8 * edges.length + 1 at ht
  rw [hg]
  omega

/-- The returned order satisfies the scheduler's paper-graph condition once
the retained edge array is shown to contain precisely the physical arcs. -/
theorem buildOwnerMarkerNetwork_paper_topo
    (arrays : OwnerMarkerArrays (D := D) (cert := cert))
    (edges : List (Fin arrays.size × Fin arrays.size))
    (htime : ∀ edge ∈ edges, (arrays.labels edge.1).2 < (arrays.labels edge.2).2)
    (equiv : Fin arrays.size ≃ Fin (markerDAG D cert).k)
    (hedges : ∀ i j, (i,j) ∈ edges ↔ equiv j ∈ (markerDAG D cert).adj (equiv i)) :
    ∀ i j, equiv j ∈ (markerDAG D cert).adj (equiv i) →
      (buildOwnerMarkerNetwork arrays edges htime).val.order.idxOf i <
        (buildOwnerMarkerNetwork arrays edges htime).val.order.idxOf j := by
  intro i j he
  apply (buildOwnerMarkerNetwork arrays edges htime).val.order_topo
  exact (ownerStoredMarkerGraph_adj arrays edges i j).mpr ((hedges i j).mpr he)

end SSSP.Auxiliary
