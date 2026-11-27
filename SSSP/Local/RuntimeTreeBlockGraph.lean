import SSSP.Primitives.AdjacencyConstruction
import SSSP.Primitives.MSTSelection
import SSSP.Local.RuntimeBlockPartition
import SSSP.Local.LocalMacroFreeGraph
import SSSP.Outer.EmbeddedTreeBlock
import SSSP.Outer.StoredRootedWeightedTree

/-! Undirected block graphs and MST selection over runtime identifiers. The
canonical quotient numbering is absent from the construction interface. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

structure StoredRuntimeTreeEdge (n : ℕ) where
  source : Fin n
  target : Fin n
  weight : ℝ
  nonnegative : 0≤weight

private theorem runtimeIncidenceTotal {n m : ℕ} (source target : Fin m → Fin n) :
    (∑v : Fin n, ((List.finRange m).filter (fun e => decide (source e=v ∨ target e=v))).length) ≤ 2*m := by
  have h : ∀ edges : List (Fin m),
      (∑v : Fin n, (edges.filter (fun e => decide (source e=v ∨ target e=v))).length) ≤ 2*edges.length := by
    intro edges
    induction edges with
    | nil => simp
    | cons e es ih =>
      have he : ∀v : Fin n,
          ((e::es).filter (fun j => decide (source j=v ∨ target j=v))).length =
          (if source e=v ∨ target e=v then 1 else 0) +
          (es.filter (fun j => decide (source j=v ∨ target j=v))).length := by
        intro v
        by_cases hv : source e=v ∨ target e=v <;> simp [hv,Nat.add_comm]
      simp only [he,Finset.sum_add_distrib,List.length_cons]
      have hh : (∑v : Fin n, if source e=v ∨ target e=v then 1 else 0) ≤ 2 := by
        calc _ ≤ ∑v : Fin n, ((if source e=v then 1 else 0)+(if target e=v then 1 else 0)) := by
                apply Finset.sum_le_sum
                intro v _
                split_ifs <;> omega
             _ = 2 := by rw [Finset.sum_add_distrib];simp
      omega
  simpa only [List.length_finRange] using h (List.finRange m)

def buildStoredRuntimeBlockGraph {n : ℕ} (edges : Array (StoredRuntimeTreeEdge n)) : Comp Multigraph :=
  let source : Fin edges.size → Fin n := fun e => edges[e.val].source
  let target : Fin edges.size → Fin n := fun e => edges[e.val].target
  let incidence := buildIncidences source target (List.finRange edges.size)
  { val :=
      { n := n
        m := edges.size
        u := source
        v := target
        w := fun e => edges[e.val].weight
        w_nonneg := fun e => edges[e.val].nonnegative
        adj := incidence.val
        adj_mem := by
          intro v e
          rw [buildIncidences_val]
          simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
        adj_nodup := by
          intro v
          rw [buildIncidences_val]
          exact (List.nodup_finRange _).filter _
        adj_sum_len := by
          change (∑v : Fin n, ((buildIncidences source target (List.finRange edges.size)).val v).length) ≤ 2*edges.size
          simp_rw [buildIncidences_val]
          exact runtimeIncidenceTotal source target }
    trace := incidence.trace }

theorem buildStoredRuntimeBlockGraph_cost {n : ℕ} (edges : Array (StoredRuntimeTreeEdge n)) :
    (buildStoredRuntimeBlockGraph edges).cost ≤ n+7*edges.size := by
  change (buildIncidences (fun e : Fin edges.size => edges[e.val].source)
    (fun e : Fin edges.size => edges[e.val].target) (List.finRange edges.size)).cost ≤ _
  simpa only [List.length_finRange] using buildIncidences_cost
    (fun e : Fin edges.size => edges[e.val].source)
    (fun e : Fin edges.size => edges[e.val].target) (List.finRange edges.size)

variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (arcs : List (RadialArcRecord P))

/-- Stored local graph, embedding array, and representation certificates before
MST computation. `connected` and arc fields are proofs about the supplied
graph; they do not supply its endpoints or edge weights. -/
structure RuntimeTreeBlockInput (B : Fin partition.size) where
  graph : Multigraph
  root : Fin graph.n
  embed : Fin graph.n → Fin n
  injective : Function.Injective embed
  range_iff : ∀v, partition.stateBlock v=B ↔ ∃i,embed i=v
  local_arc : ∀i j e,graph.EdgeStep i j e →
    (embed j,graph.w e)∈(radialMacroFreeGraph P index arcs).adj (embed i)
  internal_arc : ∀u v w,partition.stateBlock u=B → partition.stateBlock v=B →
    (v,w)∈(radialMacroFreeGraph P index arcs).adj u →
    ∃i j e,embed i=u ∧ embed j=v ∧ graph.EdgeStep i j e ∧ graph.w e=w
  connected : ∀u v,graph.Reachable u v

structure RuntimeSelectedTreeBlock (B : Fin partition.size) where
  block : EmbeddedTreeBlock (radialMacroFreeGraph P index arcs) (fun v => partition.stateBlock v=B)
  selected : List (Fin block.graph.m)
  selected_nodup : selected.Nodup
  selected_spec : selected.toFinset=block.tree.edges

noncomputable def buildRuntimeSelectedTreeBlock {B : Fin partition.size}
    (input : RuntimeTreeBlockInput P index partition arcs B) :
    Comp (RuntimeSelectedTreeBlock P index partition arcs B) :=
  Comp.bind (buildMSTSelection input.graph input.connected (by have := input.root.isLt;omega)) fun selected =>
    Comp.bind (buildStoredRootedWeightedTree selected.tree input.root selected.selected
      selected.selected_nodup selected.selected_spec) fun rooted =>
    Comp.pure
      { block :=
          { graph := input.graph
            tree := selected.tree
            isMST := by rw [selected.tree_eq]; exact buildMST_isMST input.graph input.connected _
            root := input.root
            rooted := rooted
            embed := input.embed
            injective := input.injective
            range_iff := input.range_iff
            local_arc := input.local_arc
            internal_arc := input.internal_arc }
        selected := selected.selected
        selected_nodup := selected.selected_nodup
        selected_spec := selected.selected_spec }

noncomputable def buildRuntimeTreeBlock {B : Fin partition.size}
    (input : RuntimeTreeBlockInput P index partition arcs B) :
    Comp (EmbeddedTreeBlock (radialMacroFreeGraph P index arcs) (fun v => partition.stateBlock v=B)) :=
  Comp.bind (buildRuntimeSelectedTreeBlock P index partition arcs input) fun selected =>
    Comp.pure selected.block

theorem buildRuntimeSelectedTreeBlock_cost {B : Fin partition.size}
    (input : RuntimeTreeBlockInput P index partition arcs B) :
    let selected := buildMSTSelection input.graph input.connected (by have := input.root.isLt;omega)
    (buildRuntimeSelectedTreeBlock P index partition arcs input).cost = selected.cost+
      (buildStoredRootedWeightedTree selected.val.tree input.root selected.val.selected
        selected.val.selected_nodup selected.val.selected_spec).cost := by
  simp only [buildRuntimeSelectedTreeBlock,Comp.bind_cost',Comp.pure_cost,Nat.add_zero]

theorem buildRuntimeSelectedTreeBlock_cost_le {B : Fin partition.size}
    (input : RuntimeTreeBlockInput P index partition arcs B) :
    (buildRuntimeSelectedTreeBlock P index partition arcs input).cost ≤
      (buildMSTSelection input.graph input.connected (by have := input.root.isLt;omega)).cost+78*input.graph.n+3 := by
  rw [buildRuntimeSelectedTreeBlock_cost]
  have h := buildStoredRootedWeightedTree_cost
    (buildMSTSelection input.graph input.connected (by have := input.root.isLt;omega)).val.tree input.root
    (buildMSTSelection input.graph input.connected (by have := input.root.isLt;omega)).val.selected
    (buildMSTSelection input.graph input.connected (by have := input.root.isLt;omega)).val.selected_nodup
    (buildMSTSelection input.graph input.connected (by have := input.root.isLt;omega)).val.selected_spec
  omega

theorem buildRuntimeTreeBlock_cost {B : Fin partition.size}
    (input : RuntimeTreeBlockInput P index partition arcs B) :
    (buildRuntimeTreeBlock P index partition arcs input).cost =
      (buildRuntimeSelectedTreeBlock P index partition arcs input).cost := by
  simp only [buildRuntimeTreeBlock,Comp.bind_cost',Comp.pure_cost,Nat.add_zero]

end SSSP.Local
