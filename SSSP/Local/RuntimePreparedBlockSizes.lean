import SSSP.Local.RuntimeTreeBlockPreparation

/-! Aggregate dimensions of the actual stored block graphs. Vertex packs
partition the dense state array and each retained intrastate row occurs once. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (data : RuntimeMemberData partition.stateBlock) (arcs : List (StoredArcRecord P))

 theorem runtimeStoredGraph_edge_count (B : Fin partition.size)
    (stored : RuntimeStoredBlockGraph P index partition data arcs B) :
    stored.graph.m=((buildRuntimeInternalBuckets P index partition.stateBlock arcs).val B).length := by
  rw [stored.graph_eq]
  change stored.edges.size=_
  have h := congrArg List.length stored.values
  simpa only [List.length_map,Array.length_toList] using h

variable (ha : ∀x y kind,(x,y,kind)∈arcs ↔P.HasArc x y kind)

 theorem prepareRuntimeTreeBlockInputs_sizes_sum :
    (∑B : Fin partition.size,((prepareRuntimeTreeBlockInputs P index partition arcs ha).val B).graph.n)=n := by
  let members := buildRuntimeMemberData partition.stateBlock
  let graphs := buildRuntimeStoredBlockGraphTable P index partition members.val arcs ha
  change (∑B : Fin partition.size,(graphs.val B).graph.n)=n
  simp_rw [runtimeStoredGraph_size]
  have h := members.val.total_size
  rw [←List.ofFn_eq_map,List.sum_ofFn] at h
  exact h

 theorem prepareRuntimeTreeBlockInputs_edges_sum_le :
    (∑B : Fin partition.size,((prepareRuntimeTreeBlockInputs P index partition arcs ha).val B).graph.m)≤ arcs.length := by
  let members := buildRuntimeMemberData partition.stateBlock
  let graphs := buildRuntimeStoredBlockGraphTable P index partition members.val arcs ha
  change (∑B : Fin partition.size,(graphs.val B).graph.m)≤ arcs.length
  simp_rw [runtimeStoredGraph_edge_count]
  have h := buildRuntimeInternalBuckets_total_length P index partition.stateBlock arcs
  rw [←List.ofFn_eq_map,List.sum_ofFn] at h
  exact h
end SSSP.Local
