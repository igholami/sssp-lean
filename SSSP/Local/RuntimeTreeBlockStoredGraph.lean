import SSSP.Local.RuntimeTreeBlockBuckets

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (data : RuntimeMemberData partition.stateBlock)
  (arcs : List (StoredArcRecord P)) (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind)

structure RuntimeStoredBlockGraph (B : Fin partition.size) where
  edges : Array (StoredRuntimeTreeEdge (data.members B).size)
  graph : Multigraph
  graph_eq : graph=(buildStoredRuntimeBlockGraph edges).val
  values : edges.toList.map (fun e =>
    ((data.members B)[e.source.val],(data.members B)[e.target.val],e.weight)) =
      (buildRuntimeInternalBuckets P index partition.stateBlock arcs).val B

def buildRuntimeStoredBlockGraph
    (buckets : Fin partition.size → List (Fin n × Fin n × ℝ))
    (hbuckets : ∀B,buckets B=(buildRuntimeInternalBuckets P index partition.stateBlock arcs).val B)
    (B : Fin partition.size) :
    Comp (RuntimeStoredBlockGraph P index partition data arcs B) :=
  let raw := Comp.emit .arrayRead (buckets B)
  let edges := buildRuntimeLocalEdgeArray partition.stateBlock data B
    raw.val (by
      intro r hr
      apply runtimeInternalBucket_valid P index partition arcs ha B r
      rw [← hbuckets B]
      exact hr)
  let graph := buildStoredRuntimeBlockGraph edges.val
  { val := { edges := edges.val
             graph := graph.val
             graph_eq := rfl
             values := (buildRuntimeLocalEdgeArray_values partition.stateBlock data B _ _).trans (hbuckets B) }
    trace := raw.trace++edges.trace++graph.trace }

end SSSP.Local
