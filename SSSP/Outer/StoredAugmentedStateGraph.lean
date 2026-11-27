import SSSP.Outer.StoredAugmentedNetworkCost
import SSSP.Outer.StoredAugmentedProjectionCost
import SSSP.Evaluation.Hierarchy
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

structure StoredAugmentedStateGraph where
  network : StoredAugmentedNetwork data
  physical : Fin data.size→Fin G.n
  physical_eq : ∀i,physical i=augPhys D cert hmst (data.index.symm i)

variable {data}

/-- Package only the returned arrays. The augmented relation and its walk
projection supply erased correctness proofs for these actual numeric records. -/
def StoredAugmentedStateGraph.graph (output : StoredAugmentedStateGraph data) : StateGraph G.toMultigraph where
  N:=data.size
  M:=output.network.arcs.size
  src:=fun e=>output.network.arcs[e.val].source
  dst:=fun e=>output.network.arcs[e.val].target
  len:=fun e=>output.network.arcs[e.val].length
  len_nonneg:=fun e=>(output.network.arcs[e.val].length_eq).symm ▸ augArcLen_nonneg D cert hmst _
  proj:=output.physical
  arc_feasible:=by
    intro e
    rw [output.physical_eq,output.physical_eq]
    have walk:=AugStateWalk.projectArc (output.network.arcs[e.val].valid)
    have hd:=G.toMultigraph.dist_le_walk walk.val
    rw [walk.property,←output.network.arcs[e.val].length_eq] at hd
    exact hd
  outAdj:=output.network.outgoing
  outAdj_mem:=by
    intro v e
    rw [output.network.outgoing_eq]
    simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  outAdj_nodup:=by
    intro v
    rw [output.network.outgoing_eq]
    exact (List.nodup_finRange _).filter _
  outAdj_sum_len:=by
    simp_rw [output.network.outgoing_eq]
    have hh:=bucket_sum_length (fun e : Fin output.network.arcs.size=>output.network.arcs[e.val].source) id
      (List.finRange output.network.arcs.size)
    simpa only [List.map_id,List.length_finRange] using hh

noncomputable def buildStoredAugmentedStateGraph
    (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
    (data : StoredAugmentedStatePacking D cert hmst input.packing)
    (network : Comp (StoredAugmentedNetwork data)) : Comp (StoredAugmentedStateGraph data) :=
  Comp.bind network fun network=>
    let physical:=buildStoredAugmentedProjection input data
    {val:=⟨network,physical.val.val,physical.val.property⟩,trace:=physical.trace}

 theorem buildStoredAugmentedStateGraph_cost
    (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
    (data : StoredAugmentedStatePacking D cert hmst input.packing)
    (network : Comp (StoredAugmentedNetwork data)) :
    (buildStoredAugmentedStateGraph input data network).cost≤network.cost+54*G.n := by
  unfold buildStoredAugmentedStateGraph
  rw [Comp.bind_cost']
  exact Nat.add_le_add_left (buildStoredAugmentedProjection_cost input data) _

noncomputable def computeStoredAugmentedStateGraph
    {tables : AuxEdgeTables D cert} (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
    (data : StoredAugmentedStatePacking D cert hmst input.packing)
    (edges : StoredPrunedIncidences D cert tables) (tree : StoredOwnerTreeData D)
    (index : StoredPrunedEdgeIndex D cert) : Comp (StoredAugmentedStateGraph data) :=
  buildStoredAugmentedStateGraph input data
    (buildStoredAugmentedNetwork data edges tree index input.arcs input.arcs_complete)

 theorem computeStoredAugmentedStateGraph_cost
    {tables : AuxEdgeTables D cert} (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
    (data : StoredAugmentedStatePacking D cert hmst input.packing)
    (edges : StoredPrunedIncidences D cert tables) (tree : StoredOwnerTreeData D)
    (index : StoredPrunedEdgeIndex D cert) :
    (computeStoredAugmentedStateGraph input data edges tree index).cost≤29*input.arcs.length+269*G.n := by
  have hn:=buildStoredAugmentedNetwork_cost data edges tree index input.arcs input.arcs_complete
  have hg:=buildStoredAugmentedStateGraph_cost input data
    (buildStoredAugmentedNetwork data edges tree index input.arcs input.arcs_complete)
  change (computeStoredAugmentedStateGraph input data edges tree index).cost≤_ at hg
  omega
end SSSP.Outer
