import SSSP.Local.ComputedPhysicalLinks
import SSSP.Local.RuntimeThresholdClusterClosure
import SSSP.Local.RuntimeStateGraphThresholds
import SSSP.Local.RuntimeOriginalThresholds
import SSSP.Primitives.TerminalForestPruningWitnesses

/-! The actual final dense forest is connected by physical links read from the
same retained runtime arcs. Raw merge thresholds certify subtree closure. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
namespace RuntimePrunedLocalForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimePrunedLocalForest G T D pivots hn hp)
  (graph : ConstructedRuntimeStateGraph (localRadialParams G T D)
    output.source.source.source.source.computed.prepared)

noncomputable def linkStateIndex : Fin graph.graph.N ≃
    Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size :=
  graph.stateIndex.symm.trans output.source.source.source.source.computed.prepared.packing.index

noncomputable abbrev linkLeaf (x : Fin graph.graph.N) : Fin output.result.size :=
  output.result.terminalLeaf (output.linkStateIndex graph x)

/-- Copy endpoints and lengths from this same returned runtime graph. -/
noncomputable abbrev physicalLinks :
    Comp (List (PhysLink (reducedStateGraphToOriginal G T graph.graph))) :=
  buildPhysicalArcLinks (reducedStateGraphToOriginal G T graph.graph)

theorem physicalLinks_cost : (output.physicalLinks graph).cost=
    6*output.source.source.source.source.computed.prepared.arcs.length := by
  rw [buildPhysicalArcLinks_cost]
  change 6*graph.graph.M=_
  rw [graph.m_eq]

/-- Every final dense internal node has children connected by actual returned
arc links with physical lengths at most twice its copied rounded height. -/
theorem physical_children_connected (C : Fin output.result.size)
    (hnative : ∀s,output.result.terminalLeaf s≠C)
    (c1 c2 : Fin output.result.size)
    (hp1 : output.result.forest.parent c1=some C)
    (hp2 : output.result.forest.parent c2=some C) :
    Relation.ReflTransGen
      (physicalChildStep (D:=reducedStateGraphToOriginal G T graph.graph) output.result.forest (output.linkLeaf graph)
        (buildPhysicalArcLinks (reducedStateGraphToOriginal G T graph.graph)).val C (2*output.result.height C)) c1 c2 := by
  apply physicalArcLinks_children_connected (reducedStateGraphToOriginal G T graph.graph) output.result.forest (output.linkLeaf graph) C
    (fun e=>(reducedStateGraphToOriginal G T graph.graph).len e≤output.rawLevel C) (2*output.result.height C)
    (fun _ he=>he.trans (output.rawLevel_le_height C)) ?_ ?_ ?_ c1 c2 hp1 hp2
  · intro x hx y
    change Fin graph.graph.N at x y
    erw [reducedStateGraphToOriginal_scc_iff G T graph.graph]
    change StateDirSCC graph.graph (fun e=>graph.graph.len e≤output.rawLevel C) x y ↔ _
    have ht:=runtimeStateGraph_scc_iff G T D graph (fun w=>w≤output.rawLevel C)
      (output.rawLevel_nonnegative C) (fun h h'=>h.trans h')
      (graph.stateIndex.symm x) (graph.stateIndex.symm y)
    simp only [Equiv.apply_symm_apply] at ht
    rw [ht]
    have hconvert : DirThresholdSCC G T D (fun w=>w≤output.rawLevel C)
        (graph.stateIndex.symm x) (graph.stateIndex.symm y) ↔
        DirThresholdSCC G T D (fun w=>w≤output.rawLevel C)
          (output.source.source.source.source.computed.prepared.packing.index.symm (output.linkStateIndex graph x))
          (output.source.source.source.source.computed.prepared.packing.index.symm (output.linkStateIndex graph y)) := by
      simp only [linkStateIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [hconvert]
    exact ⟨output.threshold_cluster_closed C hnative _ _ hx,
      output.threshold_cluster_scc C _ _ hx⟩
  · intro x hx
    exact output.result.terminal_child C hnative _ hx
  · intro c _
    obtain ⟨s,hs⟩:=output.result.terminal_descendant c
    refine ⟨(output.linkStateIndex graph).symm s,?_⟩
    simpa only [linkLeaf,Equiv.apply_symm_apply] using hs

end RuntimePrunedLocalForest
end SSSP.Local
