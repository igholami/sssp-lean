import SSSP.Local.RuntimeOriginalGraphView
import SSSP.Local.RuntimeStateGraphWalks

/-! Exact original-graph geodesics in the computed radial state graph. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  {input : PreparedRuntimeRadialGraph (localRadialParams G T D)}
  (output : ConstructedRuntimeStateGraph (localRadialParams G T D) input)

theorem runtimeOriginal_geodesic (hmst : T.IsMST) (hN : 2*(L G.n)^4<G.n)
    (s t : Fin G.n) (p : G.toMultigraph.Walk s t)
    (hgeo : ∀q : G.toMultigraph.Walk s t,p.len≤q.len) :
    ∃x : Fin output.graph.N,(reducedStateGraphToOriginal G T output.graph).proj x=t ∧
      ∃q : (reducedStateGraphToOriginal G T output.graph).Walk
        (output.stateIndex ((localRadialParams G T D).inNativeState s)) x,q.len=p.len := by
  obtain ⟨p',hp'⟩ := walkToReduced G T p
  have hlen : p'.len=p.len := le_antisymm hp'
    ((hgeo (reducedWalkToOrig G T p')).trans_eq (reducedWalkToOrig_len G T p'))
  have hgeo' : ∀q : (reducedGraph G T).toMultigraph.Walk s t,p'.len≤q.len := by
    intro q
    exact hlen.le.trans ((hgeo (reducedWalkToOrig G T q)).trans_eq (reducedWalkToOrig_len G T q))
  obtain ⟨z,hz,q,hq⟩ := (local_state_graph_lift G T hmst hN D).2.2.1 s t p' hgeo'
  obtain ⟨r,hr⟩ := output.realizes_walk q
  refine ⟨output.stateIndex z,?_,reducedStateGraphWalkToOriginal G T output.graph r,?_⟩
  · exact (output.proj_eq z).trans hz
  · exact (reducedStateGraphWalkToOriginal_length G T output.graph r).trans (hr.trans (hq.trans hlen))

end SSSP.Local
