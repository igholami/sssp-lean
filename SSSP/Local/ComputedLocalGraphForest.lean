import SSSP.Local.ComputedLocalForestConstruction
import SSSP.Local.RuntimeNativeEntryConstruction
import SSSP.Local.RuntimeOriginalGraphView
import SSSP.Local.RuntimeOriginalGeodesic
import SSSP.Local.RuntimeStateGraphSize

/-! The local graph and forest share one computed state packing and arc table. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

abbrev ComputedLocalForestResult.prepared {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (input : ComputedLocalForestResult G T) :=
  input.forest.source.source.source.source.computed.prepared

structure ComputedLocalGraphForest (G : PosGraph) (T : SpanningTree G.toMultigraph) where
  localData : ComputedLocalForestResult G T
  graph : ConstructedRuntimeStateGraph (localRadialParams G T localData.owners.decomp) localData.prepared
  nativeEntry : Fin G.n → Fin graph.graph.N
  nativeEntry_eq : ∀v,nativeEntry v=graph.stateIndex
    ((localRadialParams G T localData.owners.decomp).inNativeState v)

noncomputable def buildComputedLocalGraphForestFromForest (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (localData : Comp (ComputedLocalForestResult G T)) : Comp (ComputedLocalGraphForest G T) :=
  let graph := buildRuntimeStateGraph (localRadialParams G T localData.val.owners.decomp) localData.val.prepared
  let entry := buildRuntimeNativeEntries (localRadialParams G T localData.val.owners.decomp)
    localData.val.prepared.packing
  { val :=
      { localData := localData.val
        graph := graph.val
        nativeEntry := entry.val.val
        nativeEntry_eq := entry.val.property }
    trace := localData.trace++graph.trace++entry.trace }

noncomputable def buildComputedLocalGraphForest (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) : Comp (ComputedLocalGraphForest G T) :=
  buildComputedLocalGraphForestFromForest G T (buildComputedLocalForest G T hmst)

noncomputable def buildComputedLocalGraphForestFromReduced (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (hmst : T.IsMST)
    (reduced : PosGraph) (hreduced : reduced = reducedGraph G T) :
    Comp (ComputedLocalGraphForest G T) :=
  buildComputedLocalGraphForestFromForest G T
    (buildComputedLocalForestFromReduced G T hmst reduced hreduced)

theorem buildComputedLocalGraphForestFromReduced_val (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (hmst : T.IsMST)
    (reduced : PosGraph) (hreduced : reduced = reducedGraph G T) :
    (buildComputedLocalGraphForestFromReduced G T hmst reduced hreduced).val =
      (buildComputedLocalGraphForest G T hmst).val := by
  subst reduced
  rfl

def ComputedLocalGraphForest.originalGraph {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (output : ComputedLocalGraphForest G T) : StateGraph G.toMultigraph :=
  reducedStateGraphToOriginal G T output.graph.graph

theorem ComputedLocalGraphForest.nativeEntry_proj {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (output : ComputedLocalGraphForest G T) (v : Fin G.n) : output.originalGraph.proj (output.nativeEntry v)=v := by
  rw [output.nativeEntry_eq]
  exact output.graph.proj_eq _

theorem ComputedLocalGraphForest.states_le {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (output : ComputedLocalGraphForest G T) : output.originalGraph.N≤4*G.n :=
  output.graph.states_le

theorem ComputedLocalGraphForest.copies_le {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (output : ComputedLocalGraphForest G T) (v : Fin G.n) :
    (Finset.univ.filter fun x : Fin output.originalGraph.N => output.originalGraph.proj x=v).card≤4 :=
  output.graph.copies_le v

theorem ComputedLocalGraphForest.geodesic_realized {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (output : ComputedLocalGraphForest G T) (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (s t : Fin G.n) (p : G.toMultigraph.Walk s t)
    (hgeo : ∀q : G.toMultigraph.Walk s t,p.len≤q.len) :
    ∃x : Fin output.originalGraph.N,output.originalGraph.proj x=t ∧
      ∃q : output.originalGraph.Walk (output.nativeEntry s) x,q.len=p.len := by
  rw [output.nativeEntry_eq]
  exact runtimeOriginal_geodesic G T output.localData.owners.decomp output.graph hmst hlarge s t p hgeo

end SSSP.Local
