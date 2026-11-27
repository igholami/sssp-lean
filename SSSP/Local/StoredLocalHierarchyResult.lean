import SSSP.Local.ComputedLocalGraphSize
import SSSP.Local.RuntimeOrderedHierarchyProperties

/-! An actual large-case local result. Its graph and hierarchy retain computed
arrays; the paper-optimal construction cost is a separate open obligation. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

noncomputable def assembleStoredLocalHierarchy (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (data : Comp (ComputedLocalGraphForest G T))
    (hdata : data.val = (buildComputedLocalGraphForest G T hmst).val) :
    Comp (LocalHierarchyResult G) := by
  let hierarchy := data.val.localData.forest.assembleRuntimeOrderedHierarchy data.val.graph
  exact
    { val :=
        { D := data.val.originalGraph
          N_le := data.val.states_le
          copies_per_vertex_le := data.val.copies_le
          M_le := by
            rw [hdata]
            exact buildComputedLocalGraphForest_original_arcs_le G T hmst
          H := hierarchy.val.val
          c0_eq := data.val.localData.forest.assembleRuntimeOrderedHierarchy_c0_eq data.val.graph
          isAnc_root := data.val.localData.forest.assembleRuntimeOrderedHierarchy_isAnc_root data.val.graph
          nativeEntry := data.val.nativeEntry
          nativeEntry_proj := data.val.nativeEntry_proj
          geodesic_realized := data.val.geodesic_realized hmst hlarge }
      trace := data.trace++hierarchy.trace }

noncomputable def constructLocalGeneralStored (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) : Comp (LocalHierarchyResult G) :=
  assembleStoredLocalHierarchy G T hmst hlarge (buildComputedLocalGraphForest G T hmst) rfl

noncomputable def constructLocalGeneralStoredFromReduced (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (reduced : PosGraph) (hreduced : reduced = reducedGraph G T) :
    Comp (LocalHierarchyResult G) :=
  assembleStoredLocalHierarchy G T hmst hlarge
    (buildComputedLocalGraphForestFromReduced G T hmst reduced hreduced)
    (buildComputedLocalGraphForestFromReduced_val G T hmst reduced hreduced)

end SSSP.Local
