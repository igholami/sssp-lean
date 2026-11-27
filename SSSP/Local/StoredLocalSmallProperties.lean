import SSSP.Local.StoredLocalSmallResult

/-! The bounded hierarchy retains exactly one physical link per state arc. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

 theorem SmallStoredForest.assembleSmallStoredHierarchy_links_length {G : PosGraph} (forest : SmallStoredForest G)
    (D : StateGraph G.toMultigraph) (hgraph : D=singleCopyStateGraph G) :
    (forest.assembleSmallStoredHierarchy D hgraph).val.val.links.length=D.M := by
  change (buildPhysicalArcLinks D).val.length=D.M
  rw [buildPhysicalArcLinks_val]
  simp only [allArcLinks,List.length_map,List.length_finRange]

 theorem constructLocalSmallStored_links_length (G : PosGraph) :
    (constructLocalSmallStored G).val.H.links.length=(constructLocalSmallStored G).val.D.M := by
  let graph:=(buildSingleCopyStateGraph G).val
  let forest:=(buildSmallStoredForest G).val
  change (forest.assembleSmallStoredHierarchy graph.val graph.property).val.val.links.length=graph.val.M
  exact forest.assembleSmallStoredHierarchy_links_length graph.val graph.property
end SSSP.Local
