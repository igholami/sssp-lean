import SSSP.Local.RuntimeLocalHierarchyResult

/-! The actual local hierarchy retains one physical link per state arc. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical
theorem actualOrderedHierarchy_links_length {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (height : Fin k→ℝ) (leaf : Fin D.N→Fin k)
    (certificate : ForestHierarchyCertificate D F height leaf) :
    (buildOrderedHierarchyFromForest D F height leaf certificate).val.links.length=D.M := by
  have he : (buildOrderedHierarchyFromForest D F height leaf certificate).val.links=
      (buildPhysicalArcLinks D).val := rfl
  rw [he,buildPhysicalArcLinks_val]
  simp only [allArcLinks,List.length_map,List.length_finRange]

theorem assembleRuntimeLocalHierarchyResult_links_length (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4< G.n)
    (input : Comp (RuntimeLocalResultInput G T hlarge))
    (harcs : input.val.graph.graph.M≤8*G.m+2*G.n) :
    (assembleRuntimeLocalHierarchyResult G T hmst hlarge input harcs).val.H.links.length=
      (assembleRuntimeLocalHierarchyResult G T hmst hlarge input harcs).val.D.M := by
  change (buildOrderedHierarchyFromForest (reducedStateGraphToOriginal G T input.val.graph.graph)
    input.val.source.joined.expansion.result.forest input.val.source.joined.expansion.result.height
    input.val.numericLeaf (input.val.numericForestCertificate hmst)).val.links.length=_
  exact actualOrderedHierarchy_links_length _ _ _ _ _

theorem buildRuntimeLocalHierarchyResult_links_length (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4< G.n) :
    (buildRuntimeLocalHierarchyResult G T hmst hlarge).val.H.links.length=
      (buildRuntimeLocalHierarchyResult G T hmst hlarge).val.D.M := by
  unfold buildRuntimeLocalHierarchyResult
  exact assembleRuntimeLocalHierarchyResult_links_length _ _ _ _ _ _

theorem buildRuntimeLocalHierarchyResultFromReduced_links_length (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4< G.n)
    (reduced : PosGraph) (hreduced : reduced=reducedGraph G T) :
    (buildRuntimeLocalHierarchyResultFromReduced G T hmst hlarge reduced hreduced).val.H.links.length=
      (buildRuntimeLocalHierarchyResultFromReduced G T hmst hlarge reduced hreduced).val.D.M := by
  rw [buildRuntimeLocalHierarchyResultFromReduced_eq]
  exact buildRuntimeLocalHierarchyResult_links_length _ _ _ _
end SSSP.Local
