import SSSP.Local.StoredLocalHierarchyResult
import SSSP.Local.StoredReductionView
import SSSP.Local.StoredLocalSmallResult

/-! A local constructor whose large branch consumes the returned MST edge IDs,
materialized reduced graph, packed state graph, and ordered hierarchy. Every
preparation trace is retained. The comparison-sort branch has no claimed
paper-optimal cost bound. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def constructLocalGeneralStoredAlgorithm (G : PosGraph)
    (hlarge : 2 * (L G.n)^4 < G.n) : Comp (LocalHierarchyResult G) :=
  Comp.bind (buildMSTSelection G.toMultigraph G.connected G.n_pos) fun selection =>
    have hmst : selection.tree.IsMST := by
      rw [selection.tree_eq]
      exact buildMST_isMST G.toMultigraph G.connected G.n_pos
    Comp.bind (buildStoredReducedGraph selection.tree ⟨0, G.n_pos⟩ selection.selected
      selection.selected_nodup selection.selected_spec) fun reduced =>
      constructLocalGeneralStoredFromReduced G selection.tree hmst hlarge
        reduced.graph reduced.canonical_graph

noncomputable def constructLocalStored (G : PosGraph) : Comp (LocalHierarchyResult G) :=
  if hlarge : 2 * (L G.n)^4 < G.n then constructLocalGeneralStoredAlgorithm G hlarge
  else constructLocalSmallStored G

end SSSP.Local
