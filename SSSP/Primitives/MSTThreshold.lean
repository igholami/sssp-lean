import SSSP.Primitives.MST
import SSSP.Local.OwnerDecomposition

/-! Short threshold walks certify the edge bound of the actual returned MST. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Local

 theorem mst_edges_lt_of_short_walks {G : Multigraph} (tree : SpanningTree G)
    (hmst : tree.IsMST) (threshold : ℝ)
    (paths : ∀x y : Fin G.n,∃walk : G.Walk x y,walk.maxEdge<threshold) :
    ∀e∈tree.edges,G.w e<threshold := by
  intro e he
  obtain ⟨walk,hw⟩ := paths (G.u e) (G.v e)
  have hmem : e∈(treePath tree (G.u e) (G.v e)).edgeList := by
    apply (mem_treePath_edgeList_iff_separates tree he _ _).mpr
    exact Or.inl ⟨u_mem_fundamentalCut tree e,v_notMem_fundamentalCut tree he⟩
  have hedge : G.w e≤b_T tree (G.u e) (G.v e) :=
    walk_w_le_maxEdge_of_mem_edgeList (treePath tree (G.u e) (G.v e)) hmem
  exact (hedge.trans (mst_bottleneck_le hmst walk)).trans_lt hw

end SSSP.Primitives
