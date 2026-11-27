import SSSP.Local.ComputedLocalGraphForest

/-! The complete computed local graph retains the tight enumerator's arc bound. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem buildComputedLocalGraphForest_arcs_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) :
    (buildComputedLocalGraphForest G T hmst).val.originalGraph.M≤
      8*(reducedGraph G T).m+2*G.n := by
  exact enumerateStoredStateArcs_length_tight _ _

theorem buildComputedLocalGraphForest_original_arcs_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) :
    (buildComputedLocalGraphForest G T hmst).val.originalGraph.M≤8*G.m+2*G.n := by
  have hm : (reducedGraph G T).m≤G.m := by
    rw [reducedGraph_m]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=G.m))
  have ha := buildComputedLocalGraphForest_arcs_le G T hmst
  omega

end SSSP.Local
