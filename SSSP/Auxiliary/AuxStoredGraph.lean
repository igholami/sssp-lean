import SSSP.Auxiliary.AuxiliaryEdgeConstruction
import SSSP.Primitives.StoredGraphHeaders
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
namespace AuxGraphStorage
variable {data : AuxEdgeTables D cert} (store : AuxGraphStorage D cert data)
noncomputable def multigraph : Multigraph where
  n := auxN D
  m := (auxMultigraph D cert).m
  u := store.source
  v := store.target
  w := store.weight
  w_nonneg := by intro e; rw [store.weight_eq]; exact (auxMultigraph D cert).w_nonneg e
  adj := store.incidence
  adj_mem := by intro x e; rw [store.incidence_correct,store.source_eq,store.target_eq]; exact (auxMultigraph D cert).adj_mem x e
  adj_nodup := by intro x; rw [store.incidence_correct]; exact (auxMultigraph D cert).adj_nodup x
  adj_sum_len := by
    have ha : store.incidence=(auxMultigraph D cert).adj := funext store.incidence_correct
    rw [ha]
    exact (auxMultigraph D cert).adj_sum_len

theorem multigraph_eq : store.multigraph = auxMultigraph D cert := by
  have hs : store.source=(auxMultigraph D cert).u := funext store.source_eq
  have ht : store.target=(auxMultigraph D cert).v := funext store.target_eq
  have hw : store.weight=(auxMultigraph D cert).w := funext store.weight_eq
  have ha : store.incidence=(auxMultigraph D cert).adj := funext store.incidence_correct
  unfold multigraph
  simp only [hs,ht,hw,ha]
  rfl

noncomputable def positiveGraph : PosGraph where
  toMultigraph := store.multigraph
  n_pos := auxN_pos D
  w_pos := by
    intro e
    change Fin (auxMultigraph D cert).m at e
    change 0 < store.weight e
    rw [store.weight_eq]
    exact (auxGraph D cert).w_pos e
  connected := by
    rw [store.multigraph_eq]
    exact (auxGraph D cert).connected

theorem positiveGraph_eq : store.positiveGraph = auxGraph D cert := by
  unfold positiveGraph
  simp only [store.multigraph_eq]
  rfl

/-- Graph headers come from the retained array headers; all fields remain
backed by the stored edge and incidence arrays. -/
noncomputable def retainedMultigraph : Multigraph :=
  graphWithHeaders store.multigraph data.vertices.inverse.size store.edgeArray.edges.size
    data.vertices.inverse_size store.edgeArray.size_eq

theorem retainedMultigraph_eq : store.retainedMultigraph=auxMultigraph D cert := by
  exact (graphWithHeaders_eq store.multigraph data.vertices.inverse.size store.edgeArray.edges.size
    data.vertices.inverse_size store.edgeArray.size_eq).trans store.multigraph_eq

noncomputable def retainedGraph : PosGraph where
  toMultigraph := store.retainedMultigraph
  n_pos := by
    change 0<data.vertices.inverse.size
    rw [data.vertices.inverse_size]
    exact auxN_pos D
  w_pos := by rw [store.retainedMultigraph_eq]; exact (auxGraph D cert).w_pos
  connected := by rw [store.retainedMultigraph_eq]; exact (auxGraph D cert).connected

theorem retainedGraph_eq : store.retainedGraph=auxGraph D cert := by
  unfold retainedGraph
  simp only [store.retainedMultigraph_eq]
  rfl
end AuxGraphStorage
end SSSP.Auxiliary
