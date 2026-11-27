import SSSP.Local.StoredReducedGraphConstruction
import SSSP.Primitives.GraphDataEquality

/-! The materialized graph is an exact representation of the canonical reduced
graph. Only certificates use the semantic reduced-edge definition. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
namespace StoredReducedGraph
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} (data : StoredReducedGraph T)

theorem edgeCount_eq : data.graph.m=(reducedGraph G T).m :=
  data.m_eq.trans (data.rows.records_size.trans (congrArg List.length data.kept_eq))

noncomputable def edgeIndex : Fin data.graph.m≃Fin (reducedGraph G T).m where
  toFun := Fin.cast data.edgeCount_eq
  invFun := Fin.cast data.edgeCount_eq.symm
  left_inv := fun i => by apply Fin.ext;rfl
  right_inv := fun i => by apply Fin.ext;rfl

theorem origin_canonical (i : Fin data.graph.m) :
    data.origin i=reducedOrigEdge G T (data.edgeIndex i) := by
  have hl : i.val<data.kept.length := by
    exact (Fin.cast (data.m_eq.trans data.rows.records_size) i).isLt
  have hr : i.val<(reducedEdgeList G T).length := by
    exact (Fin.cast data.edgeCount_eq i).isLt
  have h := congrArg (fun es : List (Fin G.m) => es[i.val]?) data.kept_eq
  rw [List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr] at h
  change data.origin i=(reducedEdgeList G T)[i.val]'hr
  exact (data.origin_eq i).trans ((data.rows.origin_list (Fin.cast data.m_eq i)).trans (Option.some.inj h))

theorem source_canonical (i : Fin data.graph.m) :
    Fin.cast data.n_eq (data.graph.u i)=(reducedGraph G T).u (data.edgeIndex i) :=
  (data.source_eq i).trans (congrArg G.u (data.origin_canonical i))

theorem target_canonical (i : Fin data.graph.m) :
    Fin.cast data.n_eq (data.graph.v i)=(reducedGraph G T).v (data.edgeIndex i) :=
  (data.target_eq i).trans (congrArg G.v (data.origin_canonical i))

theorem weight_canonical (i : Fin data.graph.m) :
    data.graph.w i=(reducedGraph G T).w (data.edgeIndex i) :=
  (data.weight_eq i).trans (congrArg G.w (data.origin_canonical i))

theorem canonical_graph : data.graph=reducedGraph G T := by
  have hu := Multigraph.finFunction_heq data.n_eq data.edgeCount_eq
    data.graph.u (reducedGraph G T).u data.source_canonical
  have hv := Multigraph.finFunction_heq data.n_eq data.edgeCount_eq
    data.graph.v (reducedGraph G T).v data.target_canonical
  have hw := Multigraph.finRealFunction_heq data.edgeCount_eq
    data.graph.w (reducedGraph G T).w data.weight_canonical
  have hbase : data.graph.toMultigraph=(reducedGraph G T).toMultigraph :=
    Multigraph.eq_of_ordered_arrays data.n_eq data.edgeCount_eq hu hv hw
      (funext data.ordered_adjacency) rfl
  have ext : ∀A B : PosGraph,A.toMultigraph=B.toMultigraph → A=B := by
    intro A B h
    cases A
    cases B
    cases h
    rfl
  exact ext _ _ hbase

end StoredReducedGraph
end SSSP.Local
