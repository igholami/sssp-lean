import SSSP.Outer.StoredPrunedEdgeReads
import SSSP.Outer.StoredZeroContractionGraph
import SSSP.Primitives.GraphDataEquality
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  {tables : AuxEdgeTables D cert} (data : StoredPrunedIncidences D cert tables)

 theorem StoredPrunedIncidences.record_at (i : Fin data.records.size) :
    data.records[i.val]=storedOuterEdgeSpec D cert tables (outerPrunedOrigEdge D cert (Fin.cast data.edge_size i)) := by
  simpa only [Fin.val_cast] using data.record_eq (Fin.cast data.edge_size i)

 def StoredPrunedIncidences.multigraph : Multigraph where
  n:=G.n
  m:=data.records.size
  u:=fun e=>data.records[e.val].source
  v:=fun e=>data.records[e.val].target
  w:=fun e=>data.records[e.val].weight
  w_nonneg:=by intro e;rw [data.record_at e];exact G.w_nonneg _
  adj:=data.adjacency
  adj_mem:=by intro v e;rw [data.adjacency_eq];simp
  adj_nodup:=by intro v;rw [data.adjacency_eq];exact (List.nodup_finRange _).filter _
  adj_sum_len:=by
    simp_rw [data.adjacency_eq]
    exact incidenceFilter_sum_le (fun e : Fin data.records.size=>data.records[e.val].source)
      (fun e : Fin data.records.size=>data.records[e.val].target)

 theorem StoredPrunedIncidences.canonical_multigraph (hmst : T.IsMST) :
    data.multigraph=(outerPrunedGraph D cert hmst).toMultigraph := by
  have hu:=Multigraph.finFunction_heq (show data.multigraph.n=(outerPrunedGraph D cert hmst).n from rfl)
    data.edge_size data.multigraph.u (outerPrunedGraph D cert hmst).u (by
      intro e
      change data.records[e.val].source=G.u (outerPrunedOrigEdge D cert (Fin.cast data.edge_size e))
      rw [data.record_at]
      rfl)
  have hv:=Multigraph.finFunction_heq (show data.multigraph.n=(outerPrunedGraph D cert hmst).n from rfl)
    data.edge_size data.multigraph.v (outerPrunedGraph D cert hmst).v (by
      intro e
      change data.records[e.val].target=G.v (outerPrunedOrigEdge D cert (Fin.cast data.edge_size e))
      rw [data.record_at]
      rfl)
  have hw:=Multigraph.finRealFunction_heq data.edge_size data.multigraph.w (outerPrunedGraph D cert hmst).w (by
    intro e
    change data.records[e.val].weight=G.w (outerPrunedOrigEdge D cert (Fin.cast data.edge_size e))
    rw [data.record_at]
    rfl)
  exact Multigraph.eq_of_ordered_arrays rfl data.edge_size hu hv hw (funext data.adjacency_eq) rfl

 def StoredPrunedIncidences.posGraph (hmst : T.IsMST) : PosGraph where
  toMultigraph:=data.multigraph
  n_pos:=G.n_pos
  w_pos:=by
    intro e
    let j : Fin data.records.size:=⟨e.val,e.isLt⟩
    have he:=data.record_at j
    exact Eq.mpr (congrArg (fun row : StoredOuterEdge G.n G.m cert.dict.length=>0<row.weight) he) (G.w_pos _)
  connected:=by rw [data.canonical_multigraph hmst];exact (outerPrunedGraph D cert hmst).connected

 theorem StoredPrunedIncidences.canonical_posGraph (hmst : T.IsMST) :
    data.posGraph hmst=outerPrunedGraph D cert hmst := by
  have ext : ∀A B : PosGraph,A.toMultigraph=B.toMultigraph→A=B := by
    intro A B h
    cases A
    cases B
    cases h
    rfl
  exact ext _ _ (data.canonical_multigraph hmst)

/-- Keep the graph computed from actual edge/adjacency arrays. Its equality to
the paper's graph is a certificate, never the returned graph value. -/
noncomputable def buildStoredPrunedPosGraph (hmst : T.IsMST)
    (incidences : Comp (StoredPrunedIncidences D cert tables)) :
    Comp {graph : PosGraph //graph=outerPrunedGraph D cert hmst} :=
  Comp.bind incidences fun data=>Comp.pure ⟨data.posGraph hmst,data.canonical_posGraph hmst⟩

@[simp] theorem buildStoredPrunedPosGraph_cost (hmst : T.IsMST)
    (incidences : Comp (StoredPrunedIncidences D cert tables)) :
    (buildStoredPrunedPosGraph hmst incidences).cost=incidences.cost := by
  simp only [buildStoredPrunedPosGraph,Comp.bind_cost',Comp.pure_cost,Nat.add_zero]
end SSSP.Outer
