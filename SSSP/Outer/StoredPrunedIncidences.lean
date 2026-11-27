import SSSP.Outer.StoredPrunedEdgeRecords
import SSSP.Primitives.EulerTourConstruction
import SSSP.Primitives.AdjacencyConstruction
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Dense retained-edge pointers and actual incidence lists. Each pointer
addresses the physical fields returned by the coordinate-driven scan. -/
structure StoredPrunedIncidences (data : AuxEdgeTables D cert) where
  records : Array (StoredOuterEdge G.n G.m cert.dict.length)
  records_eq : records.toList=(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data)
  adjacency : Fin G.n→List (Fin records.size)
  adjacency_eq : ∀v,adjacency v=(List.finRange records.size).filter (fun e=>
    decide (records[e.val].source=v ∨ records[e.val].target=v))
  size_le : records.size≤G.m

noncomputable def buildStoredPrunedIncidences (data : AuxEdgeTables D cert)
    (edges : Comp {records : List (StoredOuterEdge G.n G.m cert.dict.length) //
      records=(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data)}) :
    Comp (StoredPrunedIncidences D cert data) := by
  let pointers:=copyWordListToArray edges.val.val #[]
  let src:=fun e : Fin pointers.val.size=>pointers.val[e.val].source
  let dst:=fun e : Fin pointers.val.size=>pointers.val[e.val].target
  let adjacency:=buildIncidences src dst (List.finRange pointers.val.size)
  have he : pointers.val.toList=(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data) := by
    rw [copyWordListToArray_val]
    simpa only [Array.toList_empty,List.nil_append] using edges.val.property
  have hs : pointers.val.size=(outerPrunedEdgeList D cert).length := by
    simpa only [Array.length_toList,List.length_map] using congrArg List.length he
  exact {
    val:=⟨pointers.val,he,adjacency.val,buildIncidences_val src dst _,
      hs.le.trans (by exact (List.length_filter_le _ _).trans (by simp))⟩
    trace:=edges.trace++pointers.trace++adjacency.trace }

theorem buildStoredPrunedIncidences_cost (data : AuxEdgeTables D cert)
    (edges : Comp {records : List (StoredOuterEdge G.n G.m cert.dict.length) //
      records=(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data)}) :
    (buildStoredPrunedIncidences D cert data edges).cost≤edges.cost+G.n+9*G.m := by
  let pointers:=copyWordListToArray edges.val.val (#[] : Array (StoredOuterEdge G.n G.m cert.dict.length))
  have hp:=copyWordListToArray_cost edges.val.val (#[] : Array (StoredOuterEdge G.n G.m cert.dict.length))
  have ha:=buildIncidences_cost (fun e : Fin pointers.val.size=>pointers.val[e.val].source)
    (fun e : Fin pointers.val.size=>pointers.val[e.val].target) (List.finRange pointers.val.size)
  have hl : edges.val.val.length≤G.m := by
    rw [edges.val.property,List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hs : pointers.val.size=edges.val.val.length := by
    simpa only [Array.length_toList,Array.toList_empty,List.nil_append] using
      congrArg List.length (copyWordListToArray_val edges.val.val (#[] : Array (StoredOuterEdge G.n G.m cert.dict.length)))
  simp only [List.length_finRange] at ha
  unfold buildStoredPrunedIncidences
  simp only [Comp.cost,List.length_append]
  change edges.cost+pointers.cost+
    (buildIncidences (fun e : Fin pointers.val.size=>pointers.val[e.val].source)
      (fun e : Fin pointers.val.size=>pointers.val[e.val].target) (List.finRange pointers.val.size)).cost≤edges.cost+G.n+9*G.m
  change pointers.cost=2*edges.val.val.length at hp
  omega

noncomputable def computeStoredOuterIncidences (data : AuxEdgeTables D cert)
    (coordinates : Comp {coordinate : Fin G.n→ℝ // ∀v,coordinate v=J D cert v}) :
    Comp (StoredPrunedIncidences D cert data) :=
  buildStoredPrunedIncidences D cert data (computeCoordinatesAndStoreOuterEdges D cert data coordinates)

theorem computeStoredOuterIncidences_cost (data : AuxEdgeTables D cert)
    (coordinates : Comp {coordinate : Fin G.n→ℝ // ∀v,coordinate v=J D cert v}) :
    (computeStoredOuterIncidences D cert data coordinates).cost≤coordinates.cost+G.n+39*G.m := by
  have hp:=computeCoordinatesAndStoreOuterEdges_cost D cert data coordinates
  have hi:=buildStoredPrunedIncidences_cost D cert data (computeCoordinatesAndStoreOuterEdges D cert data coordinates)
  change (computeStoredOuterIncidences D cert data coordinates).cost≤_ at hi
  omega
end SSSP.Outer
