import SSSP.Outer.StoredPrunedIncidences
import SSSP.Outer.StoredMacroNameCompression
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

structure StoredOuterEdgeTables (data : AuxEdgeTables D cert) where
  incidences : StoredPrunedIncidences D cert data
  nameMinimum : Fin cert.dict.length→Option ℝ
  nameMinimum_eq : ∀idx,nameMinimum idx=
    if (macroEdgesWithIdx D cert hmst idx).Nonempty then some (compressedName D cert hmst idx) else none

/-- Consume the retained physical records once, retain dense edge/incidence
arrays, and compute the physical minimum registers of used macro names. -/
noncomputable def buildStoredOuterEdgeTables (data : AuxEdgeTables D cert)
    (edges : Comp {records : List (StoredOuterEdge G.n G.m cert.dict.length) //
      records=(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data)}) :
    Comp (StoredOuterEdgeTables D cert hmst data) :=
  Comp.bind edges fun records=>
    let incidences:=buildStoredPrunedIncidences D cert data (Comp.pure records)
    let minima:=buildStoredNameMinima records.val
    {val:=⟨incidences.val,minima.val,fun idx=>
      (buildStoredNameMinima_val records.val idx).trans
        (storedMacroNameMinimum_eq D cert hmst data records.val records.property idx)⟩,
     trace:=incidences.trace++minima.trace}

theorem buildStoredOuterEdgeTables_cost (data : AuxEdgeTables D cert)
    (edges : Comp {records : List (StoredOuterEdge G.n G.m cert.dict.length) //
      records=(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data)}) :
    (buildStoredOuterEdgeTables D cert hmst data edges).cost≤edges.cost+G.n+cert.dict.length+19*G.m := by
  have hi:=buildStoredPrunedIncidences_cost D cert data (Comp.pure edges.val)
  have hm:=buildStoredNameMinima_cost edges.val.val
  have hl : edges.val.val.length≤G.m := by
    rw [edges.val.property,List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  simp only [Comp.pure_cost] at hi
  unfold buildStoredOuterEdgeTables
  rw [Comp.bind_cost']
  simp only [Comp.cost,List.length_append]
  change edges.cost+((buildStoredPrunedIncidences D cert data (Comp.pure edges.val)).cost+
    (buildStoredNameMinima edges.val.val).cost)≤edges.cost+G.n+cert.dict.length+19*G.m
  omega

noncomputable def computeStoredOuterEdgeTables (data : AuxEdgeTables D cert)
    (coordinates : Comp {coordinate : Fin G.n→ℝ // ∀v,coordinate v=J D cert v}) :
    Comp (StoredOuterEdgeTables D cert hmst data) :=
  buildStoredOuterEdgeTables D cert hmst data (computeCoordinatesAndStoreOuterEdges D cert data coordinates)

theorem computeStoredOuterEdgeTables_cost (data : AuxEdgeTables D cert)
    (coordinates : Comp {coordinate : Fin G.n→ℝ // ∀v,coordinate v=J D cert v}) :
    (computeStoredOuterEdgeTables D cert hmst data coordinates).cost≤
      coordinates.cost+G.n+cert.dict.length+49*G.m := by
  have hp:=computeCoordinatesAndStoreOuterEdges_cost D cert data coordinates
  have ht:=buildStoredOuterEdgeTables_cost D cert hmst data (computeCoordinatesAndStoreOuterEdges D cert data coordinates)
  change (computeStoredOuterEdgeTables D cert hmst data coordinates).cost≤_ at ht
  omega
end SSSP.Outer
