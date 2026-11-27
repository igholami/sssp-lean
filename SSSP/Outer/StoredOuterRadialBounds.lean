import SSSP.Outer.StoredOuterRadialParameters
import SSSP.Local.StateArcEnumerationSize
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert} (data : StoredPrunedIncidences D cert tables)
  (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v)

private theorem preparedTransport_arcLength
    {A B : ΣH : PosGraph,RadialParams H} (h : A=B) (input : PreparedRuntimeRadialGraph A.2) :
    (Eq.mp (congrArg (fun pair : ΣH : PosGraph,RadialParams H=>PreparedRuntimeRadialGraph pair.2) h) input).arcs.length=
      input.arcs.length := by
  cases h
  rfl

 theorem transportStoredOuterPreparation_arcs_length
    (input : PreparedRuntimeRadialGraph (storedOuterRadialParams (hmst:=hmst) data coordinate hc)) :
    (transportStoredOuterPreparation data coordinate hc input).arcs.length=input.arcs.length :=
  preparedTransport_arcLength (storedOuterRadialParams_canonical data coordinate hc) input

 theorem prepareStoredOuterOrdinaryGraph_arcs_le :
    (prepareStoredOuterOrdinaryGraph (hmst:=hmst) data coordinate hc).val.arcs.length≤8*G.m+2*G.n := by
  let P:=storedOuterRadialParams (hmst:=hmst) data coordinate hc
  let initial : StoredRadialCoordinateInput P := {
    coordinate:=coordinate
    coordinate_eq:=fun _=>rfl
    macroFlag:=P.isMacro
    macro_eq:=fun _=>rfl }
  let scalar:=buildStoredRadialTables P initial
  let prepared:=prepareRuntimeRadialGraph P scalar.val
  have hl:=enumerateStoredStateArcs_length_tight P scalar.val
  change prepared.val.arcs.length≤8*data.records.size+2*G.n at hl
  change (transportStoredOuterPreparation data coordinate hc prepared.val).arcs.length≤_
  rw [transportStoredOuterPreparation_arcs_length]
  have hm:=data.size_le
  omega
end SSSP.Outer
