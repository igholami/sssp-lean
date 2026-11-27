import SSSP.Outer.StoredPrunedIncidences
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  {tables : AuxEdgeTables D cert} (data : StoredPrunedIncidences D cert tables)

 theorem StoredPrunedIncidences.edge_size : data.records.size=(outerPrunedEdgeList D cert).length := by
  simpa only [Array.length_toList,List.length_map] using congrArg List.length data.records_eq

 theorem StoredPrunedIncidences.record_eq (e : Fin (outerPrunedEdgeList D cert).length) :
    data.records[(Fin.cast data.edge_size.symm e).val]=
      storedOuterEdgeSpec D cert tables (outerPrunedOrigEdge D cert e) := by
  have hp:=congrArg (fun rows : List (StoredOuterEdge G.n G.m cert.dict.length)=>rows[e.val]?) data.records_eq
  rw [Array.getElem?_toList,List.getElem?_map] at hp
  have hb : e.val<data.records.size:=by rw [data.edge_size];exact e.isLt
  rw [Array.getElem?_eq_getElem hb,List.getElem?_eq_getElem e.isLt] at hp
  exact Option.some.inj hp

/-- Read the pointer and then its actual stored physical weight field. -/
noncomputable def StoredPrunedIncidences.readWeight (e : Fin (outerPrunedEdgeList D cert).length) :
    Comp {w : ℝ //w=G.w (outerPrunedOrigEdge D cert e)} := by
  let pointer:=Comp.emit .arrayRead (data.records[(Fin.cast data.edge_size.symm e).val])
  let weight:=Comp.emit .arrayRead pointer.val.weight
  have hw : weight.val=G.w (outerPrunedOrigEdge D cert e):=
    congrArg StoredOuterEdge.weight (data.record_eq e)
  exact {val:=⟨weight.val,hw⟩,trace:=pointer.trace++weight.trace}

@[simp] theorem StoredPrunedIncidences.readWeight_cost (e : Fin (outerPrunedEdgeList D cert).length) :
    (data.readWeight e).cost=2:=rfl
end SSSP.Outer
