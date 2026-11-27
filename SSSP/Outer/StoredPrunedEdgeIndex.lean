import SSSP.Outer.StoredPrunedIncidences
import SSSP.Primitives.PackedVertexReads
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

 def readStoredOuterOriginals : List (StoredOuterEdge G.n G.m cert.dict.length)→Comp (List (Fin G.m))
  | []=>Comp.pure []
  | edge::rest=>Comp.bind (Comp.emit .arrayRead edge.original) fun e=>
      Comp.bind (readStoredOuterOriginals rest) fun tail=>Comp.emit .arrayWrite (e::tail)

@[simp] theorem readStoredOuterOriginals_val (records : List (StoredOuterEdge G.n G.m cert.dict.length)) :
    (readStoredOuterOriginals D cert records).val=records.map StoredOuterEdge.original := by
  induction records with
  | nil=>rfl
  | cons edge rest ih=>simp [readStoredOuterOriginals,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem readStoredOuterOriginals_cost (records : List (StoredOuterEdge G.n G.m cert.dict.length)) :
    (readStoredOuterOriginals D cert records).cost=2*records.length := by
  induction records with
  | nil=>rfl
  | cons edge rest ih=>simp [readStoredOuterOriginals,Comp.bind_cost',Comp.emit_cost,ih];omega

structure StoredPrunedEdgeIndex where
  originals : List (Fin G.m)
  originals_eq : originals=outerPrunedEdgeList D cert
  originals_nodup : originals.Nodup
  packing : PackedVertexData originals

noncomputable def buildStoredPrunedEdgeIndex {data : AuxEdgeTables D cert}
    (incidences : StoredPrunedIncidences D cert data) : Comp (StoredPrunedEdgeIndex D cert) := by
  let original:=readStoredOuterOriginals D cert incidences.records.toList
  have he : original.val=outerPrunedEdgeList D cert := by
    rw [readStoredOuterOriginals_val,incidences.records_eq,List.map_map]
    simp [storedOuterEdgeSpec,Function.comp_def]
  have hn : original.val.Nodup:=he.symm ▸ outerPrunedEdgeList_nodup D cert
  let packing:=packVertices original.val hn
  exact {val:=⟨original.val,he,hn,packing.val⟩,trace:=original.trace++packing.trace}

theorem buildStoredPrunedEdgeIndex_cost {data : AuxEdgeTables D cert}
    (incidences : StoredPrunedIncidences D cert data) :
    (buildStoredPrunedEdgeIndex D cert incidences).cost≤8*G.m := by
  have hr:=readStoredOuterOriginals_cost D cert incidences.records.toList
  have hl : (readStoredOuterOriginals D cert incidences.records.toList).val.length=incidences.records.size := by
    simp only [readStoredOuterOriginals_val,List.length_map,Array.length_toList]
  unfold buildStoredPrunedEdgeIndex
  simp only [Comp.cost,List.length_append]
  change (readStoredOuterOriginals D cert incidences.records.toList).cost+(packVertices _ _).cost≤_
  rw [packVertices_cost]
  simp only [Array.length_toList] at hr
  have hs:=incidences.size_le
  omega

namespace StoredPrunedEdgeIndex
variable {D cert} (data : StoredPrunedEdgeIndex D cert)

 theorem size_eq : data.packing.inverse.size=(outerPrunedEdgeList D cert).length := by
  have h:=congrArg List.length data.packing.inverse_eq
  simpa only [Array.length_toList,data.originals_eq] using h

/-- Read the original-edge forward cache; the returned address is in the
actual pruned edge array and has the specified original physical edge ID. -/
noncomputable def read (e : Fin G.m) (he : e∈outerPrunedEdgeList D cert) :
    Comp {i : Fin (outerPrunedEdgeList D cert).length // outerPrunedOrigEdge D cert i=e} := by
  have hm : e∈data.originals:=data.originals_eq.symm ▸ he
  let run:=readPackedVertex data.packing e hm
  let i : Fin (outerPrunedEdgeList D cert).length:=Fin.cast data.size_eq run.val.val
  have hi : outerPrunedOrigEdge D cert i=e := by
    have hp:=data.packing.inverse_lookup e hm
    have hlist : data.packing.inverse.toList=outerPrunedEdgeList D cert:=data.packing.inverse_eq.trans data.originals_eq
    have hget : data.packing.inverse.toList[run.val.val.val]'(by simpa using run.val.val.isLt)=e := by
      simpa only [Array.getElem_toList,run.val.property] using hp
    change (outerPrunedEdgeList D cert)[i.val]=e
    simpa only [hlist,i,Fin.coe_cast] using hget
  exact {val:=⟨i,hi⟩,trace:=run.trace}

@[simp] theorem read_cost (e : Fin G.m) (he : e∈outerPrunedEdgeList D cert) : (data.read e he).cost=3 := by
  change (readPackedVertex data.packing e (data.originals_eq.symm ▸ he)).cost=3
  exact readPackedVertex_cost _ _ _
end StoredPrunedEdgeIndex
end SSSP.Outer
