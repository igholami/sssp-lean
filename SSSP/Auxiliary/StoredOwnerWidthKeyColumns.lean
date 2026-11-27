import SSSP.Auxiliary.OwnerWidthKeys
import SSSP.Primitives.CountedStorage

/-! Endpoint keys retained as five scalar columns. Source key objects already
exist; each projection callback reads precisely its field. Mathematical list
indexing is confined to the column certificates, never the runtime getters. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

abbrev KeyScalarColumn {α : Type} (keys : List (OwnerWidthKey (D := D) (cert := cert)))
    (field : OwnerWidthKey (D := D) (cert := cert)→α) :=
  {column : Array α //column.toList=keys.map field}

def keyScalarAt {α : Type} {keys : List (OwnerWidthKey (D := D) (cert := cert))}
    {field : OwnerWidthKey (D := D) (cert := cert)→α} (column : KeyScalarColumn keys field)
    (i : Fin keys.length) : α :=
  column.val[i.val]'(by
    have h:=congrArg List.length column.property
    simp only [Array.length_toList,List.length_map] at h
    omega)

theorem keyScalarAt_eq {α : Type} {keys : List (OwnerWidthKey (D := D) (cert := cert))}
    {field : OwnerWidthKey (D := D) (cert := cert)→α} (column : KeyScalarColumn keys field)
    (i : Fin keys.length) : keyScalarAt column i=field keys[i.val] :=by
  have h:=congrArg (fun entries : List α=>entries[i.val]?) column.property
  have hi : i.val<column.val.size :=by
    have hh:=congrArg List.length column.property
    simp only [Array.length_toList,List.length_map] at hh
    omega
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem hi,List.getElem?_map,
    List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

structure StoredOwnerWidthKeyColumns (keys : List (OwnerWidthKey (D := D) (cert := cert))) where
  vertices : KeyScalarColumn keys OwnerWidthKey.vertex
  pieces : KeyScalarColumn keys OwnerWidthKey.piece
  q : KeyScalarColumn keys OwnerWidthKey.q
  u : KeyScalarColumn keys OwnerWidthKey.u
  widths : KeyScalarColumn keys OwnerWidthKey.width

def StoredOwnerWidthKeyColumns.key {keys : List (OwnerWidthKey (D := D) (cert := cert))}
    (columns : StoredOwnerWidthKeyColumns keys) (i : Fin keys.length) : OwnerWidthKey (D := D) (cert := cert) where
  vertex:=keyScalarAt columns.vertices i
  nonroot:=by rw [keyScalarAt_eq];exact keys[i.val].nonroot
  piece:=keyScalarAt columns.pieces i
  piece_eq:=by simp only [keyScalarAt_eq];exact keys[i.val].piece_eq
  q:=keyScalarAt columns.q i
  q_eq:=by simp only [keyScalarAt_eq];exact keys[i.val].q_eq
  q_lt:=by rw [keyScalarAt_eq];exact keys[i.val].q_lt
  u:=keyScalarAt columns.u i
  u_eq:=by simp only [keyScalarAt_eq];exact keys[i.val].u_eq
  u_lt:=by rw [keyScalarAt_eq];exact keys[i.val].u_lt
  width:=keyScalarAt columns.widths i
  width_eq:=by simp only [keyScalarAt_eq];exact keys[i.val].width_eq

theorem StoredOwnerWidthKeyColumns.key_eq {keys : List (OwnerWidthKey (D := D) (cert := cert))}
    (columns : StoredOwnerWidthKeyColumns keys) (i : Fin keys.length) : columns.key i=keys[i.val] :=by
  unfold StoredOwnerWidthKeyColumns.key
  simp only [keyScalarAt_eq]

noncomputable def buildStoredOwnerWidthKeyColumns
    (keys : List (OwnerWidthKey (D := D) (cert := cert))) : Comp (StoredOwnerWidthKeyColumns keys) :=by
  let vertices:=mapScalarList (.index (auxGraph D cert).n) (fun key : OwnerWidthKey (D := D) (cert := cert)=>Comp.emit .arrayRead key.vertex) keys
  let pieces:=mapScalarList (.index (auxGraph D cert).n) (fun key : OwnerWidthKey (D := D) (cert := cert)=>Comp.emit .arrayRead key.piece) keys
  let q:=mapScalarList .word (fun key : OwnerWidthKey (D := D) (cert := cert)=>Comp.emit .arrayRead key.q) keys
  let u:=mapScalarList .word (fun key : OwnerWidthKey (D := D) (cert := cert)=>Comp.emit .arrayRead key.u) keys
  let widths:=mapScalarList .real (fun key : OwnerWidthKey (D := D) (cert := cert)=>Comp.emit .arrayRead key.width) keys
  exact {
    val := {
      vertices:=⟨vertices.val,mapScalarList_toList _ _ _⟩
      pieces:=⟨pieces.val,mapScalarList_toList _ _ _⟩
      q:=⟨q.val,mapScalarList_toList _ _ _⟩
      u:=⟨u.val,mapScalarList_toList _ _ _⟩
      widths:=⟨widths.val,mapScalarList_toList _ _ _⟩}
    trace:=[.call]++vertices.trace++[.call]++pieces.trace++[.call]++q.trace++[.call]++u.trace++[.call]++widths.trace}

private theorem projectKeyColumn_cost {α : Type} (kind : ScalarCell α)
    (field : OwnerWidthKey (D := D) (cert := cert)→α)
    (keys : List (OwnerWidthKey (D := D) (cert := cert))) :
    (mapScalarList kind (fun key=>Comp.emit .arrayRead (field key)) keys).cost≤19*keys.length+18 :=by
  have h:=mapScalarList_cost kind (fun key=>Comp.emit .arrayRead (field key)) keys
  have hc : (keys.map (fun key=>(Comp.emit .arrayRead (field key)).cost)).sum=keys.length :=by simp
  rw [hc] at h
  omega

theorem buildStoredOwnerWidthKeyColumns_cost
    (keys : List (OwnerWidthKey (D := D) (cert := cert))) :
    (buildStoredOwnerWidthKeyColumns keys).cost≤95*keys.length+95 :=by
  have hv:=projectKeyColumn_cost (.index (auxGraph D cert).n) OwnerWidthKey.vertex keys
  have hp:=projectKeyColumn_cost (.index (auxGraph D cert).n) OwnerWidthKey.piece keys
  have hq:=projectKeyColumn_cost .word OwnerWidthKey.q keys
  have hu:=projectKeyColumn_cost .word OwnerWidthKey.u keys
  have hw:=projectKeyColumn_cost .real OwnerWidthKey.width keys
  unfold buildStoredOwnerWidthKeyColumns
  simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil] at hv hp hq hu hw ⊢
  omega

end SSSP.Auxiliary
