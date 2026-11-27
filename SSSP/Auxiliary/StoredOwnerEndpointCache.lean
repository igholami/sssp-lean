import SSSP.Auxiliary.OwnerEndpointCache
import SSSP.Auxiliary.StoredOwnerWidthKeyColumns
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (arrays : OwnerMarkerArrays (D := D) (cert := cert))
  (equiv : Fin arrays.size ≃ Fin (markerDAG D cert).k)
  (hlabels : ∀id,paperOwnerMarkerLabel (D := D) (cert := cert) (equiv id)=arrays.labels id)

variable (keys : List (OwnerWidthKey (D := D) (cert := cert)))
  (rows : Array (RetainedOwnerWidthCalendar arrays))

noncomputable def populateStoredOwnerEndpoints (columns : StoredOwnerWidthKeyColumns keys) (lookup : OwnerEndpointRowLookup arrays keys rows) :
    List (Fin keys.length)→OwnerEndpointStore arrays equiv→Comp (OwnerEndpointStore arrays equiv)
  | [],out=>Comp.pure out
  | i::is,out=>
      let key:=keys[i.val]
      let pointer:=lookup.get _ _ _ _ i
      Comp.bind (Comp.emitN .arrayRead 5 (⟨columns.key i,columns.key_eq i⟩ : {key' : OwnerWidthKey (D := D) (cert := cert) // key'=key})) fun actualKey=>
      Comp.bind (Comp.emit .arrayRead (⟨pointer,rfl⟩ : {p : Fin rows.size // p=pointer})) fun actualPointer=>
      Comp.bind (Comp.emit .arrayRead (⟨rows[actualPointer.val.val],rfl⟩ :
        {row : RetainedOwnerWidthCalendar arrays // row=rows[actualPointer.val.val]})) fun actualRow=>
        have hmatch:=lookup.get_matches _ _ _ _ i
        have hr : actualRow.val=rows[pointer.val] :=
          actualRow.property.trans (congrArg (fun p : Fin rows.size=>rows[p.val]) actualPointer.property)
        have hp : actualRow.val.piece=actualKey.val.piece :=
          (congrArg RetainedOwnerWidthCalendar.piece hr).trans
            (hmatch.1.symm.trans (congrArg OwnerWidthKey.piece actualKey.property).symm)
        have hq : actualRow.val.q=actualKey.val.q :=
          (congrArg RetainedOwnerWidthCalendar.q hr).trans
            ((congrArg Fin.val hmatch.2).symm.trans (congrArg OwnerWidthKey.q actualKey.property).symm)
        Comp.bind (readOwnerEndpointMarkers arrays equiv hlabels actualKey.val actualRow.val hp hq) fun result=>
          have hv : actualKey.val.vertex≠auxRoot D cert:=actualKey.val.nonroot
          Comp.bind (Comp.emit .arrayWrite
            (Function.update out ⟨actualKey.val.vertex,hv⟩ (some result))) fun next=>
            populateStoredOwnerEndpoints columns lookup is next

theorem populateStoredOwnerEndpoints_val
    (columns : StoredOwnerWidthKeyColumns keys) (lookup : OwnerEndpointRowLookup arrays keys rows)
    (is : List (Fin keys.length)) (out : OwnerEndpointStore arrays equiv) :
    (populateStoredOwnerEndpoints arrays equiv hlabels keys rows columns lookup is out).val=
      (populateOwnerEndpoints arrays equiv hlabels keys rows lookup is out).val :=by
  induction is generalizing out with
  | nil=>rfl
  | cons i is ih=>
      simp only [populateStoredOwnerEndpoints,populateOwnerEndpoints,Comp.bind_val',Comp.emit_val,
        Comp.emitN_val,StoredOwnerWidthKeyColumns.key_eq]
      apply ih

theorem populateStoredOwnerEndpoints_cost
    (columns : StoredOwnerWidthKeyColumns keys) (lookup : OwnerEndpointRowLookup arrays keys rows)
    (is : List (Fin keys.length)) (out : OwnerEndpointStore arrays equiv) :
    (populateStoredOwnerEndpoints arrays equiv hlabels keys rows columns lookup is out).cost=16*is.length :=by
  induction is generalizing out with
  | nil=>rfl
  | cons i is ih=>
      simp only [populateStoredOwnerEndpoints,Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,
        Comp.bind_val',Comp.emitN_val,Comp.emit_val,readOwnerEndpointMarkers_cost,ih,List.length_cons]
      omega

private def adaptEndpointLookup
    (piece : Fin keys.length→Fin (auxGraph D cert).n)
    (q : Fin keys.length→Fin (21*(auxGraph D cert).n+1))
    (hp : piece=endpointKeyPiece keys) (hq : q=endpointKeyQ keys)
    (run : Comp (WidthRowJoin.RowLookup piece q (endpointRowPiece arrays rows) (endpointRowQ arrays rows))) :
    Comp (OwnerEndpointRowLookup arrays keys rows) :=by
  cases hp
  cases hq
  exact run

private theorem adaptEndpointLookup_cost
    (piece : Fin keys.length→Fin (auxGraph D cert).n)
    (q : Fin keys.length→Fin (21*(auxGraph D cert).n+1))
    (hp : piece=endpointKeyPiece keys) (hq : q=endpointKeyQ keys)
    (run : Comp (WidthRowJoin.RowLookup piece q (endpointRowPiece arrays rows) (endpointRowQ arrays rows))) :
    (adaptEndpointLookup arrays keys rows piece q hp hq run).cost=run.cost :=by
  cases hp
  cases hq
  rfl

noncomputable def buildStoredOwnerEndpointCacheFromKeys
    (keyComplete : ∀v : OwnerEndpointVertex (D := D) (cert := cert),∃i : Fin keys.length,keys[i.val].vertex=v.val)
    (rowComplete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃i : Fin rows.size,rows[i.val].piece=piece ∧rows[i.val].q=q) :
    Comp (OwnerEndpointCache arrays equiv) :=by
  let columns:=buildStoredOwnerWidthKeyColumns keys
  let piece:=fun i : Fin keys.length=>keyScalarAt columns.val.pieces i
  let q:=fun i : Fin keys.length=>(⟨keyScalarAt columns.val.q i,by rw [keyScalarAt_eq];exact keys[i.val].q_lt⟩ :
    Fin (21*(auxGraph D cert).n+1))
  have hp : piece=endpointKeyPiece keys :=funext fun i=>keyScalarAt_eq columns.val.pieces i
  have hq : q=endpointKeyQ keys :=funext fun i=>Fin.ext (keyScalarAt_eq columns.val.q i)
  have coverage : ∀i,∃r,WidthRowJoin.Matches piece q (endpointRowPiece arrays rows) (endpointRowQ arrays rows) i r :=by
    rw [hp,hq]
    intro i
    let key:=keys[i.val]
    have hpiece : key.piece∈graphPieceReps D cert:=by
      rw [key.piece_eq]
      exact Finset.mem_image.mpr ⟨key.vertex,(mem_nonRootVerts_iff D cert _).mpr key.nonroot,rfl⟩
    have hwidth : key.q∈occupiedWidths D cert key.piece:=by
      rw [key.piece_eq,key.q_eq]
      exact Finset.mem_image_of_mem _ (mem_graphPieceOf_rep D cert key.vertex)
    obtain ⟨row,hpiece,hwidth⟩:=rowComplete key.piece hpiece key.q hwidth
    exact ⟨row,hpiece.symm,(Fin.ext hwidth).symm⟩
  let actualJoin:=WidthRowJoin.build piece q (endpointRowPiece arrays rows) (endpointRowQ arrays rows) coverage
  let joined:=adaptEndpointLookup arrays keys rows piece q hp hq actualJoin
  let initial : Comp (OwnerEndpointStore arrays equiv) :=Comp.emitN .arrayWrite (auxGraph D cert).n
    (fun _=>none)
  let populated:=populateStoredOwnerEndpoints arrays equiv hlabels keys rows columns.val joined.val (List.finRange keys.length) initial.val
  have present : ∀v,(populated.val v).isSome=true :=by
    intro v
    rw [populateStoredOwnerEndpoints_val]
    apply populateOwnerEndpoints_present
    left
    obtain ⟨i,hi⟩:=keyComplete v
    exact ⟨i,List.mem_finRange i,hi⟩
  exact {
    val :=⟨populated.val,present⟩
    trace :=[.call]++columns.trace++[.call]++joined.trace++initial.trace++[.call]++populated.trace}

end SSSP.Auxiliary
