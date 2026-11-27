import SSSP.Auxiliary.OwnerEndpointMarkerRead
import SSSP.Auxiliary.WidthRowJoin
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

def ownerEndpointRowQ (row : RetainedOwnerWidthCalendar arrays) : Fin (21*(auxGraph D cert).n+1) := by
  refine ⟨row.q,?_⟩
  obtain ⟨v,hv,hq⟩:=Finset.mem_image.mp row.occupied
  have hc : row.piece≠auxRoot D cert:=
    (mem_nonRootVerts_iff D cert _).mp (graphPieceReps_subset_nonRoot D cert row.piece_mem)
  rw [←hq]
  exact (ownerGridIndex_bounds v (mem_graphPieceOf_ne_root D cert hc hv)).1

abbrev OwnerEndpointVertex := {v : Fin (auxGraph D cert).n // v≠auxRoot D cert}
abbrev OwnerEndpointStore := (v : OwnerEndpointVertex (D := D) (cert := cert))→
  Option (OwnerEndpointMarkers arrays equiv v.val v.property)

variable (keys : List (OwnerWidthKey (D := D) (cert := cert)))
  (rows : Array (RetainedOwnerWidthCalendar arrays))

def endpointKeyPiece (i : Fin keys.length) := keys[i.val].piece
def endpointKeyQ (i : Fin keys.length) : Fin (21*(auxGraph D cert).n+1) := ⟨keys[i.val].q,keys[i.val].q_lt⟩
def endpointRowPiece (i : Fin rows.size) := rows[i.val].piece
def endpointRowQ (i : Fin rows.size) := ownerEndpointRowQ arrays rows[i.val]
abbrev OwnerEndpointRowLookup := WidthRowJoin.RowLookup (endpointKeyPiece keys) (endpointKeyQ keys)
  (endpointRowPiece arrays rows) (endpointRowQ arrays rows)

noncomputable def populateOwnerEndpoints (lookup : OwnerEndpointRowLookup arrays keys rows) :
    List (Fin keys.length)→OwnerEndpointStore arrays equiv→Comp (OwnerEndpointStore arrays equiv)
  | [],out=>Comp.pure out
  | i::is,out=>
      let key:=keys[i.val]
      let pointer:=lookup.get _ _ _ _ i
      Comp.bind (Comp.emit .arrayRead (⟨key,rfl⟩ : {key' : OwnerWidthKey (D := D) (cert := cert) // key'=key})) fun actualKey=>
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
            populateOwnerEndpoints lookup is next

theorem populateOwnerEndpoints_present (lookup : OwnerEndpointRowLookup arrays keys rows)
    (is : List (Fin keys.length)) (out : OwnerEndpointStore arrays equiv)
    (v : OwnerEndpointVertex (D := D) (cert := cert))
    (hv : (∃i∈is,keys[i.val].vertex=v.val) ∨ (out v).isSome=true) :
    ((populateOwnerEndpoints arrays equiv hlabels keys rows lookup is out).val v).isSome=true := by
  induction is generalizing out with
  | nil=>simpa [populateOwnerEndpoints] using hv
  | cons i is ih=>
      simp only [populateOwnerEndpoints,Comp.bind_val',Comp.emit_val]
      apply ih
      by_cases he : v.val=keys[i.val].vertex
      · right
        have hs : v=⟨keys[i.val].vertex,keys[i.val].nonroot⟩:=Subtype.ext he
        rw [hs]
        simp only [Function.update_self,Option.isSome_some]
      · rcases hv with ⟨j,hj,hjv⟩|hv
        · left
          rcases List.mem_cons.mp hj with hj|hj
          · subst j;exact False.elim (he hjv.symm)
          · exact ⟨j,hj,hjv⟩
        · right
          rw [Function.update_of_ne (fun h=>he (congrArg Subtype.val h))]
          exact hv

theorem populateOwnerEndpoints_cost (lookup : OwnerEndpointRowLookup arrays keys rows)
    (is : List (Fin keys.length)) (out : OwnerEndpointStore arrays equiv) :
    (populateOwnerEndpoints arrays equiv hlabels keys rows lookup is out).cost=12*is.length := by
  induction is generalizing out with
  | nil=>rfl
  | cons i is ih=>
      simp only [populateOwnerEndpoints,Comp.bind_cost',Comp.emit_cost,Comp.bind_val',Comp.emit_val,
        readOwnerEndpointMarkers_cost,ih,List.length_cons]
      omega

structure OwnerEndpointCache where
  entries : OwnerEndpointStore arrays equiv
  present : ∀v,(entries v).isSome=true

noncomputable def buildOwnerEndpointCacheFromKeys
    (keyComplete : ∀v : OwnerEndpointVertex (D := D) (cert := cert),∃i : Fin keys.length,keys[i.val].vertex=v.val)
    (rowComplete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃i : Fin rows.size,rows[i.val].piece=piece ∧ rows[i.val].q=q) :
    Comp (OwnerEndpointCache arrays equiv) :=
  let joined:=WidthRowJoin.build (endpointKeyPiece keys) (endpointKeyQ keys)
    (endpointRowPiece arrays rows) (endpointRowQ arrays rows) (by
      intro i
      let key:=keys[i.val]
      have hp : key.piece∈graphPieceReps D cert:=by
        rw [key.piece_eq]
        exact Finset.mem_image.mpr ⟨key.vertex,(mem_nonRootVerts_iff D cert _).mpr key.nonroot,rfl⟩
      have hq : key.q∈occupiedWidths D cert key.piece:=by
        rw [key.piece_eq,key.q_eq]
        exact Finset.mem_image_of_mem _ (mem_graphPieceOf_rep D cert key.vertex)
      obtain ⟨row,hpiece,hwidth⟩:=rowComplete key.piece hp key.q hq
      exact ⟨row,hpiece.symm,(Fin.ext hwidth).symm⟩)
  Comp.bind joined fun lookup=>
  Comp.bind (Comp.emitN .arrayWrite (auxGraph D cert).n
    (fun _=>(none : Option (OwnerEndpointMarkers arrays equiv _ _)))) fun initial=>
    let run:=populateOwnerEndpoints arrays equiv hlabels keys rows lookup (List.finRange keys.length) initial
    {val:=⟨run.val,fun v=>populateOwnerEndpoints_present arrays equiv hlabels keys rows lookup _ initial v
      (Or.inl (by obtain ⟨i,hi⟩:=keyComplete v;exact ⟨i,List.mem_finRange i,hi⟩))⟩,trace:=run.trace}

theorem buildOwnerEndpointCacheFromKeys_cost
    (keyComplete : ∀v : OwnerEndpointVertex (D := D) (cert := cert),∃i : Fin keys.length,keys[i.val].vertex=v.val)
    (rowComplete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃i : Fin rows.size,rows[i.val].piece=piece ∧ rows[i.val].q=q) :
    (buildOwnerEndpointCacheFromKeys arrays equiv hlabels keys rows keyComplete rowComplete).cost≤
      (auxGraph D cert).n+52*keys.length+40*rows.size+
      7*((auxGraph D cert).n+(21*(auxGraph D cert).n+1))+
      8*Nat.clog 2 (21*(auxGraph D cert).n+1)+5 := by
  have coverage : ∀i,∃row,WidthRowJoin.Matches (endpointKeyPiece keys) (endpointKeyQ keys)
      (endpointRowPiece arrays rows) (endpointRowQ arrays rows) i row := by
    intro i
    let key:=keys[i.val]
    have hp : key.piece∈graphPieceReps D cert:=by
      rw [key.piece_eq]
      exact Finset.mem_image.mpr ⟨key.vertex,(mem_nonRootVerts_iff D cert _).mpr key.nonroot,rfl⟩
    have hq : key.q∈occupiedWidths D cert key.piece:=by
      rw [key.piece_eq,key.q_eq]
      exact Finset.mem_image_of_mem _ (mem_graphPieceOf_rep D cert key.vertex)
    obtain ⟨row,hpiece,hwidth⟩:=rowComplete key.piece hp key.q hq
    exact ⟨row,hpiece.symm,(Fin.ext hwidth).symm⟩
  have hj:=WidthRowJoin.build_cost (endpointKeyPiece keys) (endpointKeyQ keys)
    (endpointRowPiece arrays rows) (endpointRowQ arrays rows) coverage
  unfold buildOwnerEndpointCacheFromKeys
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change (WidthRowJoin.build (endpointKeyPiece keys) (endpointKeyQ keys)
    (endpointRowPiece arrays rows) (endpointRowQ arrays rows) coverage).cost+
    ((auxGraph D cert).n+(populateOwnerEndpoints arrays equiv hlabels keys rows
      (WidthRowJoin.build (endpointKeyPiece keys) (endpointKeyQ keys)
        (endpointRowPiece arrays rows) (endpointRowQ arrays rows) coverage).val
      (List.finRange keys.length) (fun _=>none)).cost)≤_
  rw [populateOwnerEndpoints_cost,List.length_finRange]
  omega

noncomputable def OwnerEndpointCache.upper (cache : OwnerEndpointCache arrays equiv)
    (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) : Fin arrays.size :=
  ((cache.entries ⟨v,hv⟩).get (cache.present ⟨v,hv⟩)).upper
noncomputable def OwnerEndpointCache.lower (cache : OwnerEndpointCache arrays equiv)
    (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) : Fin arrays.size :=
  ((cache.entries ⟨v,hv⟩).get (cache.present ⟨v,hv⟩)).lower

theorem OwnerEndpointCache.upper_eq (cache : OwnerEndpointCache arrays equiv)
    (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
    equiv (cache.upper arrays equiv v hv)=paperOwnerUpperMarker v hv :=
  ((cache.entries ⟨v,hv⟩).get (cache.present ⟨v,hv⟩)).upper_eq
theorem OwnerEndpointCache.lower_eq (cache : OwnerEndpointCache arrays equiv)
    (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
    equiv (cache.lower arrays equiv v hv)=paperOwnerLowerMarker v hv :=
  ((cache.entries ⟨v,hv⟩).get (cache.present ⟨v,hv⟩)).lower_eq
end SSSP.Auxiliary
