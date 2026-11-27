import SSSP.Auxiliary.OwnerWidthRows
import SSSP.Auxiliary.OwnerMarkerInterpiece
import SSSP.Auxiliary.OwnerWidthKeys
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

/-- Numeric row indices for the two endpoint markers fit the retained width
calendar. These are small word offsets, not the paper's global tick IDs. -/
theorem ownerEndpointIndices_bound (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
    2^(uIdx D cert v-qIdx D cert v)≤cellCount D cert (graphPieceRep D cert v) (qIdx D cert v) ∧
    16≤cellCount D cert (graphPieceRep D cert v) (qIdx D cert v) := by
  let c:=graphPieceRep D cert v
  have hvC:=mem_graphPieceOf_rep D cert v
  have hocc : qIdx D cert v∈occupiedWidths D cert c:=Finset.mem_image_of_mem _ hvC
  have hne:=(mem_occupiedWidths_iff D cert c (qIdx D cert v)).mp hocc
  have hpw : v∈pieceWidthVerts D cert c (qIdx D cert v):=Finset.mem_filter.mpr ⟨hvC,rfl⟩
  have hsup:=Finset.le_sup (f:=uIdx D cert) hpw
  have hpow:=Nat.pow_le_pow_right (by norm_num : 1≤2)
    (Nat.sub_le_sub_right hsup (qIdx D cert v))
  have hdiff : 6≤(pieceWidthVerts D cert c (qIdx D cert v)).sup (uIdx D cert)-qIdx D cert v:=by
    have h:=qIdx_add_five_lt_uIdx D cert hv;omega
  have h64 : 64≤2^((pieceWidthVerts D cert c (qIdx D cert v)).sup (uIdx D cert)-qIdx D cert v):=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 1≤2) hdiff)
  change 2^(uIdx D cert v-qIdx D cert v)≤cellCount D cert c (qIdx D cert v) ∧
    16≤cellCount D cert c (qIdx D cert v)
  simp only [cellCount,hne,↓reduceIte]
  exact ⟨hpow,by omega⟩

variable (arrays : OwnerMarkerArrays (D := D) (cert := cert))
  (equiv : Fin arrays.size ≃ Fin (markerDAG D cert).k)
  (hlabels : ∀id,paperOwnerMarkerLabel (D := D) (cert := cert) (equiv id)=arrays.labels id)

structure OwnerEndpointMarkers (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) where
  upper : Fin arrays.size
  lower : Fin arrays.size
  upper_eq : equiv upper=paperOwnerUpperMarker v hv
  lower_eq : equiv lower=paperOwnerLowerMarker v hv

private theorem paperMarker_eq_of_ticks {i j : Fin (markerDAG D cert).k}
    (h : (allMarkersList D cert)[i.val]=(allMarkersList D cert)[j.val]) : i=j := by
  apply Fin.ext
  exact (allMarkersList_nodup D cert).getElem_inj_iff.mp h

noncomputable def readOwnerEndpointMarkers
    (key : OwnerWidthKey (D := D) (cert := cert))
    (row : RetainedOwnerWidthCalendar arrays)
    (hp : row.piece=key.piece) (hq : row.q=key.q) :
    Comp (OwnerEndpointMarkers arrays equiv key.vertex key.nonroot) :=
  Comp.bind (Comp.emitN .arrayRead 2
    (⟨(key.u,key.q),rfl⟩ : {indices : ℕ×ℕ // indices=(key.u,key.q)})) fun indices=>
  Comp.bind (Comp.emit .wordSub
    (⟨indices.val.1-indices.val.2,rfl⟩ : {gap : ℕ // gap=indices.val.1-indices.val.2})) fun gap=>
  Comp.bind (Comp.emit .wordShift
    (⟨2^gap.val,rfl⟩ : {offset : ℕ // offset=2^gap.val})) fun offset=>
    have hupper : offset.val<row.ids.size := by
      have hb:=(ownerEndpointIndices_bound key.vertex key.nonroot).1
      rw [offset.property,gap.property,indices.property,key.u_eq,key.q_eq]
      simp only [Prod.fst,Prod.snd]
      rw [row.ids_size,row.count_eq,hp,hq,key.piece_eq,key.q_eq]
      omega
    have hlower : 16<row.ids.size := by
      have hb:=(ownerEndpointIndices_bound key.vertex key.nonroot).2
      rw [row.ids_size,row.count_eq,hp,hq,key.piece_eq,key.q_eq]
      omega
    Comp.bind (Comp.emit .arrayRead
      (⟨row.ids[offset.val],rfl⟩ : {id : Fin arrays.size // id=row.ids[offset.val]})) fun upper=>
    Comp.bind (Comp.emit .arrayRead
      (⟨row.ids[16],rfl⟩ : {id : Fin arrays.size // id=row.ids[16]})) fun lower=>
      Comp.emitN .arrayWrite 2 {
        upper:=upper.val
        lower:=lower.val
        upper_eq:=by
          apply paperMarker_eq_of_ticks
          have h:=row.marker_at arrays equiv hlabels ⟨offset.val,hupper⟩
          change (allMarkersList D cert)[(equiv upper.val).val]=_
          rw [upper.property]
          rw [h]
          simp only [paperOwnerUpperMarker,markerIdx,List.getElem_idxOf]
          apply Prod.ext
          · exact hp.trans key.piece_eq
          · rw [hq,offset.property,gap.property,indices.property,key.u_eq,key.q_eq,←pow_add]
            have hqu:=qIdx_add_five_lt_uIdx D cert key.nonroot
            rw [Nat.sub_add_cancel (by omega)]
        lower_eq:=by
          apply paperMarker_eq_of_ticks
          have h:=row.marker_at arrays equiv hlabels ⟨16,hlower⟩
          change (allMarkersList D cert)[(equiv lower.val).val]=_
          rw [lower.property,h]
          simp only [paperOwnerLowerMarker,markerIdx,List.getElem_idxOf]
          exact Prod.ext (hp.trans key.piece_eq) (by rw [hq,key.q_eq]) }

theorem readOwnerEndpointMarkers_cost
    (key : OwnerWidthKey (D := D) (cert := cert))
    (row : RetainedOwnerWidthCalendar arrays)
    (hp : row.piece=key.piece) (hq : row.q=key.q) :
    (readOwnerEndpointMarkers arrays equiv hlabels key row hp hq).cost=8 := by
  rfl
end SSSP.Auxiliary
