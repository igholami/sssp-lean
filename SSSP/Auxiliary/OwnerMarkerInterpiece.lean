import SSSP.Auxiliary.OwnerMarkerNetwork

/-! Interpiece marker edges obtained by scanning actual endpoint, piece,
radius and endpoint-marker arrays. The scan retains allocated word IDs;
semantic integer coordinates occur only in its correctness certificate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def paperOwnerUpperMarker (v : Fin (auxGraph D cert).n)
    (hv : v ≠ auxRoot D cert) : Fin (markerDAG D cert).k :=
  markerIdx D cert (graphPieceRep D cert v) (2 ^ uIdx D cert v)
    ⟨Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert v).mpr hv),
      uIdx_pow_mem_pieceMarkerCoords D cert hv⟩

noncomputable def paperOwnerLowerMarker (v : Fin (auxGraph D cert).n)
    (hv : v ≠ auxRoot D cert) : Fin (markerDAG D cert).k :=
  markerIdx D cert (graphPieceRep D cert v) (16 * 2 ^ qIdx D cert v)
    ⟨Finset.mem_image_of_mem _ ((mem_nonRootVerts_iff D cert v).mpr hv),
      sixteen_qIdx_mem_pieceMarkerCoords D cert hv⟩

variable (arrays : OwnerMarkerArrays (D := D) (cert := cert))
  (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
  (piece : Fin (auxGraph D cert).n → Fin (auxGraph D cert).n)
  (upperRadius lowerRadius : Fin (auxGraph D cert).n → ℝ)
  (upperMarker lowerMarker : (v : Fin (auxGraph D cert).n) → v ≠ auxRoot D cert → Fin arrays.size)

noncomputable def readOwnerInterpieceEdge (e : Fin (auxGraph D cert).m) :
    Comp (Option (Fin arrays.size × Fin arrays.size)) :=
  Comp.bind (Comp.emit .arrayRead (source e)) fun u =>
  Comp.bind (Comp.emit .arrayRead (target e)) fun v =>
  Comp.bind (Comp.emit .arrayRead (piece u)) fun pu =>
  Comp.bind (Comp.emit .arrayRead (piece v)) fun pv =>
  Comp.bind (Comp.emitN .wordCmp 3
    (⟨decide (u ≠ auxRoot D cert ∧ v ≠ auxRoot D cert ∧ pu ≠ pv),rfl⟩ :
      {keep : Bool // keep = decide (u ≠ auxRoot D cert ∧ v ≠ auxRoot D cert ∧ pu ≠ pv)})) fun decision =>
  Comp.bind (Comp.emit .branch decision) fun decision =>
    if hkeep : decision.val = true then
      have h := of_decide_eq_true (decision.property.symm.trans hkeep)
      Comp.bind (Comp.emit .arrayRead (upperRadius u)) fun ru =>
      Comp.bind (Comp.emit .arrayRead (lowerRadius v)) fun rv =>
      Comp.bind (Comp.doubleReal 4 ru) fun scaled =>
      Comp.bind (Comp.realLt scaled rv) fun forward =>
      Comp.bind (Comp.emit .branch forward) fun forward =>
        if forward then
          Comp.bind (Comp.emit .arrayRead (upperMarker u h.1)) fun originID =>
          Comp.bind (Comp.emit .arrayRead (lowerMarker v h.2.1)) fun destinationID =>
            Comp.emit .arrayWrite (some (originID,destinationID))
        else
          Comp.bind (Comp.emit .arrayRead (upperMarker v h.2.1)) fun originID =>
          Comp.bind (Comp.emit .arrayRead (lowerMarker u h.1)) fun destinationID =>
            Comp.emit .arrayWrite (some (originID,destinationID))
    else Comp.pure none

theorem readOwnerInterpieceEdge_cost (e : Fin (auxGraph D cert).m) :
    (readOwnerInterpieceEdge arrays source target piece upperRadius lowerRadius upperMarker lowerMarker e).cost ≤ 40 := by
  unfold readOwnerInterpieceEdge
  simp only [Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,Comp.emitN_val]
  by_cases keep : decide (source e ≠ auxRoot D cert ∧ target e ≠ auxRoot D cert ∧ piece (source e) ≠ piece (target e)) = true
  · rw [dif_pos keep]
    simp only [Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,Comp.doubleReal_cost,Comp.realLt]
    split_ifs <;> norm_num [Comp.bind_cost',Comp.emit_cost]
  · rw [dif_neg keep]
    norm_num [Comp.pure_cost]

variable (equiv : Fin arrays.size ≃ Fin (markerDAG D cert).k)
  (hsource : ∀ e, source e = (auxGraph D cert).u e)
  (htarget : ∀ e, target e = (auxGraph D cert).v e)
  (hpiece : ∀ v, piece v = graphPieceRep D cert v)
  (hupper : ∀ v, upperRadius v = auxR D cert v)
  (hlower : ∀ v, lowerRadius v = auxr D cert v)
  (hupperMarker : ∀ v hv, equiv (upperMarker v hv) = paperOwnerUpperMarker v hv)
  (hlowerMarker : ∀ v hv, equiv (lowerMarker v hv) = paperOwnerLowerMarker v hv)

include hsource htarget hpiece hupper hlower hupperMarker hlowerMarker in
theorem readOwnerInterpieceEdge_paper (e : Fin (auxGraph D cert).m) :
    ((readOwnerInterpieceEdge arrays source target piece upperRadius lowerRadius upperMarker lowerMarker e).val.map
      (fun edge => (equiv edge.1,equiv edge.2))) = interpieceArcOpt D cert e := by
  unfold readOwnerInterpieceEdge
  simp only [Comp.bind_val',Comp.emit_val,Comp.emitN_val,hsource,htarget,hpiece,hupper,hlower]
  by_cases hn : (auxGraph D cert).u e ≠ auxRoot D cert ∧
      (auxGraph D cert).v e ≠ auxRoot D cert ∧
      graphPieceRep D cert ((auxGraph D cert).u e) ≠ graphPieceRep D cert ((auxGraph D cert).v e)
  · try simp only [hn,decide_true,↓reduceDIte]
    try simp only [Comp.bind_val',Comp.emit_val,Comp.doubleReal_val,Comp.realLt]
    norm_num only [show (2 : ℝ)^4 = 16 by norm_num]
    by_cases hd : 16 * auxR D cert ((auxGraph D cert).u e) < auxr D cert ((auxGraph D cert).v e)
    all_goals simp [hd,show (2 : ℝ)^4 = 16 by norm_num,
      Comp.bind_val',Comp.emit_val,Comp.doubleReal_val,Option.map,hupperMarker,hlowerMarker,
      interpieceArcOpt,hn,paperOwnerUpperMarker,paperOwnerLowerMarker] <;> rfl
  · simp [hn,interpieceArcOpt] <;> rfl

noncomputable def scanOwnerInterpieceEdges : List (Fin (auxGraph D cert).m) →
    Comp (List (Fin arrays.size × Fin arrays.size))
  | [] => Comp.pure []
  | e :: rest =>
      Comp.bind (readOwnerInterpieceEdge arrays source target piece upperRadius lowerRadius upperMarker lowerMarker e) fun edge =>
      Comp.bind (scanOwnerInterpieceEdges rest) fun tail =>
        match edge with
        | none => Comp.pure tail
        | some endpoints => Comp.emit .arrayWrite (endpoints :: tail)

theorem scanOwnerInterpieceEdges_cost (edges : List (Fin (auxGraph D cert).m)) :
    (scanOwnerInterpieceEdges arrays source target piece upperRadius lowerRadius upperMarker lowerMarker edges).cost ≤
      41 * edges.length := by
  induction edges with
  | nil => simp [scanOwnerInterpieceEdges]
  | cons e rest ih =>
      have he := readOwnerInterpieceEdge_cost arrays source target piece upperRadius lowerRadius upperMarker lowerMarker e
      simp only [scanOwnerInterpieceEdges,Comp.bind_cost',Comp.bind_val',List.length_cons]
      split <;> simp only [Comp.pure_cost,Comp.emit_cost] <;> omega

include hsource htarget hpiece hupper hlower hupperMarker hlowerMarker in
theorem scanOwnerInterpieceEdges_paper (edges : List (Fin (auxGraph D cert).m)) :
    ((scanOwnerInterpieceEdges arrays source target piece upperRadius lowerRadius upperMarker lowerMarker edges).val.map
      (fun edge => (equiv edge.1,equiv edge.2))) = edges.filterMap (interpieceArcOpt D cert) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      have he := readOwnerInterpieceEdge_paper arrays source target piece upperRadius lowerRadius upperMarker lowerMarker
        equiv hsource htarget hpiece hupper hlower hupperMarker hlowerMarker e
      simp only [scanOwnerInterpieceEdges,Comp.bind_val',List.filterMap_cons]
      cases hn : (readOwnerInterpieceEdge arrays source target piece upperRadius lowerRadius upperMarker lowerMarker e).val with
      | none =>
          simp only [hn,Option.map_none] at he
          simp only [he.symm,Comp.pure_val,ih] <;> rfl
      | some endpoints =>
          simp only [hn,Option.map_some] at he
          simp only [he.symm,Comp.emit_val,List.map_cons,ih] <;> rfl

end SSSP.Auxiliary
