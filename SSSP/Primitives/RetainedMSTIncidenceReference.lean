import SSSP.Primitives.RetainedMSTIncidence
import SSSP.Primitives.RetainedMSTScanInvariant
import SSSP.Primitives.MSTIncidenceDenotation

/-! Existing single-edge cut/frontier semantics for the actual incidence
visit. Owner-code decoding below is used exclusively in erased proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

 theorem inspectRetainedMSTIncidence_reference {capacity count : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (count_eq : count=2*Q.H.m)
    (visited : RetainedScalarArray capacity ℕ Q.H.n)
    (visited_owned : ScalarArrayOwnership live visited) (growth growthCode : ℕ)
    (code_eq : growthCode=growth+1) (current : Fin Q.H.n) (handle : Fin count)
    (source : incidenceSourceSpec count_eq handle=current) (state : RetainedMSTGrowthState Q.H) :
    (inspectRetainedMSTIncidence input count_eq visited visited_owned growthCode handle state).val.reference=
      (scanIncEdges Q growth (mstOwnerView visited) current [incidenceEdgeSpec count_eq handle]
        state.reference).val :=by
  have target:=incidence_target_otherEnd count_eq handle current source
  rw [inspectRetainedMSTIncidence_val]
  change (if visited.cells[(incidenceTargetSpec count_eq handle).val]'_=growthCode then state
    else (relaxRetainedMSTBoundary input (incidenceEdgeSpec count_eq handle)
      (incidenceTargetSpec count_eq handle) state).val).reference=_
  simp only [target]
  by_cases inside : visited.cells[(Q.H.otherEnd current (incidenceEdgeSpec count_eq handle)).val]'
      (by rw [visited.size_eq];exact (Q.H.otherEnd current _).isLt)=growthCode
  · have belongs : mstOwnerView visited (Q.H.otherEnd current (incidenceEdgeSpec count_eq handle))=
        some growth :=by
      apply (decodeMSTOwner_eq _ _).mpr
      exact inside.trans code_eq
    simp only [inside,↓reduceIte,scanIncEdges,Comp.bind_val',readGrowthOtherEnd_val,
      Comp.emit_val,belongs,decide_true]
    rfl
  · have outside : mstOwnerView visited (Q.H.otherEnd current (incidenceEdgeSpec count_eq handle))≠
        some growth :=by
      intro belongs
      apply inside
      exact ((decodeMSTOwner_eq _ _).mp belongs).trans code_eq.symm
    simp only [inside,↓reduceIte]
    exact relaxRetainedMSTBoundary_scan_reference input _ current growth _ outside state
end SSSP.Primitives
