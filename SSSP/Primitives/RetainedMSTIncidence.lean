import SSSP.Primitives.RetainedMSTRelaxationCost
import SSSP.Primitives.RetainedIncidenceAccess

/-! Actual MST incidence visit. Decoding supplies the edge identifier and
charged orientation decision; a scalar endpoint/owner read then controls the
charged within-growth test. The boundary update is the actual raw-heap code. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

@[inline] noncomputable def inspectRetainedMSTIncidence {capacity count : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (count_eq : count=2*Q.H.m)
    (visited : RetainedScalarArray capacity ℕ Q.H.n)
    (visited_owned : ScalarArrayOwnership live visited) (growthCode : ℕ)
    (handle : Fin count) (state : RetainedMSTGrowthState Q.H) : Comp (RetainedMSTGrowthState Q.H) :=
  (decodeRetainedIncidence count_eq handle).bind fun decoded=>
  (if decoded.2 then input.graph.readTarget decoded.1 else input.graph.readSource decoded.1).bind fun vertex=>
  (readRetainedScalar visited visited_owned vertex).bind fun owner=>
  (Comp.wordEq owner growthCode).bind fun inside=>
  (Comp.branchValue inside).bind fun selected=>
    if selected then Comp.pure state else relaxRetainedMSTBoundary input decoded.1 vertex state

/-- The decoded neighbor and edge appearing here are erased denotations of
actual returned registers, not callbacks used to manufacture runtime values. -/
theorem inspectRetainedMSTIncidence_val {capacity count : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (count_eq : count=2*Q.H.m)
    (visited : RetainedScalarArray capacity ℕ Q.H.n)
    (visited_owned : ScalarArrayOwnership live visited) (growthCode : ℕ)
    (handle : Fin count) (state : RetainedMSTGrowthState Q.H) :
    (inspectRetainedMSTIncidence input count_eq visited visited_owned growthCode handle state).val=
      let edge:=incidenceEdgeSpec count_eq handle
      let vertex:=if incidenceForwardSpec handle.val then Q.H.v edge else Q.H.u edge
      if visited.cells[vertex.val]'(by rw [visited.size_eq];exact vertex.isLt)=growthCode then state
      else (relaxRetainedMSTBoundary input edge vertex state).val :=by
  simp only [inspectRetainedMSTIncidence,Comp.bind_val',decodeRetainedIncidence_val,
    Comp.branchValue_val,Comp.wordEq_val]
  split_ifs <;>simp_all [ReadonlyGraphInput.readTarget_val,ReadonlyGraphInput.readSource_val,
    readRetainedScalar_val]
end SSSP.Primitives
