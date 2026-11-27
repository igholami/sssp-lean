import SSSP.Primitives.RetainedMSTIncidenceLoop
import SSSP.Primitives.MSTScanComposition

/-! Exact reference values for the actual pointer-driven loop. The list of
incidences is a mathematical observation of stored pointers, never a runtime
input or an uncharged control structure. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedMSTScanFrame
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} {input : RetainedMSTQuotient Q live}
    {visited : RetainedScalarArray capacity ℕ Q.H.n} {growth : ℕ} {current : Fin Q.H.n}

 theorem scan_reference (buckets : RetainedHandleBuckets capacity handles nodes live)
    (count_eq : handles=2*Q.H.m) (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth)
    (position : ℕ) (bounded : position≤handles)
    (coherent : ∀handle∈buckets.chainFrom position,incidenceSourceSpec count_eq handle=current)
    (frame : RetainedMSTScanFrame input visited growth current) :
    (scan buckets count_eq visited_owned growthCode code_eq atGrowth position bounded coherent frame).val.state.reference=
      (scanIncEdges Q growth (mstOwnerView visited) current
        ((buckets.chainFrom position).map (incidenceEdgeSpec count_eq)) frame.state.reference).val :=by
  rw [scan]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : position=handles
  · simp only [buckets.next.span_length_eq,ended,decide_true,↓reduceDIte,Comp.pure_val,
      RetainedHandleBuckets.chainFrom_sentinel,List.map_nil,scanIncEdges]
  · have active : position<handles :=lt_of_le_of_ne bounded ended
    let handle : Fin handles:=⟨position,active⟩
    let next:=readRetainedScalar buckets.next buckets.next_owned handle
    have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
    have next_bound : next.val≤handles :=by rw [next_eq];exact buckets.next_le handle
    have source : incidenceSourceSpec count_eq handle=current :=by
      apply coherent handle
      rw [RetainedHandleBuckets.chainFrom_node buckets handle]
      exact List.mem_cons_self
    have tailCoherent : ∀candidate∈buckets.chainFrom next.val,
        incidenceSourceSpec count_eq candidate=current :=by
      intro candidate member
      apply coherent candidate
      rw [RetainedHandleBuckets.chainFrom_node buckets handle]
      exact List.mem_cons_of_mem _ (by simpa only [next_eq] using member)
    let inspected:=frame.inspect count_eq visited_owned growthCode code_eq atGrowth handle source
    have rest:=scan_reference buckets count_eq visited_owned growthCode code_eq atGrowth
      next.val next_bound tailCoherent inspected.val
    have same : inspected.val.state.reference=
        (scanIncEdges Q growth (mstOwnerView visited) current [incidenceEdgeSpec count_eq handle]
          frame.state.reference).val :=
      inspectRetainedMSTIncidence_reference input count_eq visited visited_owned growth growthCode code_eq
        current handle source frame.state
    simp only [buckets.next.span_length_eq,ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val]
    change (scan buckets count_eq visited_owned growthCode code_eq atGrowth next.val next_bound
      tailCoherent inspected.val).val.state.reference=_
    rw [rest,RetainedHandleBuckets.chainFrom_node buckets handle,List.map_cons,scanIncEdges_cons_val]
    rw [same,next_eq]
termination_by handles-position
decreasing_by
  have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
  have advances:=buckets.advances handle
  have bound:=buckets.next_le handle
  change position<buckets.link handle at advances
  rw [next_eq]
  omega

 theorem scan_complete_invariant (buckets : RetainedHandleBuckets capacity handles nodes live)
    (count_eq : handles=2*Q.H.m) (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth)
    (position : ℕ) (bounded : position≤handles)
    (coherent : ∀handle∈buckets.chainFrom position,incidenceSourceSpec count_eq handle=current)
    (frame : RetainedMSTScanFrame input visited growth current)
    (done : List (Fin Q.H.m)) (invariant : ScanInv Q growth (mstOwnerView visited) current done frame.state.reference) :
    ScanInv Q growth (mstOwnerView visited) current
      (((buckets.chainFrom position).map (incidenceEdgeSpec count_eq))++done)
      (scan buckets count_eq visited_owned growthCode code_eq atGrowth position bounded coherent frame).val.state.reference :=by
  rw [scan_reference]
  apply scanIncEdges_invariant Q growth (mstOwnerView visited) current atGrowth _ done _ _ invariant
  intro edge member
  obtain ⟨handle,belongs,rfl⟩:=List.mem_map.mp member
  exact incidence_source_incident count_eq handle current (coherent handle belongs)
end SSSP.Primitives.RetainedMSTScanFrame
