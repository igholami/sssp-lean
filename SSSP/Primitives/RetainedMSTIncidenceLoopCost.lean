import SSSP.Primitives.RetainedMSTIncidenceLoop

/-! The scan budget is derived from actual pointer iterations. The logical
chain length and heap potential below are erased analysis quantities. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SSSP.Primitives.RetainedMSTScanFrame
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} {input : RetainedMSTQuotient Q live}
    {visited : RetainedScalarArray capacity ℕ Q.H.n} {growth : ℕ} {current : Fin Q.H.n}

noncomputable def frontierWork (run : Comp (RetainedMSTScanFrame input visited growth current)) : ℕ :=
  run.cost+fibonacciHeapOverhead*(8*run.val.state.heap.potential)

 theorem scan_amortized (buckets : RetainedHandleBuckets capacity handles nodes live)
    (count_eq : handles=2*Q.H.m) (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth)
    (position : ℕ) (bounded : position≤handles)
    (coherent : ∀handle∈buckets.chainFrom position,incidenceSourceSpec count_eq handle=current)
    (frame : RetainedMSTScanFrame input visited growth current) :
    frontierWork (scan buckets count_eq visited_owned growthCode code_eq atGrowth position bounded coherent frame)≤
      fibonacciHeapOverhead*(8*frame.state.heap.potential)+
        (2*initializableArrayOverhead+40*fibonacciHeapOverhead+45)*(buckets.chainFrom position).length+2 :=by
  rw [scan]
  simp only [frontierWork,Comp.bindCertified_cost,Comp.bindCertified_val,Comp.wordEq_val,
    Comp.wordEq_cost,Comp.branchValue_val,Comp.branchValue_cost]
  by_cases ended : position=handles
  · simp only [buckets.next.span_length_eq,ended,decide_true,↓reduceDIte,
      Comp.pure_cost,Comp.pure_val,RetainedHandleBuckets.chainFrom_sentinel,
      List.length_nil,Nat.mul_zero]
    omega
  · have active : position<handles :=lt_of_le_of_ne bounded ended
    let handle : Fin handles:=⟨position,active⟩
    let next:=readRetainedScalar buckets.next buckets.next_owned handle
    have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
    have next_bound : next.val≤handles :=by rw [next_eq];exact buckets.next_le handle
    have progress : position<next.val :=by rw [next_eq];exact buckets.advances handle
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
    have stepBound:=frame.inspect_amortized count_eq visited_owned growthCode code_eq atGrowth handle source
    have rest:=scan_amortized buckets count_eq visited_owned growthCode code_eq atGrowth
      next.val next_bound tailCoherent inspected.val
    have chain : (buckets.chainFrom next.val).length+1=(buckets.chainFrom position).length :=by
      rw [next_eq]
      exact (congrArg List.length (RetainedHandleBuckets.chainFrom_node buckets handle)).symm
    simp only [buckets.next.span_length_eq,ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_cost,Comp.bindCertified_val,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,
      readRetainedScalar_cost]
    change 1+(1+(4+((inspected.cost+(1+
      (scan buckets count_eq visited_owned growthCode code_eq atGrowth next.val next_bound
        tailCoherent inspected.val).cost)))))+
      fibonacciHeapOverhead*(8*(scan buckets count_eq visited_owned growthCode code_eq atGrowth next.val
        next_bound tailCoherent inspected.val).val.state.heap.potential)≤_
    dsimp only [frontierWork] at rest
    nlinarith
termination_by handles-position
decreasing_by
  have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
  have advances:=buckets.advances handle
  have bound:=buckets.next_le handle
  change position<buckets.link handle at advances
  rw [next_eq]
  omega
end SSSP.Primitives.RetainedMSTScanFrame
