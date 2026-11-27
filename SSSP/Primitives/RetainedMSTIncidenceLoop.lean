import SSSP.Primitives.RetainedMSTScanFrame
import SSSP.Primitives.HandleBucketSemantics

/-! A pointer-driven incidence scan. The next position is loaded from the
actual retained link column. Every loop guard, dispatch, and recursive call is
charged. Logical chains and source coherence are erased termination/invariant
proofs; neither a list spine nor a declared list length drives execution. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedMSTScanFrame
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} {input : RetainedMSTQuotient Q live}
    {visited : RetainedScalarArray capacity ℕ Q.H.n} {growth : ℕ} {current : Fin Q.H.n}

noncomputable def scan (buckets : RetainedHandleBuckets capacity handles nodes live)
    (count_eq : handles=2*Q.H.m) (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth)
    (position : ℕ) (bounded : position≤handles)
    (coherent : ∀handle∈buckets.chainFrom position,incidenceSourceSpec count_eq handle=current)
    (frame : RetainedMSTScanFrame input visited growth current) :
    Comp (RetainedMSTScanFrame input visited growth current) :=
  (Comp.wordEq position buckets.next.span.length).bindCertified fun tested comparison=>
  (Comp.branchValue tested).bindCertified fun selected selection=>
    if stopped : selected=true then Comp.pure frame else
      have active : position<handles :=by
        have different : position≠handles :=by
          intro same
          apply stopped
          have selected_eq : selected=decide (position=buckets.next.span.length) :=selection.trans comparison
          simpa only [same,buckets.next.span_length_eq,decide_true] using selected_eq
        omega
      let handle : Fin handles:=⟨position,active⟩
      have source : incidenceSourceSpec count_eq handle=current :=by
        apply coherent handle
        rw [RetainedHandleBuckets.chainFrom_node buckets handle]
        exact List.mem_cons_self
      (readRetainedScalar buckets.next buckets.next_owned handle).bindCertified fun nextPosition sameNext=>
        have next_eq : nextPosition=buckets.link handle :=sameNext.trans (readRetainedScalar_val _ _ _)
        have next_bound : nextPosition≤handles :=by rw [next_eq];exact buckets.next_le handle
        have progress : position<nextPosition :=by rw [next_eq];exact buckets.advances handle
        have tailCoherent : ∀candidate∈buckets.chainFrom nextPosition,
            incidenceSourceSpec count_eq candidate=current :=by
          intro candidate member
          apply coherent candidate
          rw [RetainedHandleBuckets.chainFrom_node buckets handle]
          exact List.mem_cons_of_mem _ (by simpa only [next_eq] using member)
        (frame.inspect count_eq visited_owned growthCode code_eq atGrowth handle source).bind fun nextFrame=>
          Comp.bind (Comp.emit .call ()) fun _=>
            scan buckets count_eq visited_owned growthCode code_eq atGrowth
              nextPosition next_bound tailCoherent nextFrame
termination_by handles-position
decreasing_by omega
end SSSP.Primitives.RetainedMSTScanFrame
