import SSSP.Primitives.RetainedTraversalRowPreservation

/-! Erased induction over the actual chain, with per-handle semantic premises.
The list view indexes the proof only; it never supplies the runtime next link. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

 theorem walkRow_preservesOn (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (P : RetainedTraversalRowFrame layout current params→Prop)
    (position : ℕ) (bounded : position ≤ handles)
    (step : ∀handle∈buckets.chainFrom position,∀frame,P frame→
      P (visitIncidence input count_eq eligible handle frame).val)
    (frame : RetainedTraversalRowFrame layout current params) (holds : P frame) :
    P (walkRow input buckets count_eq eligible position bounded frame).val :=by
  rw [walkRow]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : position=handles
  · simpa only [buckets.next.span_length_eq,ended,decide_true,↓reduceDIte,Comp.pure_val] using holds
  · have active : position < handles :=lt_of_le_of_ne bounded ended
    let handle : Fin handles:=⟨position,active⟩
    let next:=readRetainedScalar buckets.next buckets.next_owned handle
    have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
    have nextBound : next.val ≤ handles :=by rw [next_eq];exact buckets.next_le handle
    have chain : buckets.chainFrom position=handle::buckets.chainFrom next.val :=by
      rw [next_eq];exact buckets.chainFrom_node handle
    have thisStep:=step handle (by rw [chain];exact List.mem_cons_self) frame holds
    have tailStep : ∀node∈buckets.chainFrom next.val,∀nextFrame,P nextFrame→
        P (visitIncidence input count_eq eligible node nextFrame).val :=by
      intro node belongs nextFrame invariant
      exact step node (by rw [chain];exact List.mem_cons_of_mem _ belongs) nextFrame invariant
    have result:=walkRow_preservesOn input buckets count_eq eligible P next.val nextBound tailStep
      (visitIncidence input count_eq eligible handle frame).val thisStep
    simpa only [buckets.next.span_length_eq,ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val] using result
termination_by handles-position
decreasing_by
  have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
  have advances:=buckets.advances handle
  change position < buckets.link handle at advances
  rw [next_eq]
  omega
end SSSP.Primitives.RetainedTraversalRowFrame
