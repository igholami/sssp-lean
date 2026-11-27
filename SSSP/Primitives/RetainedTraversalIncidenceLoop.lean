import SSSP.Primitives.RetainedTraversalIncidence
import SSSP.Primitives.HandleBucketSemantics

/-! Execute a whole stored incidence chain. Guards use the retained descriptor
length, next positions come from actual link reads, and recursion is charged.
The chain denotation is used only to prove termination and the cost bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

noncomputable def walkRow (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ handles) (frame : RetainedTraversalRowFrame layout current params) :
    Comp (RetainedTraversalRowFrame layout current params) :=
  (Comp.wordEq position buckets.next.span.length).bindCertified fun tested comparison=>
  (Comp.branchValue tested).bindCertified fun selected selection=>
    if stopped : selected=true then Comp.pure frame else
      have active : position < handles :=by
        have different : position ≠ handles :=by
          intro same
          apply stopped
          have tested_eq : selected=decide (position=buckets.next.span.length) :=selection.trans comparison
          simpa only [same,buckets.next.span_length_eq,decide_true] using tested_eq
        omega
      let handle : Fin handles:=⟨position,active⟩
      (readRetainedScalar buckets.next buckets.next_owned handle).bindCertified fun nextPosition sameNext=>
        have next_eq : nextPosition=buckets.link handle :=sameNext.trans (readRetainedScalar_val _ _ _)
        have nextBound : nextPosition ≤ handles :=by rw [next_eq];exact buckets.next_le handle
        have progress : position < nextPosition :=by rw [next_eq];exact buckets.advances handle
        (visitIncidence input count_eq eligible handle frame).bind fun nextFrame=>
          Comp.bind (Comp.emit .call ()) fun _=>
            walkRow input buckets count_eq eligible nextPosition nextBound nextFrame
termination_by handles-position
decreasing_by omega

 theorem walkRow_cost (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ handles) (frame : RetainedTraversalRowFrame layout current params)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost ≤ B) :
    (walkRow input buckets count_eq eligible position bounded frame).cost ≤
      (B+46)*(buckets.chainFrom position).length+2 :=by
  rw [walkRow]
  simp only [Comp.bindCertified_cost,Comp.wordEq_cost,Comp.wordEq_val,
    Comp.branchValue_val,Comp.branchValue_cost]
  by_cases ended : position=handles
  · simp only [buckets.next.span_length_eq,ended,decide_true,↓reduceDIte,Comp.pure_cost,
      RetainedHandleBuckets.chainFrom_sentinel,List.length_nil,Nat.mul_zero]
    omega
  · have active : position < handles :=lt_of_le_of_ne bounded ended
    let handle : Fin handles:=⟨position,active⟩
    let next:=readRetainedScalar buckets.next buckets.next_owned handle
    have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
    have nextBound : next.val ≤ handles :=by rw [next_eq];exact buckets.next_le handle
    let visited:=visitIncidence input count_eq eligible handle frame
    have stepBound:=visitIncidence_cost input count_eq eligible handle frame B bound
    have rest:=walkRow_cost input buckets count_eq eligible next.val nextBound visited.val B bound
    have chain : (buckets.chainFrom next.val).length+1=(buckets.chainFrom position).length :=by
      rw [next_eq]
      exact (congrArg List.length (RetainedHandleBuckets.chainFrom_node buckets handle)).symm
    simp only [buckets.next.span_length_eq,ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_cost,Comp.bindCertified_val,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,
      readRetainedScalar_cost]
    change 1+(1+(4+(visited.cost+(1+(walkRow input buckets count_eq eligible next.val nextBound visited.val).cost)))) ≤ _
    nlinarith
termination_by handles-position
decreasing_by
  have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
  have advances:=buckets.advances handle
  have bound:=buckets.next_le handle
  change position < buckets.link handle at advances
  rw [next_eq]
  omega
end SSSP.Primitives.RetainedTraversalRowFrame
