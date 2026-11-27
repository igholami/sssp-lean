import SSSP.Primitives.RetainedTraversalIncidenceLoop
import SSSP.Primitives.RetainedTraversalIncidenceValues

/-! Erased induction over the actual pointer loop. No list walk supplies a
runtime result or determines an emitted operation count. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

 theorem walkRow_preserves (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (P : RetainedTraversalRowFrame layout current params→Prop)
    (step : ∀handle frame,P frame→P (visitIncidence input count_eq eligible handle frame).val)
    (position : ℕ) (bounded : position ≤ handles) (frame : RetainedTraversalRowFrame layout current params)
    (holds : P frame) : P (walkRow input buckets count_eq eligible position bounded frame).val :=by
  rw [walkRow]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : position=handles
  · simpa only [buckets.next.span_length_eq,ended,decide_true,↓reduceDIte,Comp.pure_val] using holds
  · have active : position < handles :=lt_of_le_of_ne bounded ended
    let handle : Fin handles:=⟨position,active⟩
    let next:=readRetainedScalar buckets.next buckets.next_owned handle
    have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
    have nextBound : next.val ≤ handles :=by rw [next_eq];exact buckets.next_le handle
    have result:=walkRow_preserves input buckets count_eq eligible P step next.val nextBound
      (visitIncidence input count_eq eligible handle frame).val (step handle frame holds)
    simpa only [buckets.next.span_length_eq,ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val] using result
termination_by handles-position
decreasing_by
  have next_eq : next.val=buckets.link handle :=readRetainedScalar_val _ _ _
  have advances:=buckets.advances handle
  change position < buckets.link handle at advances
  rw [next_eq]
  omega

 theorem walkRow_head (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ handles) (frame : RetainedTraversalRowFrame layout current params) :
    (walkRow input buckets count_eq eligible position bounded frame).val.state.headWord=frame.state.headWord :=by
  apply walkRow_preserves input buckets count_eq eligible
    (fun next=>next.state.headWord=frame.state.headWord) _ position bounded frame rfl
  intro handle next same
  exact (visitIncidence_head input count_eq eligible handle next).trans same

 theorem walkRow_written (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ handles) (frame : RetainedTraversalRowFrame layout current params) :
    frame.state.queue.written ≤ (walkRow input buckets count_eq eligible position bounded frame).val.state.queue.written :=by
  apply walkRow_preserves input buckets count_eq eligible
    (fun next=>frame.state.queue.written ≤ next.state.queue.written) _ position bounded frame (le_refl _)
  intro handle next below
  exact below.trans (visitIncidence_written input count_eq eligible handle next)
end SSSP.Primitives.RetainedTraversalRowFrame
