import SSSP.Primitives.RetainedEulerState
import SSSP.Model.CertifiedStep
import SSSP.Primitives.RetainedTraversalStackProperties

/-! Finish a frame whose stored child cursor is the sentinel. The root frame
returns its existing output column; other frames pop and append the loaded
parent vertex. No continuation stack is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedEulerState
open SSSP.Model
variable {capacity n total : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {childBefore : ScalarArena capacity} {childLive : List (ScalarSpan capacity)}
    {forest : RootedForest n} {children : RetainedChildLists parents childBefore childLive}
    {expected : List ℕ} {live : List (ScalarSpan capacity)} {outputSpan : ScalarSpan capacity}

@[inline] noncomputable def retreat
    (state : RetainedEulerState (total:=total) forest children expected live outputSpan)
    (length : expected.length=total) (positive : 0<state.stack.height)
    (endpoint : (state.stack.topLink positive).val=n) :
    Comp (Comp.CertifiedStep (β:=RetainedEulerOutput (total:=total) expected live outputSpan)
      (fun after before : RetainedEulerState (total:=total) forest children expected live outputSpan=>after.measure<before.measure) state) :=by
  let remaining:=Comp.wordSub state.stack.nodes.written 1
  let guard:=Comp.wordZeroGuard remaining.val
  have oldFrames:=state.stack.reverse_top positive
  have emptyChain : children.buckets.chainFrom (state.stack.topLink positive).val=[] :=by
    rw [endpoint]
    exact children.buckets.chainFrom_sentinel
  if stopped : guard.val.val=true then
    have zero : remaining.val=0 :=of_decide_eq_true (by rw [←guard.val.property];exact stopped)
    have popEmpty : (state.stack.pop positive).val.height=0 :=zero
    have framesEmpty : (state.stack.pop positive).val.frames.reverse=[] :=by
      apply List.length_eq_zero_iff.mp
      rw [List.length_reverse,RetainedTraversalStack.frames_length,popEmpty]
    have finished : RetainedEulerZipper.future forest children.buckets.chainFrom state.stack.frames.reverse=[] :=by
      rw [oldFrames,framesEmpty]
      exact RetainedEulerZipper.pop_last forest children.buckets.chainFrom _ _ emptyChain
    exact ⟨Comp.CertifiedStep.done (state.finishTour finished length),remaining.trace++guard.trace⟩
  else
    let popped:=state.stack.pop positive
    have stillPositive : 0<popped.val.height :=by
      have notZero : remaining.val≠0 :=by
        intro zero
        apply stopped
        rw [guard.val.property,zero]
        rfl
      exact Nat.pos_of_ne_zero notZero
    let node:=popped.val.topNode stillPositive
    have parentFrames:=popped.val.reverse_top stillPositive
    have restTour : RetainedEulerZipper.future forest children.buckets.chainFrom state.stack.frames.reverse=
        node.val.val::RetainedEulerZipper.future forest children.buckets.chainFrom popped.val.frames.reverse :=by
      rw [oldFrames,parentFrames]
      exact RetainedEulerZipper.pop_parent forest children.buckets.chainFrom _ _ _ _ emptyChain
    have room : state.output.written<total :=state.output_room length (by rw [restTour];simp)
    let appended:=appendRetainedScalarPrefix state.output state.output_owned node.val.val room
    let result : RetainedEulerState (total:=total) forest children expected live outputSpan := {
      output:=appended.val
      output_owned:=appendRetainedScalarPrefix_owned _ _ _ _
      output_span:=(appendRetainedScalarPrefix_span state.output state.output_owned node.val.val room).trans state.output_span
      stack:=popped.val
      output_nodes:=by rw [appendRetainedScalarPrefix_span,(state.stack.pop_spans positive).1];exact state.output_nodes
      output_links:=by rw [appendRetainedScalarPrefix_span,(state.stack.pop_spans positive).2];exact state.output_links
      frames_valid:=by
        have valid:=state.frames_valid
        rw [oldFrames] at valid
        exact valid.1
      tour:=by
        rw [RetainedScalarPrefix.append_values,List.append_assoc,List.singleton_append,←restTour]
        exact state.tour }
    have progress : result.measure<state.measure :=by
      change RetainedEulerZipper.measure forest children.buckets.chainFrom popped.val.frames.reverse<
        RetainedEulerZipper.measure forest children.buckets.chainFrom state.stack.frames.reverse
      rw [oldFrames]
      exact RetainedEulerZipper.pop_progress forest children.buckets.chainFrom _ _ _ emptyChain
    exact ⟨Comp.CertifiedStep.next result progress,
      remaining.trace++guard.trace++popped.trace++node.trace++appended.trace⟩

theorem retreat_cost
    (state : RetainedEulerState (total:=total) forest children expected live outputSpan)
    (length : expected.length=total) (positive : 0<state.stack.height)
    (endpoint : (state.stack.topLink positive).val=n) :
    (state.retreat length positive endpoint).cost≤23 :=by
  unfold retreat
  dsimp only
  split_ifs
  all_goals
    simp only [Comp.cost,List.length_append]
    have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
    simp only [asCost,Comp.wordSub_cost,Comp.wordZeroGuard_cost,
      RetainedTraversalStack.pop_cost,RetainedTraversalStack.topNode_cost,appendRetainedScalarPrefix_cost]
    omega
end SSSP.Primitives.RetainedEulerState
