import SSSP.Primitives.RetainedEulerState
import SSSP.Primitives.RetainedTraversalStackProperties

/-! Descend to one actual child read from the stored next-child cursor. Child
head/link loads, frame updates, and output append all contribute their traces. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedEulerState
open SSSP.Model
variable {capacity n total : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {childBefore : ScalarArena capacity} {childLive : List (ScalarSpan capacity)}
    {forest : RootedForest n} {children : RetainedChildLists parents childBefore childLive}
    {expected : List ℕ} {live : List (ScalarSpan capacity)} {outputSpan : ScalarSpan capacity}

@[inline] noncomputable def descend
    (state : RetainedEulerState (total:=total) forest children expected live outputSpan)
    (length : expected.length=total)
    (childCorrect : ∀v : Fin n,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (positive : 0<state.stack.height) (child : Fin n)
    (pointer : (state.stack.topLink positive).val=child.val) :
    Comp {after : RetainedEulerState (total:=total) forest children expected live outputSpan // after.measure<state.measure} :=by
  let next:=children.follow child
  let head:=children.first child
  let changed:=state.stack.setTopLink positive next.val (children.follow_le child)
  have oldFrames:=state.stack.reverse_top positive
  have tail : children.buckets.chainFrom (state.stack.topLink positive).val=
      child::children.buckets.chainFrom next.val :=by
    rw [pointer]
    exact children.follow_chain child
  have headCorrect : children.buckets.chainFrom head.val=SSSP.Primitives.children forest child :=childCorrect child
  have oldValid : RetainedEulerZipper.ValidFrames forest children.buckets.chainFrom
      (((state.stack.topNode positive).val.val,(state.stack.topLink positive).val)::
        (state.stack.pop positive).val.frames.reverse) :=by
    rw [←oldFrames]
    exact state.frames_valid
  have room : changed.val.height<n :=by
    rw [RetainedTraversalStack.setTopLink_height]
    have available:=RetainedEulerZipper.push_room forest children.buckets.chainFrom
      (state.stack.topNode positive).val.val (state.stack.topLink positive).val next.val child
      (state.stack.pop positive).val.frames.reverse oldValid tail
    simp only [List.length_reverse,RetainedTraversalStack.frames_length] at available
    have sizes:=congrArg List.length oldFrames
    simp only [List.length_reverse,RetainedTraversalStack.frames_length,List.length_cons] at sizes
    omega
  let pushed:=changed.val.push child head.val (children.first_le child) room
  have newFrames : pushed.val.frames.reverse=
      (child.val,head.val)::((state.stack.topNode positive).val.val,next.val)::
        (state.stack.pop positive).val.frames.reverse :=by
    rw [RetainedTraversalStack.push_reverse,RetainedTraversalStack.setTopLink_reverse]
  have remaining : RetainedEulerZipper.future forest children.buckets.chainFrom state.stack.frames.reverse=
      child.val::RetainedEulerZipper.future forest children.buckets.chainFrom pushed.val.frames.reverse :=by
    rw [oldFrames,newFrames]
    exact RetainedEulerZipper.push forest children.buckets.chainFrom
      (state.stack.topNode positive).val.val (state.stack.topLink positive).val next.val head.val child
      (state.stack.pop positive).val.frames.reverse tail headCorrect
  have outputRoom : state.output.written<total :=state.output_room length (by rw [remaining];simp)
  let appended:=appendRetainedScalarPrefix state.output state.output_owned child.val outputRoom
  let result : RetainedEulerState (total:=total) forest children expected live outputSpan := {
    output:=appended.val
    output_owned:=appendRetainedScalarPrefix_owned _ _ _ _
    output_span:=(appendRetainedScalarPrefix_span state.output state.output_owned child.val outputRoom).trans state.output_span
    stack:=pushed.val
    output_nodes:=by
      rw [appendRetainedScalarPrefix_span,(changed.val.push_spans child head.val (children.first_le child) room).1,
        (state.stack.setTopLink_spans positive next.val (children.follow_le child)).1]
      exact state.output_nodes
    output_links:=by
      rw [appendRetainedScalarPrefix_span,(changed.val.push_spans child head.val (children.first_le child) room).2,
        (state.stack.setTopLink_spans positive next.val (children.follow_le child)).2]
      exact state.output_links
    frames_valid:=by
      rw [newFrames]
      exact RetainedEulerZipper.push_valid forest children.buckets.chainFrom
        (state.stack.topNode positive).val.val (state.stack.topLink positive).val next.val head.val child
        (state.stack.pop positive).val.frames.reverse oldValid tail headCorrect
    tour:=by
      rw [RetainedScalarPrefix.append_values,List.append_assoc,List.singleton_append,←remaining]
      exact state.tour }
  have progress : result.measure<state.measure :=by
    change RetainedEulerZipper.measure forest children.buckets.chainFrom pushed.val.frames.reverse<
      RetainedEulerZipper.measure forest children.buckets.chainFrom state.stack.frames.reverse
    rw [oldFrames,newFrames]
    exact RetainedEulerZipper.push_progress forest children.buckets.chainFrom
      (state.stack.topNode positive).val.val (state.stack.topLink positive).val next.val head.val child
      (state.stack.pop positive).val.frames.reverse tail headCorrect
  exact ⟨⟨result,progress⟩,next.trace++head.trace++changed.trace++pushed.trace++appended.trace⟩

theorem descend_cost
    (state : RetainedEulerState (total:=total) forest children expected live outputSpan)
    (length : expected.length=total)
    (childCorrect : ∀v : Fin n,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (positive : 0<state.stack.height) (child : Fin n)
    (pointer : (state.stack.topLink positive).val=child.val) :
    (state.descend length childCorrect positive child pointer).cost=29 :=by
  unfold descend
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,RetainedChildLists.follow_cost,RetainedChildLists.first_cost,
    RetainedTraversalStack.setTopLink_cost,RetainedTraversalStack.push_cost,appendRetainedScalarPrefix_cost]
end SSSP.Primitives.RetainedEulerState
