import SSSP.Primitives.RetainedEulerFrames
import SSSP.Primitives.RetainedChildReaders
import SSSP.Primitives.RetainedTraversalStackView
import SSSP.Primitives.RetainedPrefixValues

/-! Runtime DFS state with erased path/tour invariants. Expected tours and
remaining-tour lists occur only in propositions and the termination measure;
output data lives in the actually written scalar prefix. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedEulerOutput {capacity total : ℕ} (expected : List ℕ)
    (live : List (ScalarSpan capacity)) (span : ScalarSpan capacity) where
  column : RetainedScalarArray capacity ℕ total
  owned : ScalarArrayOwnership live column
  span_eq : column.span=span
  correct : column.cells.toList=expected

structure RetainedEulerState {capacity n total : ℕ}
    {parents : RetainedScalarArray capacity ℕ n} {childBefore : ScalarArena capacity}
    {childLive : List (ScalarSpan capacity)}
    (forest : RootedForest n) (children : RetainedChildLists parents childBefore childLive)
    (expected : List ℕ) (live : List (ScalarSpan capacity)) (outputSpan : ScalarSpan capacity) where
  output : RetainedScalarPrefix capacity ℕ total
  output_owned : ScalarPrefixOwnership live output
  output_span : output.span=outputSpan
  stack : RetainedTraversalStack capacity n live
  output_nodes : output.span.Disjoint stack.nodes.span
  output_links : output.span.Disjoint stack.links.span
  frames_valid : RetainedEulerZipper.ValidFrames forest children.buckets.chainFrom stack.frames.reverse
  tour : output.values++RetainedEulerZipper.future forest children.buckets.chainFrom stack.frames.reverse=expected

namespace RetainedEulerState
variable {capacity n total : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {childBefore : ScalarArena capacity} {childLive : List (ScalarSpan capacity)}
    {forest : RootedForest n} {children : RetainedChildLists parents childBefore childLive}
    {expected : List ℕ} {live : List (ScalarSpan capacity)} {outputSpan : ScalarSpan capacity}

/-- Pure alias of existing initialized cells when the remaining tour is empty.
No entry is read from `expected` to produce the returned array. -/
@[inline] def finishTour (state : RetainedEulerState (total:=total) forest children expected live outputSpan)
    (remaining : RetainedEulerZipper.future forest children.buckets.chainFrom state.stack.frames.reverse=[])
    (length : expected.length=total) : RetainedEulerOutput (total:=total) expected live outputSpan :=by
  have values : state.output.values=expected :=by
    have tour:=state.tour
    simpa only [remaining,List.append_nil] using tour
  have full : state.output.written=total :=by
    have sizes:=congrArg List.length values
    simpa only [RetainedScalarPrefix.values_length,length] using sizes
  exact {
    column:=state.output.completed full
    owned:=state.output_owned
    span_eq:=state.output_span
    correct:=(state.output.completed_values full).trans values }

@[inline] def finish (state : RetainedEulerState (total:=total) forest children expected live outputSpan)
    (empty : state.stack.height=0) (length : expected.length=total) :
    RetainedEulerOutput (total:=total) expected live outputSpan :=by
  have emptyFrames : state.stack.frames=[] :=List.length_eq_zero_iff.mp (by rw [RetainedTraversalStack.frames_length,empty])
  exact state.finishTour (by rw [emptyFrames];rfl) length

theorem output_room (state : RetainedEulerState (total:=total) forest children expected live outputSpan)
    (length : expected.length=total)
    (remaining : 0<(RetainedEulerZipper.future forest children.buckets.chainFrom state.stack.frames.reverse).length) :
    state.output.written<total :=by
  have sizes:=congrArg List.length state.tour
  simp only [List.length_append,RetainedScalarPrefix.values_length,length] at sizes
  omega

/-- This mathematical measure is supplied only to `Comp.whileWF`; its body
never evaluates it to select a branch or allocate storage. -/
def measure (state : RetainedEulerState (total:=total) forest children expected live outputSpan) : ℕ :=
  RetainedEulerZipper.measure forest children.buckets.chainFrom state.stack.frames.reverse
end RetainedEulerState
end SSSP.Primitives
