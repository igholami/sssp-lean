import SSSP.Local.RetainedOwnerBoundaryPairRun
import SSSP.Local.RetainedOwnerBoundaryBounds
import SSSP.Local.RetainedOwnerComponentExtension

/-! Preserve current boundary columns through a genuine new arena allocation. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace BoundaryState
variable {input : RetainedMSTSelectionInput G T root capacity live}

@[inline] def extend {α : Type} {size : ℕ} (state : BoundaryState input)
    (allocation : RetainedScalarAllocation α size input.graph.arena live) : BoundaryState (input.extend allocation) := {
  components:=state.components.extend allocation
  firstPivot:=state.firstPivot
  firstChild:=state.firstChild
  secondPivot:=state.secondPivot
  secondChild:=state.secondChild
  firstPivot_owned:=allocation.preserveOwnership state.firstPivot state.firstPivot_owned
  firstChild_owned:=allocation.preserveOwnership state.firstChild state.firstChild_owned
  secondPivot_owned:=allocation.preserveOwnership state.secondPivot state.secondPivot_owned
  secondChild_owned:=allocation.preserveOwnership state.secondChild state.secondChild_owned }

 theorem extend_bounded {α : Type} {size : ℕ} (state : BoundaryState input)
    (bounded : state.Bounded) (allocation : RetainedScalarAllocation α size input.graph.arena live) :
    (state.extend allocation).Bounded :=by intro row;exact bounded row

 theorem extend_pairs {α : Type} {size : ℕ} (state : BoundaryState input)
    (pairs : PairsValid state.components state) (allocation : RetainedScalarAllocation α size input.graph.arena live) :
    PairsValid (state.extend allocation).components (state.extend allocation) :=by
  intro row pivot
  constructor
  · intro seen
    change state.firstValue row=pivot.val+1 at seen
    obtain ⟨child,code,event⟩:=(pairs row pivot).1 seen
    refine ⟨child,code,?_⟩
    have same : boundaryEvent (input.extend allocation) (state.extend allocation).components child=
        boundaryEvent input state.components child:=rfl
    exact same.trans event
  · intro seen
    change state.secondValue row=pivot.val+1 at seen
    obtain ⟨child,code,event⟩:=(pairs row pivot).2 seen
    refine ⟨child,code,?_⟩
    have same : boundaryEvent (input.extend allocation) (state.extend allocation).components child=
        boundaryEvent input state.components child:=rfl
    exact same.trans event

end BoundaryState
end SSSP.Local.RetainedOwnerResidual
