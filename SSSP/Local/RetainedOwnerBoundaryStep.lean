import SSSP.Local.RetainedOwnerComponentStep

/-! Two scalar boundary-pivot slots per deleted component. Original tree-edge
handles are encoded by child+1. For a tree component with at most two pivot
neighbors, retaining the latest boundary different from the first is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure BoundaryState (input : RetainedMSTSelectionInput G T root capacity live) where
  components : ComponentState input
  firstPivot : RetainedScalarArray capacity ℕ G.n
  firstChild : RetainedScalarArray capacity ℕ G.n
  secondPivot : RetainedScalarArray capacity ℕ G.n
  secondChild : RetainedScalarArray capacity ℕ G.n
  firstPivot_owned : ScalarArrayOwnership live firstPivot
  firstChild_owned : ScalarArrayOwnership live firstChild
  secondPivot_owned : ScalarArrayOwnership live secondPivot
  secondChild_owned : ScalarArrayOwnership live secondChild

namespace BoundaryState
variable {input : RetainedMSTSelectionInput G T root capacity live}
@[inline] def setFirst (state : BoundaryState input) (component : Fin G.n) (pivot child : ℕ) : Comp (BoundaryState input) :=by
  let first:=writeRetainedScalar state.firstPivot state.firstPivot_owned component pivot
  let edge:=writeRetainedScalar state.firstChild state.firstChild_owned component child
  exact {
    val:={state with
      firstPivot:=first.val
      firstChild:=edge.val
      firstPivot_owned:=writeRetainedScalar_owned state.firstPivot state.firstPivot_owned component pivot
      firstChild_owned:=writeRetainedScalar_owned state.firstChild state.firstChild_owned component child}
    trace:=first.trace++edge.trace }
@[inline] def setSecond (state : BoundaryState input) (component : Fin G.n) (pivot child : ℕ) : Comp (BoundaryState input) :=by
  let second:=writeRetainedScalar state.secondPivot state.secondPivot_owned component pivot
  let edge:=writeRetainedScalar state.secondChild state.secondChild_owned component child
  exact {
    val:={state with
      secondPivot:=second.val
      secondChild:=edge.val
      secondPivot_owned:=writeRetainedScalar_owned state.secondPivot state.secondPivot_owned component pivot
      secondChild_owned:=writeRetainedScalar_owned state.secondChild state.secondChild_owned component child}
    trace:=second.trace++edge.trace }
@[simp] theorem setFirst_cost (state : BoundaryState input) (component : Fin G.n) (pivot child : ℕ) :
    (state.setFirst component pivot child).cost=8 :=by
  unfold setFirst
  simp only [Comp.cost,List.length_append]
  change (writeRetainedScalar _ _ _ _).cost+(writeRetainedScalar _ _ _ _).cost=8
  rw [writeRetainedScalar_cost,writeRetainedScalar_cost]
@[simp] theorem setSecond_cost (state : BoundaryState input) (component : Fin G.n) (pivot child : ℕ) :
    (state.setSecond component pivot child).cost=8 :=by
  unfold setSecond
  simp only [Comp.cost,List.length_append]
  change (writeRetainedScalar _ _ _ _).cost+(writeRetainedScalar _ _ _ _).cost=8
  rw [writeRetainedScalar_cost,writeRetainedScalar_cost]
end BoundaryState

@[inline] def recordBoundary (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (component pivot child : Fin G.n) : Comp (BoundaryState input) :=
  Comp.bind (Comp.wordAdd pivot.val 1) fun pivotCode=>
  Comp.bind (Comp.wordAdd child.val 1) fun childCode=>
  Comp.bind (readRetainedScalar state.firstPivot state.firstPivot_owned component) fun first=>
  Comp.bind (Comp.wordZeroGuard first) fun empty=>
    if empty.val then state.setFirst component pivotCode childCode else
      Comp.bind (Comp.emit .wordCmp (decide (first=pivotCode))) fun same=>
      Comp.bind (Comp.branchValue same) fun duplicate=>
        if duplicate then Comp.pure state else state.setSecond component pivotCode childCode

 theorem recordBoundary_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (component pivot child : Fin G.n) :
    (recordBoundary input state component pivot child).cost≤18 :=by
  unfold recordBoundary
  simp only [Comp.bind_cost',Comp.wordAdd_cost,readRetainedScalar_cost,Comp.wordZeroGuard_cost]
  split
  · rw [BoundaryState.setFirst_cost];omega
  · simp only [Comp.bind_cost',Comp.emit_cost,Comp.branchValue_cost]
    split <;> simp only [Comp.pure_cost,BoundaryState.setSecond_cost] <;> omega

 theorem recordBoundary_components (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (component pivot child : Fin G.n) :
    (recordBoundary input state component pivot child).val.components=state.components :=by
  unfold recordBoundary
  simp only [Comp.bind_val',Comp.wordAdd_val]
  split
  · rfl
  · simp only [Comp.bind_val',Comp.branchValue_val]
    split <;> rfl

end SSSP.Local.RetainedOwnerResidual
