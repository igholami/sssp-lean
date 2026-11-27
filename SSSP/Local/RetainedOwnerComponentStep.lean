import SSSP.Local.RetainedOwnerParentRead
import SSSP.Local.RetainedOwnerResidualStep

/-! One forward-order step labeling the components after deleting pivots.
A nonpivot inherits its parent's label unless that parent is itself a pivot.
Only actual retained scalar columns are read or written. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure ComponentState (input : RetainedMSTSelectionInput G T root capacity live) where
  source : State input
  labels : RetainedScalarArray capacity (Fin G.n) G.n
  labels_owned : ScalarArrayOwnership live labels

namespace ComponentState
variable {input : RetainedMSTSelectionInput G T root capacity live}
@[inline] def setLabel (state : ComponentState input) (v value : Fin G.n) : Comp (ComponentState input) :=by
  let written:=writeRetainedScalar state.labels state.labels_owned v value
  exact {
    val:={
      source:=state.source
      labels:=written.val
      labels_owned:=writeRetainedScalar_owned state.labels state.labels_owned v value}
    trace:=written.trace }
@[simp] theorem setLabel_cost (state : ComponentState input) (v value : Fin G.n) :
    (state.setLabel v value).cost=4 :=writeRetainedScalar_cost state.labels state.labels_owned v value
@[simp] theorem setLabel_source (state : ComponentState input) (v value : Fin G.n) :
    (state.setLabel v value).val.source=state.source :=rfl
end ComponentState

@[inline] def componentStep (input : RetainedMSTSelectionInput G T root capacity live)
    (state : ComponentState input) (v : Fin G.n) : Comp (ComponentState input) :=
  Comp.bind (readRetainedScalar state.source.marked state.source.marked_owned v) fun marked=>
  Comp.bind (Comp.branchValue marked) fun pivot=>
    if pivot then state.setLabel v v else
      Comp.bind (readOwnerParent input v) fun parent=>
      Comp.bind (Comp.branchValue parent) fun decoded=>
        match decoded with
        | none=>state.setLabel v v
        | some p=>
          Comp.bind (readRetainedScalar state.source.marked state.source.marked_owned p) fun markedParent=>
          Comp.bind (Comp.branchValue markedParent) fun parentPivot=>
            if parentPivot then state.setLabel v v else
              Comp.bind (readRetainedScalar state.labels state.labels_owned p) fun inherited=>
                state.setLabel v inherited

 theorem componentStep_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : ComponentState input) (v : Fin G.n) : (componentStep input state v).cost≤26 :=by
  have parentCost:=readOwnerParent_cost input v
  unfold componentStep
  simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.branchValue_cost]
  split
  · rw [ComponentState.setLabel_cost];omega
  · simp only [Comp.bind_cost',Comp.branchValue_cost]
    split
    · rw [ComponentState.setLabel_cost];omega
    · simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.branchValue_cost]
      split
      · rw [ComponentState.setLabel_cost];omega
      · simp only [Comp.bind_cost',readRetainedScalar_cost,ComponentState.setLabel_cost];omega

 theorem componentStep_source (input : RetainedMSTSelectionInput G T root capacity live)
    (state : ComponentState input) (v : Fin G.n) :
    (componentStep input state v).val.source=state.source :=by
  unfold componentStep
  simp only [Comp.bind_val',Comp.branchValue_val]
  split
  · exact ComponentState.setLabel_source _ _ _
  · simp only [Comp.bind_val',Comp.branchValue_val]
    split
    · exact ComponentState.setLabel_source _ _ _
    · simp only [Comp.bind_val',Comp.branchValue_val]
      split <;> simp only [Comp.bind_val',ComponentState.setLabel_source]

end SSSP.Local.RetainedOwnerResidual
