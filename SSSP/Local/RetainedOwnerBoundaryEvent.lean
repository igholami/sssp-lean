import SSSP.Local.RetainedOwnerBoundaryPreservation
import SSSP.Local.RetainedOwnerComponentStepSemantics
import SSSP.Local.RetainedOwnerBoundaryRecords

/-! Mathematical event view of one executed parent-edge scan. The event
function is never evaluated by the implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def boundaryEvent (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (child : Fin G.n) : Option (Fin G.n×Fin G.n) :=
  match (rootedOfTree T root).parent child with
  | none=>none
  | some p=>
    if components.source.markedValue child then
      if components.source.markedValue p then none else some (components.labelValue p,child)
    else
      if components.source.markedValue p then some (components.labelValue child,p) else none

 theorem boundaryEdgeStep_val (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (child : Fin G.n) :
    (boundaryEdgeStep input state child).val=
      match boundaryEvent input state.components child with
      | none=>state
      | some (component,pivot)=>(recordBoundary input state component pivot child).val :=by
  cases parent : (rootedOfTree T root).parent child with
  | none=>
      simp [boundaryEdgeStep,boundaryEvent,Comp.bind_val',Comp.branchValue_val,readOwnerParent_val,parent]
  | some p=>
      cases childMarked : state.components.source.markedValue child <;>
        cases parentMarked : state.components.source.markedValue p <;>
        simp [boundaryEdgeStep,boundaryEvent,Comp.bind_val',Comp.branchValue_val,readOwnerParent_val,
          readRetainedScalar_val,parent,childMarked,parentMarked]

 theorem recordBoundary_other (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (component pivot child other : Fin G.n) (different : component≠other) :
    (recordBoundary input state component pivot child).val.firstValue other=state.firstValue other ∧
      (recordBoundary input state component pivot child).val.secondValue other=state.secondValue other :=by
  rw [recordBoundary_first,recordBoundary_second]
  simp only [different,↓reduceIte,ite_self,and_self]

end SSSP.Local.RetainedOwnerResidual
