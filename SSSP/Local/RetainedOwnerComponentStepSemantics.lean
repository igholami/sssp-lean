import SSSP.Local.RetainedOwnerComponentStep
import SSSP.Local.RetainedOwnerResidualStepSemantics

/-! Erased recurrence certificate for the physical component-label update. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace ComponentState
variable {input : RetainedMSTSelectionInput G T root capacity live}
abbrev labelValue (state : ComponentState input) (v : Fin G.n) : Fin G.n :=
  state.labels.cells[v.val]'(by rw [state.labels.size_eq];exact v.isLt)

 theorem setLabel_value (state : ComponentState input) (v u value : Fin G.n) :
    (state.setLabel v value).val.labelValue u=if v=u then value else state.labelValue u :=
  writeRetainedScalar_at state.labels state.labels_owned v u value
end ComponentState

 theorem componentStep_value (input : RetainedMSTSelectionInput G T root capacity live)
    (state : ComponentState input) (v u : Fin G.n) :
    (componentStep input state v).val.labelValue u=
      if v=u then
        (if state.source.markedValue v then v else
          match (rootedOfTree T root).parent v with
          | none=>v
          | some p=>if state.source.markedValue p then v else state.labelValue p)
      else state.labelValue u :=by
  by_cases marked : state.source.markedValue v=true
  · simp [componentStep,Comp.bind_val',Comp.branchValue_val,readRetainedScalar_val,
      ComponentState.setLabel_value,marked]
  · cases parent : (rootedOfTree T root).parent v with
    | none=>
        simp [componentStep,Comp.bind_val',Comp.branchValue_val,readRetainedScalar_val,
          readOwnerParent_val,ComponentState.setLabel_value,marked,parent]
    | some p=>
        by_cases parentMarked : state.source.markedValue p=true <;>
          simp [componentStep,Comp.bind_val',Comp.branchValue_val,readRetainedScalar_val,
            readOwnerParent_val,ComponentState.setLabel_value,marked,parent,parentMarked]

end SSSP.Local.RetainedOwnerResidual
