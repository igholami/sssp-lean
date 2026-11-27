import SSSP.Local.RetainedOwnerComponents
import SSSP.Local.RetainedOwnerComponentRunSemantics
import SSSP.Local.OwnerDeletedComponentAnchor

/-! The initialized retained component labels equal the mathematical anchors.
The mathematical target is used exclusively in this erased certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem buildComponentLabels_correct (input : RetainedMSTSelectionInput G T root capacity live)
    (source : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) (v : Fin G.n) :
    (buildComponentLabels input source space).val.state.labelValue v=
      deletedComponentAnchor (rootedOfTree T root) source.markedValue v :=by
  let column:=(buildComponentColumn input space).val
  let frame:=input.extend column.allocation
  let initial:=initialComponentState input source column
  let target:=deletedComponentAnchor (rootedOfTree T root) source.markedValue
  have same : column.nodeWord=frame.graph.nWord :=by
    change column.nodeWord=input.graph.nWord
    rw [column.nodeWord_eq,input.graph.nWord_eq]
  have marks : initial.source.markedValue=source.markedValue :=by funext u;rfl
  have recurrence : ComponentRecurrence frame initial.source target :=by
    unfold ComponentRecurrence
    change ∀u,target u=if initial.source.markedValue u then u else
      match (rootedOfTree T root).parent u with
      | none=>u
      | some p=>if initial.source.markedValue p then u else target p
    rw [marks]
    intro u
    cases parent : (rootedOfTree T root).parent u <;>
      simpa only [target,parent] using deletedComponentAnchor_recurrence (rootedOfTree T root) source.markedValue u
  have result:=scanComponents_complete_size frame column.nodeWord same initial target recurrence v
  change (scanComponents frame column.nodeWord 0 (by omega) initial).val.labelValue v=_
  exact result

end SSSP.Local.RetainedOwnerResidual
