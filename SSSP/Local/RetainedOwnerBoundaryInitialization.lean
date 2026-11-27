import SSSP.Local.RetainedOwnerBoundaryColumns
import SSSP.Local.RetainedOwnerComponentExtension

/-! Consume four actual boundary allocations and retain only their current
columns plus the extended input/component frame. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def BoundaryColumns.frame {input : RetainedMSTSelectionInput G T root capacity live}
    (columns : BoundaryColumns input) :=
  (((input.extend columns.first).extend columns.second).extend columns.third).extend columns.fourth

@[inline] def initialBoundaryState (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (columns : BoundaryColumns input) : BoundaryState columns.frame := {
  components:=(((components.extend columns.first).extend columns.second).extend columns.third).extend columns.fourth
  firstPivot:=columns.first.table.castLength columns.nodeWord_eq
  firstChild:=columns.second.table.castLength columns.nodeWord_eq
  secondPivot:=columns.third.table.castLength columns.nodeWord_eq
  secondChild:=columns.fourth.table.castLength columns.nodeWord_eq
  firstPivot_owned:=RetainedScalarArray.castLength_owned _ _
    (columns.fourth.preserveOwnership _ (columns.third.preserveOwnership _
      (columns.second.preserveOwnership _ columns.first.owned)))
  firstChild_owned:=RetainedScalarArray.castLength_owned _ _
    (columns.fourth.preserveOwnership _ (columns.third.preserveOwnership _ columns.second.owned))
  secondPivot_owned:=RetainedScalarArray.castLength_owned _ _
    (columns.fourth.preserveOwnership _ columns.third.owned)
  secondChild_owned:=RetainedScalarArray.castLength_owned _ _ columns.fourth.owned }

structure BoundaryOutput (input : RetainedMSTSelectionInput G T root capacity live) (columns : BoundaryColumns input) where
  frame : RetainedMSTSelectionInput G T root capacity
    (columns.fourth.table.span::columns.third.table.span::columns.second.table.span::columns.first.table.span::live)
  state : BoundaryState frame
  frame_eq : frame=columns.frame

noncomputable def buildBoundaryState (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (space : input.graph.arena.cursor+12+4*input.graph.nWord≤capacity) :
    Comp (BoundaryOutput input (reserveBoundaryColumns input space).val) :=by
  let columns:=Comp.invoke fun _=>reserveBoundaryColumns input space
  exact {val:=⟨columns.val.frame,initialBoundaryState input components columns.val,rfl⟩,trace:=columns.trace}

 theorem buildBoundaryState_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (space : input.graph.arena.cursor+12+4*input.graph.nWord≤capacity) :
    (buildBoundaryState input components space).cost=32*input.graph.nWord+67 :=by
  change (Comp.invoke fun _=>reserveBoundaryColumns input space).cost=_
  rw [Comp.invoke_cost,reserveBoundaryColumns_cost]
  omega

end SSSP.Local.RetainedOwnerResidual
