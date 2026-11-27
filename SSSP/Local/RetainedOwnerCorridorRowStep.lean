import SSSP.Local.RetainedOwnerCutInitialization
import SSSP.Local.RetainedOwnerCorridorCutRow
import SSSP.Local.RetainedOwnerComponentCorridorCost
import SSSP.Local.RetainedOwnerAdjacentCorridor

/-! One actual owner-corridor scan row. The two optional records remain
fixed-register views for immediate SoA output; cut flags persist by indexed
writes at the maximum's retained child handle. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
  {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure OwnerCorridorRow (input : RetainedMSTSelectionInput G T root capacity live) where
  state : OwnerCutState input
  component : Option (ComponentCorridor G)
  adjacent : Option (ComponentCorridor G)

@[inline] noncomputable def ownerCorridorRowStep (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input) (row : Fin G.n) : Comp (OwnerCorridorRow input) :=
  Comp.bind (Comp.invoke fun _=>buildComponentCorridor input state.boundaries
    state.boundaryBounds state.boundaryPairs row) fun component=>
  Comp.bind (Comp.invoke fun _=>buildAdjacentCorridor input state.boundaries.components.source.marked
    state.boundaries.components.source.marked_owned row) fun adjacent=>
  Comp.bind (Comp.invoke fun _=>applyCorridorCut state.cuts state.owned component) fun first=>
  Comp.bind (Comp.invoke fun _=>applyCorridorCut first.cuts first.owned adjacent) fun second=>
    Comp.pure {
      state:={state with cuts:=second.cuts,owned:=second.owned}
      component:=first.corridor
      adjacent:=second.corridor }

 theorem ownerCorridorRowStep_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input) (row : Fin G.n) :
    (ownerCorridorRowStep input state row).cost≤129+44*
      componentCorridorEdges input state.boundaries state.boundaryBounds state.boundaryPairs row :=by
  have component:=buildComponentCorridor_cost input state.boundaries state.boundaryBounds state.boundaryPairs row
  have adjacent:=buildAdjacentCorridor_cost input state.boundaries.components.source.marked
    state.boundaries.components.source.marked_owned row
  unfold ownerCorridorRowStep
  simp only [Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,Comp.pure_cost]
  have first:=applyCorridorCut_cost state.cuts state.owned
    (buildComponentCorridor input state.boundaries state.boundaryBounds state.boundaryPairs row).val
  let firstOut:=(applyCorridorCut state.cuts state.owned
    (buildComponentCorridor input state.boundaries state.boundaryBounds state.boundaryPairs row).val).val
  have second:=applyCorridorCut_cost firstOut.cuts firstOut.owned
    (buildAdjacentCorridor input state.boundaries.components.source.marked
      state.boundaries.components.source.marked_owned row).val
  change _≤129+44*componentCorridorEdges input state.boundaries state.boundaryBounds state.boundaryPairs row
  change (applyCorridorCut firstOut.cuts firstOut.owned _).cost≤6 at second
  dsimp only [firstOut] at second
  omega

 theorem ownerCorridorRowStep_boundaries (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input) (row : Fin G.n) :
    (ownerCorridorRowStep input state row).val.state.boundaries=state.boundaries :=rfl

end SSSP.Local.RetainedOwnerResidual
