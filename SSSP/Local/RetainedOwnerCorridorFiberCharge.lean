import SSSP.Local.RetainedOwnerBoundaryEndpointSemantics
import SSSP.Local.RetainedOwnerComponentCorridor
import SSSP.Local.OwnerComponentFiberCounts

/-! Paper corridor charging, instantiated on the endpoints actually read
from the retained boundary columns. No operation-count premise is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
  {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem firstComponentEndpoint_member (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (row : Fin G.n) (endpoint : BoundaryEndpoint G.n root)
    (found : (firstComponentEndpoint input state bounded pairs row).val=some endpoint) :
    state.components.source.markedValue endpoint.handle.pivot=true ∧
      state.components.source.markedValue endpoint.vertex=false ∧state.components.labelValue endpoint.vertex=row :=by
  exact readBoundaryEndpoint_member input state.components (firstBoundarySlot input state bounded pairs)
    (fun v=>(bounded v).1) (fun row pivot seen=>(pairs row pivot).1 seen) row endpoint found

 theorem secondComponentEndpoint_member (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (row : Fin G.n) (endpoint : BoundaryEndpoint G.n root)
    (found : (secondComponentEndpoint input state bounded pairs row).val=some endpoint) :
    state.components.source.markedValue endpoint.handle.pivot=true ∧
      state.components.source.markedValue endpoint.vertex=false ∧state.components.labelValue endpoint.vertex=row :=by
  exact readBoundaryEndpoint_member input state.components (secondBoundarySlot input state bounded pairs)
    (fun v=>(bounded v).2.2.1) (fun row pivot seen=>(pairs row pivot).2 seen) row endpoint found

 theorem componentCorridorEdges_le_fiber (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (anchors : ∀v,state.components.labelValue v=deletedComponentAnchor (rootedOfTree T root)
      state.components.source.markedValue v) (row : Fin G.n) :
    componentCorridorEdges input state bounded pairs row≤
      (Finset.univ.filter fun v=>state.components.labelValue v=row).card :=by
  unfold componentCorridorEdges
  cases first : (firstComponentEndpoint input state bounded pairs row).val with
  | none=>simp only [Nat.zero_le]
  | some a=>
      cases second : (secondComponentEndpoint input state bounded pairs row).val with
      | none=>simp only [Nat.zero_le]
      | some b=>
          have left:=firstComponentEndpoint_member input state bounded pairs row a first
          have right:=secondComponentEndpoint_member input state bounded pairs row b second
          exact Nat.le_of_lt (deletedComponent_path_fiber_bound T root state.components.source.markedValue
            state.components.labelValue anchors row a.vertex b.vertex left.2.2 right.2.2 left.2.1 right.2.1)

 theorem sum_componentCorridorEdges_le (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (anchors : ∀v,state.components.labelValue v=deletedComponentAnchor (rootedOfTree T root)
      state.components.source.markedValue v) :
    (∑row : Fin G.n,componentCorridorEdges input state bounded pairs row)≤G.n :=by
  calc
    _≤∑row : Fin G.n,(Finset.univ.filter fun v=>state.components.labelValue v=row).card :=
      Finset.sum_le_sum (fun row _=>componentCorridorEdges_le_fiber input state bounded pairs anchors row)
    _=G.n:=sum_component_fiber_cards state.components.labelValue

end SSSP.Local.RetainedOwnerResidual
