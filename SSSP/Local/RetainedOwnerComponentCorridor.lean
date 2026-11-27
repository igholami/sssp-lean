import SSSP.Local.RetainedOwnerBoundaryEndpoint
import SSSP.Local.RetainedCorridorTotalsPathCost

/-! Actual corridor row for one computed nonpivot component. The Option is
an administrative sum view of the existing tested slot flags and is consumed
immediately by the caller. The row is a fixed-register bundle; persistent
row collections must store its fields in separate scalar columns. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure ComponentCorridor (G : Multigraph) where
  source : Fin G.n
  target : Fin G.n
  maximum : CorridorCandidate G
  length : ℝ

@[inline] def firstComponentEndpoint (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (row : Fin G.n) : Comp (Option (BoundaryEndpoint G.n root)) :=
  readBoundaryEndpoint input (firstBoundarySlot input state bounded pairs) (fun v=>(bounded v).1)
    state.components.source.marked state.components.source.marked_owned row

@[inline] def secondComponentEndpoint (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (row : Fin G.n) : Comp (Option (BoundaryEndpoint G.n root)) :=
  readBoundaryEndpoint input (secondBoundarySlot input state bounded pairs) (fun v=>(bounded v).2.2.1)
    state.components.source.marked state.components.source.marked_owned row

 theorem firstComponentEndpoint_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (row : Fin G.n) : (firstComponentEndpoint input state bounded pairs row).cost≤23 :=
  readBoundaryEndpoint_cost _ _ _ _ _ _
 theorem secondComponentEndpoint_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (row : Fin G.n) : (secondComponentEndpoint input state bounded pairs row).cost≤23 :=
  readBoundaryEndpoint_cost _ _ _ _ _ _

@[inline] noncomputable def computeComponentCorridor
    (input : RetainedMSTSelectionInput G T root capacity live) (a b : BoundaryEndpoint G.n root) :
    Comp (ComponentCorridor G) :=
  Comp.bind (Comp.invoke fun _=>readOwnerParentCandidate input a.handle.child a.handle.nonroot) fun edgeA=>
  Comp.bind (Comp.invoke fun _=>readOwnerParentCandidate input b.handle.child b.handle.nonroot) fun edgeB=>
  Comp.bind (Comp.invoke fun _=>chooseCorridorCandidate edgeA edgeB) fun seed=>
  Comp.bind (Comp.realAdd edgeA.weight edgeB.weight) fun initialLength=>
  Comp.bind (Comp.invoke fun _=>walkCorridorTotals input input.graph.nWord a.vertex b.vertex seed initialLength) fun totals=>
    Comp.pure ⟨a.handle.pivot,b.handle.pivot,totals.best,totals.length⟩

noncomputable def buildComponentCorridor (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (row : Fin G.n) : Comp (Option (ComponentCorridor G)) :=
  Comp.bind (firstComponentEndpoint input state bounded pairs row) fun first=>
  Comp.bind (Comp.branchValue first) fun firstPresent=>
    match firstPresent with
    | none=>Comp.pure none
    | some a=>
      Comp.bind (secondComponentEndpoint input state bounded pairs row) fun second=>
      Comp.bind (Comp.branchValue second) fun secondPresent=>
        match secondPresent with
        | none=>Comp.pure none
        | some b=>
          Comp.bind (computeComponentCorridor input a b) fun corridor=>Comp.pure (some corridor)

/-- Erased mathematical path length used only by cost analysis. -/
noncomputable def componentCorridorEdges (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (row : Fin G.n) : ℕ :=
  match (firstComponentEndpoint input state bounded pairs row).val,
      (secondComponentEndpoint input state bounded pairs row).val with
  | some a,some b=>(treePath T a.vertex b.vertex).edges
  | _,_=>0

end SSSP.Local.RetainedOwnerResidual
