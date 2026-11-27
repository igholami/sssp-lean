import SSSP.Local.RetainedOwnerComponentCorridor

/-! Per-row accounting from the actual endpoint reads and combined walker. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem computeComponentCorridor_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (a b : BoundaryEndpoint G.n root) :
    (computeComponentCorridor input a b).cost≤36+44*(treePath T a.vertex b.vertex).edges :=by
  let edgeA:=(readOwnerParentCandidate input a.handle.child a.handle.nonroot).val
  let edgeB:=(readOwnerParentCandidate input b.handle.child b.handle.nonroot).val
  let seed:=(chooseCorridorCandidate edgeA edgeB).val
  let initial:=(Comp.realAdd edgeA.weight edgeB.weight).val
  have choose:=chooseCorridorCandidate_cost edgeA edgeB
  have walk:=walkCorridorTotals_cost_nodeWord input a.vertex b.vertex seed initial
  unfold computeComponentCorridor
  simp only [Comp.bind_cost',Comp.invoke_cost,readOwnerParentCandidate_cost,Comp.realAdd_cost,Comp.pure_cost,Comp.invoke_val]
  change (1+10)+((1+10)+((1+(chooseCorridorCandidate edgeA edgeB).cost)+
    (1+((1+(walkCorridorTotals input input.graph.nWord a.vertex b.vertex seed initial).cost)+0))))≤_
  omega

 theorem buildComponentCorridor_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state)
    (row : Fin G.n) :
    (buildComponentCorridor input state bounded pairs row).cost≤84+44*componentCorridorEdges input state bounded pairs row :=by
  have first:=firstComponentEndpoint_cost input state bounded pairs row
  have second:=secondComponentEndpoint_cost input state bounded pairs row
  unfold buildComponentCorridor
  simp only [Comp.bind_cost',Comp.branchValue_cost]
  cases firstEq : (firstComponentEndpoint input state bounded pairs row).val with
  | none=>
      simp only [Comp.branchValue_val,firstEq,Comp.pure_cost]
      unfold componentCorridorEdges
      rw [firstEq]
      omega
  | some a=>
      simp only [Comp.branchValue_val,firstEq,Comp.bind_cost',Comp.branchValue_cost]
      cases secondEq : (secondComponentEndpoint input state bounded pairs row).val with
      | none=>
          simp only [Comp.branchValue_val,secondEq,Comp.pure_cost]
          unfold componentCorridorEdges
          rw [firstEq,secondEq]
          omega
      | some b=>
          simp only [Comp.branchValue_val,secondEq,Comp.bind_cost',Comp.pure_cost]
          have compute:=computeComponentCorridor_cost input a b
          unfold componentCorridorEdges
          rw [firstEq,secondEq]
          change _≤84+44*(treePath T a.vertex b.vertex).edges
          omega

end SSSP.Local.RetainedOwnerResidual
