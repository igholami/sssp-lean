import SSSP.Local.RetainedOwnerComponentCorridor
import SSSP.Local.RetainedCorridorTotalsPathSpec
import SSSP.Local.RetainedCorridorCandidateCanonical

/-! Exact maximum and length returned by the executed component corridor.
The two boundary edges and the internal component path are mathematical
observers only; the implementation reads/walks their retained handles. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n}
  {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem computeComponentCorridor_spec (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (a b : BoundaryEndpoint G.n root) :
    let edgeA:=(readOwnerParentCandidate input a.handle.child a.handle.nonroot).val
    let edgeB:=(readOwnerParentCandidate input b.handle.child b.handle.nonroot).val
    let out:=(computeComponentCorridor input a b).val
    CorridorMaximum G.toMultigraph out.maximum.id
      (insert edgeA.id (insert edgeB.id (treePath T a.vertex b.vertex).edgeList.toFinset)) ∧
    out.length=edgeA.weight+edgeB.weight+D_T T a.vertex b.vertex :=by
  let edgeA:=(readOwnerParentCandidate input a.handle.child a.handle.nonroot).val
  let edgeB:=(readOwnerParentCandidate input b.handle.child b.handle.nonroot).val
  let seed:=(chooseCorridorCandidate edgeA edgeB).val
  let total:=edgeA.weight+edgeB.weight
  have spec:=walkCorridorTotals_spec_nodeWord input a.vertex b.vertex seed total
  have maximum : CorridorMaximum G.toMultigraph
      (walkCorridorTotals input input.graph.nWord a.vertex b.vertex seed total).val.best.id
      (insert edgeA.id (insert edgeB.id (treePath T a.vertex b.vertex).edgeList.toFinset)) :=by
    have chosen : seed.id=betterCorridorEdge G.toMultigraph edgeA.id edgeB.id:=chooseCorridorCandidate_id edgeA edgeB
    have proof:=spec.1
    rw [chosen] at proof
    exact corridorMaximum_merge edgeA.id edgeB.id _ _ proof
  simpa only [computeComponentCorridor,Comp.bind_val',Comp.invoke_val,Comp.realAdd_val,Comp.pure_val,
    edgeA,edgeB,seed,total] using And.intro maximum spec.2

end SSSP.Local.RetainedOwnerResidual
