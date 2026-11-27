import SSSP.Local.RetainedOwnerBoundaryInitialization
import SSSP.Local.RetainedOwnerBoundaryScan

/-! Complete same-arena boundary-neighborhood pass. It scans each retained
parent edge exactly once, using the already computed component-label cells. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def buildBoundaryNeighborhoods (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (space : input.graph.arena.cursor+12+4*input.graph.nWord≤capacity) :
    Comp (BoundaryOutput input (reserveBoundaryColumns input space).val) :=by
  let initial:=Comp.invoke fun _=>buildBoundaryState input components space
  let scanned:=Comp.invoke fun _=>scanBoundaries initial.val.frame initial.val.frame.graph.nWord (le_refl _) initial.val.state
  exact {
    val:={frame:=initial.val.frame,state:=scanned.val,frame_eq:=initial.val.frame_eq}
    trace:=initial.trace++scanned.trace }

 theorem buildBoundaryNeighborhoods_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (space : input.graph.arena.cursor+12+4*input.graph.nWord≤capacity) :
    (buildBoundaryNeighborhoods input components space).cost≤77*input.graph.nWord+71 :=by
  let initial:=(buildBoundaryState input components space).val
  have scanned:=scanBoundaries_cost initial.frame initial.frame.graph.nWord (le_refl _) initial.state
  have size : initial.frame.graph.nWord=input.graph.nWord:=rfl
  conv at scanned=>rhs;rw [size]
  unfold buildBoundaryNeighborhoods
  simp only [Comp.cost,List.length_append]
  change (Comp.invoke fun _=>buildBoundaryState input components space).cost+
    (Comp.invoke fun _=>scanBoundaries initial.frame initial.frame.graph.nWord (le_refl _) initial.state).cost≤_
  rw [Comp.invoke_cost,buildBoundaryState_cost,Comp.invoke_cost]
  omega

end SSSP.Local.RetainedOwnerResidual
