import SSSP.Primitives.RetainedTraversalRowFrame
import SSSP.Primitives.RetainedTraversalForestFacts

/-! Exact observations of all discovery writes. These lemmas expose the actual
new arrays and are erased from execution. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}
    (frame : RetainedTraversalRowFrame layout current params) (neighbor : Fin G.n) (edge : Fin G.m)
    (unseen : frame.state.ownerAt neighbor=0) (vertex : Fin G.n)

 theorem enqueueNeighbor_ownerAt :
    (frame.enqueueNeighbor neighbor edge unseen).val.state.ownerAt vertex=
      if neighbor=vertex then params.code else frame.state.ownerAt vertex :=by
  dsimp only [enqueueNeighbor,RetainedTraversalState.ownerAt]
  simp only [RetainedTraversalState.enqueue_owner,writeRetainedScalar_at]

 theorem enqueueNeighbor_parentAt :
    (frame.enqueueNeighbor neighbor edge unseen).val.state.parentAt vertex=
      if neighbor=vertex then params.parentCode else frame.state.parentAt vertex :=by
  dsimp only [enqueueNeighbor,RetainedTraversalState.parentAt]
  simp only [RetainedTraversalState.enqueue_parent,writeRetainedScalar_at]

 theorem enqueueNeighbor_edgeAt :
    (frame.enqueueNeighbor neighbor edge unseen).val.state.edgeAt vertex=
      if neighbor=vertex then edge.val+1 else frame.state.edgeAt vertex :=by
  dsimp only [enqueueNeighbor,RetainedTraversalState.edgeAt]
  simp only [RetainedTraversalState.enqueue_edge,writeRetainedScalar_at,Comp.wordAdd_val]

 theorem enqueueNeighbor_depthAt :
    (frame.enqueueNeighbor neighbor edge unseen).val.state.depthAt vertex=
      if neighbor=vertex then params.depthWord else frame.state.depthAt vertex :=by
  dsimp only [enqueueNeighbor,RetainedTraversalState.depthAt]
  simp only [RetainedTraversalState.enqueue_depth,writeRetainedScalar_at]
end SSSP.Primitives.RetainedTraversalRowFrame
