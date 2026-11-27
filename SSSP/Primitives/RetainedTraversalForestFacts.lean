import SSSP.Primitives.RetainedTraversalState

/-! Mathematical forest invariant for the actual parent/edge/depth columns.
These functions are specification views, never producers used by the charged
algorithm. Runtime discovery uses only scalar reads, writes and word registers. -/
set_option autoImplicit false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

abbrev ownerAt (state : RetainedTraversalState G layout) (vertex : Fin G.n) : ℕ :=
  state.owner.cells[vertex.val]'(by rw [state.owner.size_eq];exact vertex.isLt)
abbrev parentAt (state : RetainedTraversalState G layout) (vertex : Fin G.n) : ℕ :=
  state.parent.cells[vertex.val]'(by rw [state.parent.size_eq];exact vertex.isLt)
abbrev edgeAt (state : RetainedTraversalState G layout) (vertex : Fin G.n) : ℕ :=
  state.edge.cells[vertex.val]'(by rw [state.edge.size_eq];exact vertex.isLt)
abbrev depthAt (state : RetainedTraversalState G layout) (vertex : Fin G.n) : ℕ :=
  state.depth.cells[vertex.val]'(by rw [state.depth.size_eq];exact vertex.isLt)

structure ForestFacts (state : RetainedTraversalState G layout) : Prop where
  codes_zero : ∀vertex,state.parentAt vertex=0 ↔ state.edgeAt vertex=0
  unseen_zero : ∀vertex,state.ownerAt vertex=0→state.parentAt vertex=0
  parent_seen : ∀vertex parent : Fin G.n,state.parentAt vertex=parent.val+1→state.ownerAt parent≠0
  parent_edge : ∀(vertex parent : Fin G.n)(edge : Fin G.m),
    state.parentAt vertex=parent.val+1→state.edgeAt vertex=edge.val+1→G.EdgeStep parent vertex edge
  parent_depth : ∀vertex parent : Fin G.n,state.parentAt vertex=parent.val+1→
    state.depthAt parent<state.depthAt vertex

 theorem ForestFacts.child_seen {state : RetainedTraversalState G layout}
    (facts : state.ForestFacts) (vertex parent : Fin G.n)
    (linked : state.parentAt vertex=parent.val+1) : state.ownerAt vertex≠0 :=by
  intro unseen
  have zero:=facts.unseen_zero vertex unseen
  omega

 theorem ForestFacts.parent_distinct {state : RetainedTraversalState G layout}
    (facts : state.ForestFacts) (vertex parent : Fin G.n)
    (linked : state.parentAt vertex=parent.val+1) : parent≠vertex :=by
  intro same
  have step:=facts.parent_depth vertex parent linked
  simpa only [same,lt_self_iff_false] using step

 theorem forestFacts_of_zero (state : RetainedTraversalState G layout)
    (parentZero : ∀vertex,state.parentAt vertex=0) (edgeZero : ∀vertex,state.edgeAt vertex=0) :
    state.ForestFacts :=by
  constructor
  · intro vertex;rw [parentZero,edgeZero]
  · intro vertex _;exact parentZero vertex
  · intro vertex parent linked;have zero:=parentZero vertex;omega
  · intro vertex parent edge linked _;have zero:=parentZero vertex;omega
  · intro vertex parent linked;have zero:=parentZero vertex;omega
end SSSP.Primitives.RetainedTraversalState
