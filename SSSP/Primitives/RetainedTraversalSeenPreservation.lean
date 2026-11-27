import SSSP.Primitives.RetainedTraversalForestPreservation

/-! Existing discoveries keep their actual owner, parent, edge and depth cells.
The old state occurs only in propositions; runtime frames retain current arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

structure SameAt (before after : RetainedTraversalState G layout) (vertex : Fin G.n) : Prop where
  owner_eq : after.ownerAt vertex=before.ownerAt vertex
  parent_eq : after.parentAt vertex=before.parentAt vertex
  edge_eq : after.edgeAt vertex=before.edgeAt vertex
  depth_eq : after.depthAt vertex=before.depthAt vertex

 theorem sameAt_refl (state : RetainedTraversalState G layout) (vertex : Fin G.n) : state.SameAt state vertex :=
  ⟨rfl,rfl,rfl,rfl⟩

 theorem SameAt.trans {before middle after : RetainedTraversalState G layout} {vertex : Fin G.n}
    (first : before.SameAt middle vertex) (second : middle.SameAt after vertex) : before.SameAt after vertex :=
  ⟨second.owner_eq.trans first.owner_eq,second.parent_eq.trans first.parent_eq,
    second.edge_eq.trans first.edge_eq,second.depth_eq.trans first.depth_eq⟩

 theorem SameAt.seen {before after : RetainedTraversalState G layout} {vertex : Fin G.n}
    (same : before.SameAt after vertex) (seen : before.ownerAt vertex≠0) : after.ownerAt vertex≠0 :=by
  rw [same.owner_eq];exact seen

 theorem dequeue_sameAt (state : RetainedTraversalState G layout)
    (active : state.headWord < state.queue.written) (vertex : Fin G.n) :
    state.SameAt (state.dequeue active).val.2 vertex :=⟨rfl,rfl,rfl,rfl⟩
end SSSP.Primitives.RetainedTraversalState

namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model RetainedTraversalState
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

 theorem enqueueNeighbor_sameAt (frame : RetainedTraversalRowFrame layout current params)
    (neighbor : Fin G.n) (edge : Fin G.m) (unseen : frame.state.ownerAt neighbor=0)
    (vertex : Fin G.n) (seen : frame.state.ownerAt vertex≠0) :
    frame.state.SameAt (frame.enqueueNeighbor neighbor edge unseen).val.state vertex :=by
  have different : neighbor≠vertex :=by intro same;subst vertex;exact seen unseen
  constructor
  · rw [enqueueNeighbor_ownerAt];simp only [different,↓reduceIte]
  · rw [enqueueNeighbor_parentAt];simp only [different,↓reduceIte]
  · rw [enqueueNeighbor_edgeAt];simp only [different,↓reduceIte]
  · rw [enqueueNeighbor_depthAt];simp only [different,↓reduceIte]

 theorem visitIncidence_sameAt (input : ReadonlyGraphInput capacity G layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (handle : Fin handles) (frame : RetainedTraversalRowFrame layout current params)
    (vertex : Fin G.n) (seen : frame.state.ownerAt vertex≠0) :
    frame.state.SameAt (visitIncidence input count_eq eligible handle frame).val.state vertex :=by
  rw [visitIncidence_val]
  dsimp only
  split_ifs
  · exact enqueueNeighbor_sameAt frame _ _ _ vertex seen
  all_goals exact sameAt_refl _ _

 theorem walkRow_sameAt (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ handles) (frame : RetainedTraversalRowFrame layout current params)
    (vertex : Fin G.n) (seen : frame.state.ownerAt vertex≠0) :
    frame.state.SameAt (walkRow input buckets count_eq eligible position bounded frame).val.state vertex :=by
  apply walkRow_preserves input buckets count_eq eligible
    (fun next=>frame.state.SameAt next.state vertex) _ position bounded frame (sameAt_refl _ _)
  intro handle next same
  exact same.trans (visitIncidence_sameAt input count_eq eligible handle next vertex (same.seen seen))
end SSSP.Primitives.RetainedTraversalRowFrame
