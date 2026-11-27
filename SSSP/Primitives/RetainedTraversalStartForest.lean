import SSSP.Primitives.RetainedTraversalComponentStart
import SSSP.Primitives.RetainedTraversalForestFacts

/-! Root insertion writes nil parent/edge codes and depth zero. The previously
written parent forest is preserved because an unseen root cannot already be
the parent of a discovered vertex. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}
variable (state : RetainedTraversalState G layout) (source : Fin G.n)
    (code : ℕ) (positive : 0 < code) (fits : code ≤ G.n) (unseen : state.ownerAt source=0)

 theorem startComponent_ownerAt (vertex : Fin G.n) :
    (state.startComponent source code positive fits unseen).val.ownerAt vertex=
      if source=vertex then code else state.ownerAt vertex :=by
  dsimp only [startComponent,ownerAt]
  simp only [enqueue_owner,writeRetainedScalar_at]

 theorem startComponent_parentAt (vertex : Fin G.n) :
    (state.startComponent source code positive fits unseen).val.parentAt vertex=
      if source=vertex then 0 else state.parentAt vertex :=by
  dsimp only [startComponent,parentAt]
  simp only [enqueue_parent,writeRetainedScalar_at,Comp.wordAdd_val,Nat.zero_add]

 theorem startComponent_edgeAt (vertex : Fin G.n) :
    (state.startComponent source code positive fits unseen).val.edgeAt vertex=
      if source=vertex then 0 else state.edgeAt vertex :=by
  dsimp only [startComponent,edgeAt]
  simp only [enqueue_edge,writeRetainedScalar_at,Comp.wordAdd_val,Nat.zero_add]

 theorem startComponent_depthAt (vertex : Fin G.n) :
    (state.startComponent source code positive fits unseen).val.depthAt vertex=
      if source=vertex then 0 else state.depthAt vertex :=by
  dsimp only [startComponent,depthAt]
  simp only [enqueue_depth,writeRetainedScalar_at,Comp.wordAdd_val,Nat.zero_add]

 theorem startComponent_forest (facts : state.ForestFacts) :
    (state.startComponent source code positive fits unseen).val.ForestFacts :=by
  have parentDifferent (vertex parent : Fin G.n) (linked : state.parentAt vertex=parent.val+1) : source≠parent :=by
    intro same
    have seen:=facts.parent_seen vertex parent linked
    apply seen
    simpa only [same] using unseen
  constructor
  · intro vertex
    rw [startComponent_parentAt,startComponent_edgeAt]
    by_cases same : source=vertex
    · simp only [same,↓reduceIte]
    · simpa only [same,↓reduceIte] using facts.codes_zero vertex
  · intro vertex empty
    rw [startComponent_ownerAt] at empty
    rw [startComponent_parentAt]
    by_cases same : source=vertex
    · simp only [same,↓reduceIte]
    · simp only [same,↓reduceIte] at empty ⊢
      exact facts.unseen_zero vertex empty
  · intro vertex parent linked
    rw [startComponent_parentAt] at linked
    by_cases same : source=vertex
    · simp only [same,↓reduceIte] at linked;omega
    · simp only [same,↓reduceIte] at linked
      rw [startComponent_ownerAt]
      simp only [parentDifferent vertex parent linked,↓reduceIte]
      exact facts.parent_seen vertex parent linked
  · intro vertex parent edge linked selected
    rw [startComponent_parentAt] at linked
    rw [startComponent_edgeAt] at selected
    by_cases same : source=vertex
    · simp only [same,↓reduceIte] at linked;omega
    · simp only [same,↓reduceIte] at linked selected
      exact facts.parent_edge vertex parent edge linked selected
  · intro vertex parent linked
    rw [startComponent_parentAt] at linked
    by_cases same : source=vertex
    · simp only [same,↓reduceIte] at linked;omega
    · simp only [same,↓reduceIte] at linked
      rw [startComponent_depthAt,startComponent_depthAt]
      simp only [same,parentDifferent vertex parent linked,↓reduceIte]
      exact facts.parent_depth vertex parent linked

 theorem startSingleSource_forest (state : RetainedTraversalState G layout) (source : Fin G.n)
    (unseen : state.ownerAt source=0) (facts : state.ForestFacts) :
    (state.startSingleSource source unseen).val.ForestFacts :=by
  let one:=Comp.wordAdd 0 1
  have positive : 0 < one.val :=by decide
  have fits : one.val ≤ G.n :=by have bound:=source.isLt;change 1 ≤ G.n;omega
  change (state.startComponent source one.val positive fits unseen).val.ForestFacts
  exact startComponent_forest state source one.val positive fits unseen facts
end SSSP.Primitives.RetainedTraversalState
