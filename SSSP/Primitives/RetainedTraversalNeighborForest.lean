import SSSP.Primitives.RetainedTraversalNeighborValues

/-! The actual discovery stores extend the parent forest by one real input
edge. Strict depth and seen-parent facts prevent a new vertex from changing
any already established parent arc. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model
variable {capacity : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

 theorem enqueueNeighbor_forest (frame : RetainedTraversalRowFrame layout current params)
    (neighbor : Fin G.n) (edge : Fin G.m) (unseen : frame.state.ownerAt neighbor=0)
    (facts : frame.state.ForestFacts) (incident : G.EdgeStep current neighbor edge) :
    (frame.enqueueNeighbor neighbor edge unseen).val.state.ForestFacts :=by
  have sourceDifferent : neighbor≠current :=by
    intro same
    subst neighbor
    have equal : frame.state.ownerAt current=params.code :=frame.owner_eq
    rw [equal] at unseen
    exact (Nat.ne_of_gt params.code_positive) unseen
  have parentDifferent (vertex parent : Fin G.n)
      (linked : frame.state.parentAt vertex=parent.val+1) : neighbor≠parent :=by
    intro same
    have seen:=facts.parent_seen vertex parent linked
    apply seen
    simpa only [same] using unseen
  have parentCode : params.parentCode=current.val+1 :=params.parent_eq
  constructor
  · intro vertex
    rw [enqueueNeighbor_parentAt,enqueueNeighbor_edgeAt]
    by_cases same : neighbor=vertex
    · simp only [same,↓reduceIte,parentCode,Nat.add_one_ne_zero]
    · simpa only [same,↓reduceIte] using facts.codes_zero vertex
  · intro vertex empty
    rw [enqueueNeighbor_ownerAt] at empty
    rw [enqueueNeighbor_parentAt]
    by_cases same : neighbor=vertex
    · simp only [same,↓reduceIte] at empty
      exact False.elim ((Nat.ne_of_gt params.code_positive) empty)
    · simp only [same,↓reduceIte] at empty ⊢
      exact facts.unseen_zero vertex empty
  · intro vertex parent linked
    rw [enqueueNeighbor_parentAt] at linked
    rw [enqueueNeighbor_ownerAt]
    by_cases same : neighbor=vertex
    · simp only [same,↓reduceIte,parentCode] at linked
      have equal : parent=current :=Fin.ext (by omega)
      subst parent
      simp only [sourceDifferent,↓reduceIte]
      have equal : frame.state.ownerAt current=params.code :=frame.owner_eq
      rw [equal]
      exact Nat.ne_of_gt params.code_positive
    · simp only [same,↓reduceIte] at linked
      simp only [parentDifferent vertex parent linked,↓reduceIte]
      exact facts.parent_seen vertex parent linked
  · intro vertex parent selected linked selectedEq
    rw [enqueueNeighbor_parentAt] at linked
    rw [enqueueNeighbor_edgeAt] at selectedEq
    by_cases same : neighbor=vertex
    · simp only [same,↓reduceIte,parentCode] at linked
      simp only [same,↓reduceIte] at selectedEq
      have equalParent : parent=current :=Fin.ext (by omega)
      have equalEdge : selected=edge :=Fin.ext (by omega)
      subst parent selected vertex
      exact incident
    · simp only [same,↓reduceIte] at linked selectedEq
      exact facts.parent_edge vertex parent selected linked selectedEq
  · intro vertex parent linked
    rw [enqueueNeighbor_parentAt] at linked
    rw [enqueueNeighbor_depthAt,enqueueNeighbor_depthAt]
    by_cases same : neighbor=vertex
    · simp only [same,↓reduceIte,parentCode] at linked
      have equalParent : parent=current :=Fin.ext (by omega)
      subst parent vertex
      simp only [sourceDifferent,↓reduceIte]
      have equal : frame.state.depthAt current+1=params.depthWord :=frame.depth_eq
      omega
    · simp only [same,↓reduceIte] at linked
      simp only [same,parentDifferent vertex parent linked,↓reduceIte]
      exact facts.parent_depth vertex parent linked
end SSSP.Primitives.RetainedTraversalRowFrame
