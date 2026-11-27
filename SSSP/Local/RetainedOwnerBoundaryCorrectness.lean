import SSSP.Local.RetainedOwnerBoundaryNeighborhoods
import SSSP.Local.RetainedOwnerBoundaryInitialSemantics
import SSSP.Local.RetainedOwnerBoundaryRunFamily
import SSSP.Local.RetainedOwnerBoundaryPaper

/-! Concrete paper correctness of the executed boundary-neighborhood pass.
All semantic premises are established by the earlier pivot/component stages;
there is no operation-count premise. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
attribute [local irreducible] reserveBoundaryColumns BoundaryState.ValidSlots BoundaryState.HasPivot
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n} {capacity : ℕ}
  {live : List (ScalarSpan capacity)}

 theorem buildBoundaryNeighborhoods_correct
    (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (components : ComponentState input) (b : ℕ)
    (marks : ∀v,components.source.markedValue v=true ↔v∈pivotSetA G T b)
    (anchors : ∀v,components.labelValue v=deletedComponentAnchor (rootedOfTree T root) components.source.markedValue v)
    (space : input.graph.arena.cursor+12+4*input.graph.nWord≤capacity) :
    (∀row,(buildBoundaryNeighborhoods input components space).val.state.ValidSlots row
      (compPivotNeighbors G T (pivotSetA G T b) row)) ∧
    (∀child c p,boundaryEvent input components child=some (c,p)→
      (buildBoundaryNeighborhoods input components space).val.state.HasPivot c p) :=by
  let columns:=(reserveBoundaryColumns input space).val
  let frame:=columns.frame
  let initial:=initialBoundaryState input components columns
  let family:=compPivotNeighbors G T (pivotSetA G T b)
  have card : ∀row,(family row).card≤2:=paperBoundary_card b
  have markEq : initial.components.source.markedValue=components.source.markedValue:=by funext v;rfl
  have labelEq : initial.components.labelValue=components.labelValue:=by funext v;rfl
  have marksNew : ∀v,initial.components.source.markedValue v=true ↔v∈pivotSetA G T b :=by rw [markEq];exact marks
  have anchorsNew : ∀v,initial.components.labelValue v=
      deletedComponentAnchor (rootedOfTree T root) initial.components.source.markedValue v :=by
    rw [labelEq,markEq]
    exact anchors
  have valid : ∀row,initial.ValidSlots row (family row) :=by
    intro row
    unfold BoundaryState.ValidSlots
    left
    exact ⟨initialBoundary_first input components columns row,initialBoundary_second input components columns row⟩
  have members : ∀child c p,boundaryEvent frame initial.components child=some (c,p)→p∈family c:=
    boundaryEvent_paper_member frame initial.components b marksNew anchorsNew
  have result:=scanBoundaries_family frame frame.graph.nWord (le_refl _) initial family card valid members
  have events : ∀child,boundaryEvent frame initial.components child=boundaryEvent input components child :=by
    intro child
    unfold boundaryEvent
    rw [markEq,labelEq]
  change (∀row,(scanBoundaries frame frame.graph.nWord (le_refl _) initial).val.ValidSlots row (family row)) ∧_
  refine ⟨result.1,?_⟩
  intro child c p event
  apply result.2.2 child (by rw [frame.graph.nWord_eq];exact child.isLt) c p
  rw [events]
  exact event

end SSSP.Local.RetainedOwnerResidual
