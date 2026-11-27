import SSSP.Local.RetainedOwnerBoundaryInitialization
import SSSP.Local.RetainedOwnerBoundaryStepSemantics

/-! Actual allocated boundary slots are initially empty and word bounded. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem initialBoundary_first (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (columns : BoundaryColumns input) (v : Fin G.n) :
    (initialBoundaryState input components columns).firstValue v=0 :=by
  simp only [BoundaryState.firstValue,initialBoundaryState,RetainedScalarArray.castLength_cells]
  rw [←columns.zeroWord_eq]
  exact columns.first_zero ⟨v.val,by rw [columns.nodeWord_eq];exact v.isLt⟩
 theorem initialBoundary_firstEdge (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (columns : BoundaryColumns input) (v : Fin G.n) :
    (initialBoundaryState input components columns).firstEdge v=0 :=by
  simp only [BoundaryState.firstEdge,initialBoundaryState,RetainedScalarArray.castLength_cells]
  rw [←columns.zeroWord_eq]
  exact columns.second_zero ⟨v.val,by rw [columns.nodeWord_eq];exact v.isLt⟩
 theorem initialBoundary_second (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (columns : BoundaryColumns input) (v : Fin G.n) :
    (initialBoundaryState input components columns).secondValue v=0 :=by
  simp only [BoundaryState.secondValue,initialBoundaryState,RetainedScalarArray.castLength_cells]
  rw [←columns.zeroWord_eq]
  exact columns.third_zero ⟨v.val,by rw [columns.nodeWord_eq];exact v.isLt⟩
 theorem initialBoundary_secondEdge (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (columns : BoundaryColumns input) (v : Fin G.n) :
    (initialBoundaryState input components columns).secondEdge v=0 :=by
  simp only [BoundaryState.secondEdge,initialBoundaryState,RetainedScalarArray.castLength_cells]
  rw [←columns.zeroWord_eq]
  exact columns.fourth_zero ⟨v.val,by rw [columns.nodeWord_eq];exact v.isLt⟩

 theorem initialBoundary_bounded (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (columns : BoundaryColumns input) :
    (initialBoundaryState input components columns).Bounded :=by
  intro v
  rw [initialBoundary_first,initialBoundary_firstEdge,initialBoundary_second,initialBoundary_secondEdge]
  exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

end SSSP.Local.RetainedOwnerResidual
