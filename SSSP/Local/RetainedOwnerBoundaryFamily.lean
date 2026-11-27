import SSSP.Local.RetainedOwnerBoundarySlots
import SSSP.Local.RetainedOwnerBoundaryEvent

/-! Global preservation for the paper's two-neighbor families. These are
semantic invariants; operation counts are proved separately from traces. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem recordBoundary_valid_all (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (family : Fin G.n→Finset (Fin G.n))
    (valid : ∀row,state.ValidSlots row (family row)) (component pivot child : Fin G.n)
    (member : pivot∈family component) :
    ∀row,(recordBoundary input state component pivot child).val.ValidSlots row (family row) :=by
  intro row
  by_cases same : component=row
  · subst row;exact recordBoundary_valid input state component pivot child _ (valid component) member
  · have unchanged:=recordBoundary_other input state component pivot child row same
    unfold BoundaryState.ValidSlots
    rw [unchanged.1,unchanged.2]
    exact valid row

 theorem recordBoundary_preserves_all (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (family : Fin G.n→Finset (Fin G.n))
    (card : ∀row,(family row).card≤2) (valid : ∀row,state.ValidSlots row (family row))
    (component pivot child : Fin G.n) (member : pivot∈family component) :
    ∀row r,state.HasPivot row r→(recordBoundary input state component pivot child).val.HasPivot row r :=by
  intro row r seen
  by_cases same : component=row
  · subst row;exact recordBoundary_covers input state component pivot child r _ (card component) (valid component) member (Or.inl seen)
  · have unchanged:=recordBoundary_other input state component pivot child row same
    unfold BoundaryState.HasPivot
    rw [unchanged.1,unchanged.2]
    exact seen

 theorem recordBoundary_contains_new (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (family : Fin G.n→Finset (Fin G.n))
    (card : ∀row,(family row).card≤2) (valid : ∀row,state.ValidSlots row (family row))
    (component pivot child : Fin G.n) (member : pivot∈family component) :
    (recordBoundary input state component pivot child).val.HasPivot component pivot :=
  recordBoundary_covers input state component pivot child pivot _ (card component) (valid component) member (Or.inr rfl)

end SSSP.Local.RetainedOwnerResidual
