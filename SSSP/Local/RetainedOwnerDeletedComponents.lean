import SSSP.Local.RetainedOwnerComponentsCorrectness
import SSSP.Local.OwnerDeletedComponentConnectivity

/-! Paper pivot-deleted components coincide with the actual retained label
fibers. This discharges the paper's two-boundary-pivot argument for the
forthcoming physical corridor pass. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n} {capacity : ℕ}
  {live : List (ScalarSpan capacity)}

 theorem buildComponentLabels_same_iff (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (source : State input) (b : ℕ) (marks : ∀v,source.markedValue v=true ↔v∈pivotSetA G T b)
    (space : input.graph.arena.cursor+3+input.graph.nWord≤capacity)
    (u v : Fin G.n) (hu : u∉pivotSetA G T b) (hv : v∉pivotSetA G T b) :
    (buildComponentLabels input source space).val.state.labelValue u=
        (buildComponentLabels input source space).val.state.labelValue v ↔
      SamePivotDeletedComp G T (pivotSetA G T b) u v :=by
  have absent (z : Fin G.n) : source.markedValue z=false ↔z∉pivotSetA G T b :=by
    constructor
    · intro zero member
      have positive:=(marks z).mpr member
      rw [zero] at positive
      contradiction
    · intro missing
      cases value : source.markedValue z with
      | false=>rfl
      | true=>exact False.elim (missing ((marks z).mp value))
  rw [buildComponentLabels_correct,buildComponentLabels_correct,
    deletedComponentAnchor_eq_iff_path T root source.markedValue u v ((absent u).mpr hu) ((absent v).mpr hv)]
  constructor
  · intro path z member
    exact (absent z).mp (path z member)
  · intro path z member
    exact (absent z).mpr (path z member)

end SSSP.Local.RetainedOwnerResidual
