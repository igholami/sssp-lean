import SSSP.Local.RetainedOwnerSubtreeCountCorrectness

/-! The count result is self-consistent with its own preserved mark column. -/
set_option autoImplicit false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem buildSubtreeCounts_self (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : State input) (v : Fin G.n) :
    (buildSubtreeCounts input initial).val.pendingValue v=
      markedSubtreeCount (rootedOfTree T root) (buildSubtreeCounts input initial).val.markedValue v :=by
  have spec:=buildSubtreeCounts_correct input initial
  have same : (buildSubtreeCounts input initial).val.markedValue=initial.markedValue:=funext spec.1
  rw [same]
  exact spec.2 v

end SSSP.Local.RetainedOwnerResidual
