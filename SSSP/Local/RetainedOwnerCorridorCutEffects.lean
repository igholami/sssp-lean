import SSSP.Local.RetainedOwnerCorridorCutRow

/-! Exact cell effects of a corridor cut. The old cut bit is preserved unless
this executed corridor names that child; cuts are never cleared. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem applyCorridorCut_at (cuts : RetainedScalarArray capacity Bool G.n)
    (owned : ScalarArrayOwnership live cuts) (row : Option (ComponentCorridor G)) (v : Fin G.n) :
    (applyCorridorCut cuts owned row).val.cuts.cells[v.val]'(by
      rw [(applyCorridorCut cuts owned row).val.cuts.size_eq];exact v.isLt)=
    match row with
    | none=>cuts.cells[v.val]'(by rw [cuts.size_eq];exact v.isLt)
    | some corridor=>if corridor.maximum.child=v then true else
        cuts.cells[v.val]'(by rw [cuts.size_eq];exact v.isLt) :=by
  cases row with
  | none=>rfl
  | some corridor=>
      unfold applyCorridorCut
      simp only [Comp.bind_val',Comp.branchValue_val,Comp.emit_val,decide_true]
      exact writeRetainedScalar_at cuts owned corridor.maximum.child v true

 theorem applyCorridorCut_preserves (cuts : RetainedScalarArray capacity Bool G.n)
    (owned : ScalarArrayOwnership live cuts) (row : Option (ComponentCorridor G)) (v : Fin G.n)
    (old : cuts.cells[v.val]'(by rw [cuts.size_eq];exact v.isLt)=true) :
    (applyCorridorCut cuts owned row).val.cuts.cells[v.val]'(by
      rw [(applyCorridorCut cuts owned row).val.cuts.size_eq];exact v.isLt)=true :=by
  rw [applyCorridorCut_at]
  cases row <;> simp only [old,ite_self]

 theorem applyCorridorCut_installs (cuts : RetainedScalarArray capacity Bool G.n)
    (owned : ScalarArrayOwnership live cuts) (corridor : ComponentCorridor G) :
    (applyCorridorCut cuts owned (some corridor)).val.cuts.cells[corridor.maximum.child.val]'(by
      rw [(applyCorridorCut cuts owned (some corridor)).val.cuts.size_eq];exact corridor.maximum.child.isLt)=true :=by
  rw [applyCorridorCut_at]
  simp only [↓reduceIte]

end SSSP.Local.RetainedOwnerResidual
