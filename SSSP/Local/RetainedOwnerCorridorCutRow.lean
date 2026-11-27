import SSSP.Local.RetainedOwnerComponentCorridor

/-! Persist an executed corridor's cut child in an n-cell bit column. The
returned row remains a fixed-register sum view for immediate SoA appending. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure CorridorCutUpdate (G : Multigraph) (capacity : ℕ) (live : List (ScalarSpan capacity)) where
  cuts : RetainedScalarArray capacity Bool G.n
  owned : ScalarArrayOwnership live cuts
  corridor : Option (ComponentCorridor G)

@[inline] def applyCorridorCut (cuts : RetainedScalarArray capacity Bool G.n)
    (owned : ScalarArrayOwnership live cuts) (row : Option (ComponentCorridor G)) :
    Comp (CorridorCutUpdate G capacity live) :=
  Comp.bind (Comp.branchValue row) fun present=>
    match present with
    | none=>Comp.pure ⟨cuts,owned,none⟩
    | some corridor=>
      Comp.bind (Comp.emit .wordCmp (decide (0=0))) fun yes=>
      let written:=writeRetainedScalar cuts owned corridor.maximum.child yes
      {val:=⟨written.val,writeRetainedScalar_owned cuts owned corridor.maximum.child yes,some corridor⟩,
       trace:=written.trace}

 theorem applyCorridorCut_cost (cuts : RetainedScalarArray capacity Bool G.n)
    (owned : ScalarArrayOwnership live cuts) (row : Option (ComponentCorridor G)) :
    (applyCorridorCut cuts owned row).cost≤6 :=by
  unfold applyCorridorCut
  simp only [Comp.bind_cost',Comp.branchValue_cost]
  split
  · simp only [Comp.pure_cost];omega
  · simp only [Comp.bind_cost',Comp.emit_cost]
    change 1+(1+(writeRetainedScalar cuts owned _ _).cost)≤6
    rw [writeRetainedScalar_cost]

 theorem applyCorridorCut_row (cuts : RetainedScalarArray capacity Bool G.n)
    (owned : ScalarArrayOwnership live cuts) (row : Option (ComponentCorridor G)) :
    (applyCorridorCut cuts owned row).val.corridor=row :=by
  unfold applyCorridorCut
  simp only [Comp.bind_val',Comp.branchValue_val]
  cases row <;> rfl

end SSSP.Local.RetainedOwnerResidual
