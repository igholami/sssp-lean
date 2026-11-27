import SSSP.Local.RetainedOwnerPivotFlagRun

/-! Proof-only value of the implemented pivot-bit update. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

def pivotFlagValue (own : Bool) (degree : ℕ) : Bool :=if own then true else decide (3≤degree)

 theorem pivotFlagValue_true (own : Bool) (degree : ℕ) :
    pivotFlagValue own degree=true ↔own=true ∨3≤degree :=by
  cases own <;> simp [pivotFlagValue]

 theorem setPivotFlag_marked (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v u : Fin G.n) (flag : Bool) :
    (state.setPivotFlag v flag).val.values.markedValue u=if v=u then flag else state.values.markedValue u :=
  State.setMarked_value state.values v u flag

 theorem pivotFlagStep_marked (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v u : Fin G.n) :
    (pivotFlagStep input state v).val.values.markedValue u=
      if v=u then pivotFlagValue (state.values.markedValue u) (state.degreeValue u) else state.values.markedValue u :=by
  unfold pivotFlagStep
  simp only [Comp.bind_val',readRetainedScalar_val,Comp.branchValue_val]
  split
  · rename_i own
    change state.values.markedValue v=true at own
    simp only [Comp.pure_val]
    by_cases same : v=u
    · subst u
      simp only [ite_true,pivotFlagValue,own,Bool.false_eq_true,↓reduceIte]
    · simp only [same,↓reduceIte]
  · rename_i own
    change ¬state.values.markedValue v=true at own
    simp only [Comp.bind_val',readRetainedScalar_val,Comp.emit_val]
    rw [setPivotFlag_marked]
    by_cases same : v=u
    · subst u
      simp only [ite_true,pivotFlagValue,own,Bool.false_eq_true,↓reduceIte]
    · simp only [same,↓reduceIte]

 theorem pivotFlagStep_pending (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v : Fin G.n) :
    (pivotFlagStep input state v).val.values.pending=state.values.pending :=by
  unfold pivotFlagStep
  simp only [Comp.bind_val']
  split
  · rfl
  · simp only [Comp.bind_val',DegreeState.setPivotFlag_pending]

end SSSP.Local.RetainedOwnerResidual
