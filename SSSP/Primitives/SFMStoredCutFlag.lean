import SSSP.Primitives.RegisterSFMState

/-! Actual scalar cut-flag store. The input frame descriptors are already
loaded register bundles; the retained cell address and store are counted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

@[inline] def withCutFlags {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (flags : RetainedScalarArray capacity Bool slots) (owned : ScalarArrayOwnership live flags)
    (span : flags.span=state.cutFlag.span) : RegisterDyadicState capacity slots k live :=
  {state with cutFlag := flags
              cutFlag_owned := owned
              memory_disjoint := by simpa only [span] using state.memory_disjoint}

@[inline] def markCut {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots) :
    Comp (RegisterDyadicState capacity slots k live) :=
  (writeRetainedScalar state.cutFlag state.cutFlag_owned position true).bindCertified fun flags hflags =>
    Comp.pure (state.withCutFlags flags (by rw [hflags];exact writeRetainedScalar_owned _ _ _ _)
      (by rw [hflags];exact writeRetainedScalar_span _ _ _ _))

theorem markCut_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots) :
    (state.markCut position).cost=4 := by
  simp only [markCut,Comp.bindCertified_cost,writeRetainedScalar_cost,Comp.pure_cost,Nat.add_zero]

theorem markCut_at {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots) :
    (state.markCut position).val.cutFlag.cells[position.val]'(by rw [(state.markCut position).val.cutFlag.size_eq];exact position.isLt)=true := by
  simp only [markCut,Comp.bindCertified_val,Comp.pure_val,withCutFlags]
  simpa only [ite_true] using writeRetainedScalar_at state.cutFlag state.cutFlag_owned position position true

theorem markCut_layout {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots) :
    (state.markCut position).val.layout=state.layout := rfl


theorem markCut_other {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position other : Fin slots) (different : position≠other) :
    (state.markCut position).val.cutFlag.cells[other.val]'(by rw [(state.markCut position).val.cutFlag.size_eq];exact other.isLt)=
      state.cutFlag.cells[other.val]'(by rw [state.cutFlag.size_eq];exact other.isLt) := by
  simp only [markCut,Comp.bindCertified_val,Comp.pure_val,withCutFlags]
  exact writeRetainedScalar_other state.cutFlag state.cutFlag_owned position other true different

theorem markCut_prefix_length {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots) :
    (state.markCut position).val.arena.contents.table.written=state.arena.contents.table.written := rfl

end RegisterDyadicState
end SSSP.Primitives
