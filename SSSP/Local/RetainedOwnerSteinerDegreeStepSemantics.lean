import SSSP.Local.RetainedOwnerSteinerDegreeStep

/-! Erased effects of the two addressed degree increments. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace DegreeState
variable {input : RetainedMSTSelectionInput G T root capacity live}

abbrev degreeValue (state : DegreeState input) (v : Fin G.n) : ℕ :=
  state.degree.cells[v.val]'(by rw [state.degree.size_eq];exact v.isLt)

 theorem increment_value (state : DegreeState input) (v u : Fin G.n) :
    (state.increment v).val.degreeValue u=state.degreeValue u+(if v=u then 1 else 0) :=by
  unfold increment
  simp only [Comp.emit_val,readRetainedScalar_val]
  change (writeRetainedScalar state.degree state.degree_owned v (state.degreeValue v+1)).val.cells[u.val]'_=_
  rw [writeRetainedScalar_at]
  by_cases same : v=u
  · subst u
    simp only [ite_true]
  · simp only [same,↓reduceIte,Nat.add_zero]
end DegreeState

@[simp] theorem incrementParentDegree_values (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v : Fin G.n) (code : ℕ)
    (same : code=(input.readParentCode v).val) (positive : 0<code) :
    (incrementParentDegree input state v code same positive).val.values=state.values :=by
  simp only [incrementParentDegree,Comp.bindCertified_val,DegreeState.increment_values]

 theorem incrementParentDegree_value (input : RetainedMSTSelectionInput G T root capacity live)
    (state : DegreeState input) (v u : Fin G.n) (code : ℕ)
    (same : code=(input.readParentCode v).val) (positive : 0<code) :
    (incrementParentDegree input state v code same positive).val.degreeValue u=
      state.degreeValue u+(if (rootedOfTree T root).parent v=some u then 1 else 0) :=by
  have parentSpec:=same.trans (input.readParentCode_spec v)
  cases parentEq : (rootedOfTree T root).parent v with
  | none=>
      rw [parentEq] at parentSpec
      change code=0 at parentSpec
      omega
  | some p=>
      rw [parentEq] at parentSpec
      change code=p.val+1 at parentSpec
      subst code
      unfold incrementParentDegree
      simp only [Comp.bindCertified_val,Comp.emit_val,input.readParentCode_spec v,parentEq,Nat.add_sub_cancel]
      change (state.increment p).val.degreeValue u=_
      rw [DegreeState.increment_value]
      simp only [Option.some.injEq]

 theorem steinerDegreeStep_values (input : RetainedMSTSelectionInput G T root capacity live)
    (totalMarks : ℕ) (state : DegreeState input) (v : Fin G.n) :
    (steinerDegreeStep input totalMarks state v).val.values=state.values :=by
  unfold steinerDegreeStep
  simp only [Comp.bindCertified_val,Comp.bind_val']
  split
  · rfl
  · simp only [Comp.bind_val']
    split
    · rfl
    · simp only [Comp.bind_val']
      split
      · simp only [Comp.bind_val',incrementParentDegree_values,DegreeState.increment_values]
      · rfl

end SSSP.Local.RetainedOwnerResidual
