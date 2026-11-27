import SSSP.Evaluation.RegisterOriginStep

/-! Origin stepping with a signed unit read directly from retained hierarchy
columns. Both halves remain registers throughout execution; the scalar unit
and ceiling in the proofs are denotations, never active operands. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Evaluation
open SSSP.Model

theorem signedOriginMeasure_step (bound unit current : Comp.SignedReal)
    (positive : 0 < unit.val) (above : bound.val < current.val) :
    originBackMeasure bound.val unit.val (Comp.signedAdd current (unit.2,unit.1)).val < 
      originBackMeasure bound.val unit.val current := by
  have equal : (Comp.signedAdd current (unit.2,unit.1)).val.val=
      (Comp.signedAdd current (0,unit.val)).val.val := by
    rw [Comp.signedAdd_val,Comp.signedAdd_val]
    simp only [Comp.SignedReal.val]
    ring
  have measure : originBackMeasure bound.val unit.val (Comp.signedAdd current (unit.2,unit.1)).val=
      originBackMeasure bound.val unit.val (Comp.signedAdd current (0,unit.val)).val := by
    unfold originBackMeasure
    rw [equal]
  rw [measure]
  exact originBackMeasure_step bound.val unit.val positive current above

noncomputable def stepSignedRegisteredOriginBack (bound unit current : Comp.SignedReal)
    (positive : 0 < unit.val) : Comp Comp.SignedReal :=
  (Comp.invoke fun _=>Comp.signedLe current bound).bindCertified fun before hbefore=>
  (Comp.branchValue before).bindCertified fun chosen hchosen=>
    if stop : chosen=true then Comp.invoke fun _=>Comp.signedCopy current else
      (Comp.invoke fun _=>Comp.signedAdd current (unit.2,unit.1)).bindCertified fun next hnext=>
        Comp.invoke fun _=>stepSignedRegisteredOriginBack bound unit next positive
termination_by originBackMeasure bound.val unit.val current
decreasing_by
  have above : bound.val < current.val := by
    apply lt_of_not_ge
    intro hle
    exact stop ((hchosen.trans hbefore).trans ((Comp.signedLe_val current bound).mpr hle))
  rw [hnext,Comp.invoke_val]
  exact signedOriginMeasure_step bound unit current positive above

theorem stepSignedRegisteredOriginBack_cost (bound unit current : Comp.SignedReal)
    (positive : 0 < unit.val) :
    (stepSignedRegisteredOriginBack bound unit current positive).cost ≤ 
      9*originBackMeasure bound.val unit.val current+8 := by
  rw [stepSignedRegisteredOriginBack]
  simp only [Comp.bindCertified_cost,Comp.invoke_cost,Comp.signedLe_cost,
    Comp.branchValue_cost,Comp.branchValue_val]
  split_ifs with stop
  · simp only [Comp.invoke_cost,Comp.signedCopy_cost]
    omega
  · have above : bound.val < current.val := by
      apply lt_of_not_ge
      intro hle
      exact stop ((Comp.signedLe_val current bound).mpr hle)
    have smaller := signedOriginMeasure_step bound unit current positive above
    have ih := stepSignedRegisteredOriginBack_cost bound unit
      (Comp.invoke fun _=>Comp.signedAdd current (unit.2,unit.1)).val positive
    simp only [Comp.bindCertified_cost,Comp.invoke_cost,Comp.signedAdd_cost]
    simp only [Comp.invoke_val] at ih ⊢
    omega
termination_by originBackMeasure bound.val unit.val current
decreasing_by
  simp only [Comp.invoke_val]
  exact signedOriginMeasure_step bound unit current positive above

theorem stepSignedRegisteredOriginBack_le (bound unit current : Comp.SignedReal)
    (positive : 0 < unit.val) :
    (stepSignedRegisteredOriginBack bound unit current positive).val.val ≤ bound.val := by
  rw [stepSignedRegisteredOriginBack]
  simp only [Comp.bindCertified_val,Comp.invoke_val,Comp.branchValue_val]
  split_ifs with stop
  · rw [Comp.invoke_val,Comp.signedCopy_val]
    exact (Comp.signedLe_val current bound).mp stop
  · exact stepSignedRegisteredOriginBack_le bound unit
      (Comp.signedAdd current (unit.2,unit.1)).val positive
termination_by originBackMeasure bound.val unit.val current
decreasing_by
  have above : bound.val < current.val := by
    apply lt_of_not_ge
    intro hle
    exact stop ((Comp.signedLe_val current bound).mpr hle)
  exact signedOriginMeasure_step bound unit current positive above


/-- Once the origin is above the preceding unit boundary, stepping cannot
cross that boundary. -/
theorem stepSignedRegisteredOriginBack_gt (bound unit current : Comp.SignedReal)
    (positive : 0 < unit.val) (lower : bound.val-unit.val < current.val) :
    bound.val-unit.val < (stepSignedRegisteredOriginBack bound unit current positive).val.val := by
  rw [stepSignedRegisteredOriginBack]
  simp only [Comp.bindCertified_val,Comp.invoke_val,Comp.branchValue_val]
  split_ifs with stop
  · rw [Comp.invoke_val,Comp.signedCopy_val]
    exact lower
  · have above : bound.val < current.val := by
      apply lt_of_not_ge
      intro hle
      exact stop ((Comp.signedLe_val current bound).mpr hle)
    have nextLower : bound.val-unit.val < (Comp.signedAdd current (unit.2,unit.1)).val.val := by
      rw [Comp.signedAdd_val]
      simp only [Comp.SignedReal.val] at above ⊢
      linarith
    exact stepSignedRegisteredOriginBack_gt bound unit (Comp.signedAdd current (unit.2,unit.1)).val positive nextLower
termination_by originBackMeasure bound.val unit.val current
decreasing_by
  exact signedOriginMeasure_step bound unit current positive above

/-- The returned register denotes the input minus an integral number of
unit steps. The witness is constructed by the proof, not by execution. -/
theorem stepSignedRegisteredOriginBack_steps (bound unit current : Comp.SignedReal)
    (positive : 0 < unit.val) :
    ∃ n : ℕ,(stepSignedRegisteredOriginBack bound unit current positive).val.val=current.val-(n : ℝ)*unit.val := by
  rw [stepSignedRegisteredOriginBack]
  simp only [Comp.bindCertified_val,Comp.invoke_val,Comp.branchValue_val]
  split_ifs with stop
  · rw [Comp.invoke_val,Comp.signedCopy_val]
    exact ⟨0,by simp⟩
  · simp only [Comp.bindCertified_val,Comp.invoke_val]
    obtain ⟨n,value⟩:=stepSignedRegisteredOriginBack_steps bound unit (Comp.signedAdd current (unit.2,unit.1)).val positive
    refine ⟨n+1,?_⟩
    rw [value,Comp.signedAdd_val]
    simp only [Comp.SignedReal.val,Nat.cast_add,Nat.cast_one]
    ring
termination_by originBackMeasure bound.val unit.val current
decreasing_by
  have above : bound.val < current.val := by
    apply lt_of_not_ge
    intro hle
    exact stop ((Comp.signedLe_val current bound).mpr hle)
  exact signedOriginMeasure_step bound unit current positive above

end SSSP.Evaluation
