import SSSP.Evaluation.OriginStepWF
import SSSP.Model.RegisterPrimitives
import SSSP.Model.ControlPrimitives

/-! Physical signed-register origin stepping. Subtraction is represented by
adding to the negative register. The real-valued ceiling occurs exclusively in
the erased termination/cost proof; the returned value remains a register pair.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Evaluation
open SSSP.Model

noncomputable def registerOriginBackLoop (bound : Comp.SignedReal) (unit zero : ℝ)
    (positive : 0 < unit) (zero_eq : zero = 0) (current : Comp.SignedReal) :
    Comp Comp.SignedReal :=
  (Comp.invoke fun _ => Comp.signedLe current bound).bindCertified fun before hbefore =>
  (Comp.branchValue before).bindCertified fun chosen hchosen =>
    if stop : chosen = true then Comp.invoke fun _ => Comp.signedCopy current else
      (Comp.invoke fun _ => Comp.signedAdd current (zero,unit)).bindCertified fun next hnext =>
        Comp.invoke fun _ => registerOriginBackLoop bound unit zero positive zero_eq next
termination_by originBackMeasure bound.val unit current
decreasing_by
  have above : bound.val < current.val := by
    apply lt_of_not_ge
    intro hle
    exact stop ((hchosen.trans hbefore).trans ((Comp.signedLe_val current bound).mpr hle))
  rw [hnext,Comp.invoke_val,zero_eq]
  exact originBackMeasure_step bound.val unit positive current above

noncomputable def stepRegisteredOriginBack (bound : Comp.SignedReal) (unit : ℝ)
    (positive : 0 < unit) (current : Comp.SignedReal) : Comp Comp.SignedReal :=
  (Comp.emit .realZero (0 : ℝ)).bindCertified fun zero hz =>
    Comp.invoke fun _ => registerOriginBackLoop bound unit zero positive hz current

theorem registerOriginBackLoop_cost (bound : Comp.SignedReal) (unit zero : ℝ)
    (positive : 0 < unit) (zero_eq : zero = 0) (current : Comp.SignedReal) :
    (registerOriginBackLoop bound unit zero positive zero_eq current).cost ≤
      9 * originBackMeasure bound.val unit current + 8 := by
  rw [registerOriginBackLoop]
  simp only [Comp.bindCertified_cost,Comp.invoke_cost,Comp.signedLe_cost,
    Comp.branchValue_cost,Comp.branchValue_val]
  split_ifs with stop
  · simp only [Comp.invoke_cost,Comp.signedCopy_cost]
    omega
  · have above : bound.val < current.val := by
      apply lt_of_not_ge
      intro hle
      exact stop ((Comp.signedLe_val current bound).mpr hle)
    have smaller : originBackMeasure bound.val unit
        (Comp.invoke fun _ => Comp.signedAdd current (zero,unit)).val <
        originBackMeasure bound.val unit current := by
      simp only [Comp.invoke_val,zero_eq]
      exact originBackMeasure_step bound.val unit positive current above
    have ih := registerOriginBackLoop_cost bound unit zero positive zero_eq
      (Comp.invoke fun _ => Comp.signedAdd current (zero,unit)).val
    simp only [Comp.bindCertified_cost,Comp.invoke_cost,Comp.signedAdd_cost]
    omega
termination_by originBackMeasure bound.val unit current
decreasing_by
  simp only [Comp.invoke_val,zero_eq]
  exact originBackMeasure_step bound.val unit positive current above

theorem stepRegisteredOriginBack_cost (bound : Comp.SignedReal) (unit : ℝ)
    (positive : 0 < unit) (current : Comp.SignedReal) :
    (stepRegisteredOriginBack bound unit positive current).cost ≤
      9 * originBackMeasure bound.val unit current + 10 := by
  simp only [stepRegisteredOriginBack,Comp.bindCertified_cost,Comp.emit_cost,
    Comp.invoke_cost,Comp.emit_val]
  have h := registerOriginBackLoop_cost bound unit 0 positive rfl current
  omega

/-- The specification reads the signed difference in Prop only. -/
theorem registerOriginBackLoop_le (bound : Comp.SignedReal) (unit zero : ℝ)
    (positive : 0 < unit) (zero_eq : zero = 0) (current : Comp.SignedReal) :
    (registerOriginBackLoop bound unit zero positive zero_eq current).val.val ≤ bound.val := by
  rw [registerOriginBackLoop]
  simp only [Comp.bindCertified_val,Comp.invoke_val,Comp.branchValue_val]
  split_ifs with stop
  · rw [Comp.invoke_val,Comp.signedCopy_val]
    exact (Comp.signedLe_val current bound).mp stop
  · exact registerOriginBackLoop_le bound unit zero positive zero_eq
      (Comp.signedAdd current (zero,unit)).val
termination_by originBackMeasure bound.val unit current
decreasing_by
  have above : bound.val < current.val := by
    apply lt_of_not_ge
    intro hle
    exact stop ((Comp.signedLe_val current bound).mpr hle)
  rw [zero_eq]
  exact originBackMeasure_step bound.val unit positive current above

theorem stepRegisteredOriginBack_le (bound : Comp.SignedReal) (unit : ℝ)
    (positive : 0 < unit) (current : Comp.SignedReal) :
    (stepRegisteredOriginBack bound unit positive current).val.val ≤ bound.val := by
  simp only [stepRegisteredOriginBack,Comp.bindCertified_val,Comp.invoke_val,Comp.emit_val]
  exact registerOriginBackLoop_le bound unit 0 positive rfl current

/-- Erasure agrees with the mathematical origin routine. This equality is a
proposition about returned registers; it is never a runtime decoding map. -/
theorem registerOriginBackLoop_reference (bound : Comp.SignedReal) (unit zero : ℝ)
    (positive : 0 < unit) (zero_eq : zero=0) (current : Comp.SignedReal) :
    (registerOriginBackLoop bound unit zero positive zero_eq current).val.val =
      (stepOriginBackUnbounded bound.val unit positive current).val := by
  rw [registerOriginBackLoop,stepOriginBackUnbounded]
  by_cases before : current.val ≤ bound.val
  · have ha := (Comp.signedLe_val current bound).mpr before
    have hb : (Comp.signedLe current (bound.val,0)).val=true :=
      (Comp.signedLe_val _ _).mpr (by simpa only [Comp.SignedReal.val,sub_zero] using before)
    simp only [Comp.bindCertified_val,Comp.invoke_val,Comp.branchValue_val,ha,hb,
      dite_true,Comp.signedCopy_val]
  · have ha : (Comp.signedLe current bound).val=false :=
      Bool.eq_false_iff.mpr (fun h=>before ((Comp.signedLe_val _ _).mp h))
    have hb : (Comp.signedLe current (bound.val,0)).val=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      apply before
      simpa only [Comp.SignedReal.val,sub_zero] using (Comp.signedLe_val _ _).mp h
    simp only [Comp.bindCertified_val,Comp.invoke_val,Comp.branchValue_val,ha,hb,
      Bool.false_eq_true,dite_false]
    simpa only [zero_eq] using registerOriginBackLoop_reference bound unit zero positive zero_eq
      (Comp.signedAdd current (zero,unit)).val
termination_by originBackMeasure bound.val unit current
decreasing_by
  rw [zero_eq]
  exact originBackMeasure_step bound.val unit positive current (lt_of_not_ge before)

theorem stepRegisteredOriginBack_reference (bound : Comp.SignedReal) (unit : ℝ)
    (positive : 0 < unit) (current : Comp.SignedReal) :
    (stepRegisteredOriginBack bound unit positive current).val.val =
      (stepOriginBackUnbounded bound.val unit positive current).val := by
  simp only [stepRegisteredOriginBack,Comp.bindCertified_val,Comp.invoke_val,Comp.emit_val]
  exact registerOriginBackLoop_reference bound unit 0 positive rfl current

end SSSP.Evaluation
