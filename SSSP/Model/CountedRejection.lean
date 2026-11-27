import SSSP.Model.ControlPrimitives

/-! Control instructions for a rejection loop. `repeatUntil` describes the
law of the repeated trial; its geometric variable is a semantic decomposition,
not a second random draw performed by this driver. -/
set_option autoImplicit false
namespace SSSP.Model
namespace Comp
variable {α : Type}

/-- Invoke one trial, test its success tag and dispatch on that tested result.
A failed attempt returns control to the enclosing repetition. -/
noncomputable def rejectionAttempt (trial : Comp (Option α)) : Comp (Option α) :=
  bind (emit .call ()) fun _ =>
  bind trial fun result =>
  (emit .wordCmp result.isSome).bindCertified fun tested testValue =>
  (emit .branch tested).bindCertified fun selected selectedValue =>
    if success : selected=true then
      have someResult : result.isSome=true :=by
        simpa only [emit_val] using testValue.symm.trans (selectedValue.symm.trans success)
      pure (some (result.get someResult))
    else pure none

@[simp] theorem rejectionAttempt_val (trial : Comp (Option α)) :
    (rejectionAttempt trial).val=trial.val := by
  cases h : trial.val <;> simp [rejectionAttempt,bindCertified,h]

@[simp] theorem rejectionAttempt_trace (trial : Comp (Option α)) :
    (rejectionAttempt trial).trace=[.call]++trial.trace++[.wordCmp,.branch] := by
  cases h : trial.val <;> simp [rejectionAttempt,bindCertified,bind_trace',h,List.append_assoc,emit,pure]

@[simp] theorem rejectionAttempt_cost (trial : Comp (Option α)) :
    (rejectionAttempt trial).cost=trial.cost+3 := by
  simp [cost,rejectionAttempt_trace]
end Comp
namespace LVComp
variable {α β : Type}

/-- Integration against a mapped discrete law. This also justifies preserving
success probabilities when only the operation trace changes. -/
theorem tsum_pmfMap_mul (p : PMF α) (f : α→β) (g : β→ENNReal) :
    (∑' b,pmfMap f p b*g b)=∑' a,p a*g (f a) := by
  simp only [pmfMap_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1
  funext a
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hb; simp [hb]

noncomputable def countedTrial (trial : LVComp (Option α)) : LVComp (Option α) :=
  pmfMap Comp.rejectionAttempt trial

theorem countedTrial_successProb (trial : LVComp (Option α)) :
    successProb (countedTrial trial)=successProb trial := by
  unfold successProb countedTrial
  have h := tsum_pmfMap_mul trial Comp.rejectionAttempt
    (fun c : Comp (Option α) => if c.val.isSome then 1 else 0)
  simpa only [Comp.rejectionAttempt_val,mul_ite,mul_one,mul_zero] using h

theorem countedTrial_expectedCost (trial : LVComp (Option α)) :
    expectedCost (countedTrial trial)=expectedCost trial+3 := by
  unfold expectedCost countedTrial
  rw [tsum_pmfMap_mul]
  simp_rw [Comp.rejectionAttempt_cost,Nat.cast_add,Nat.cast_ofNat,mul_add]
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

noncomputable def countedRepeatUntil (trial : LVComp (Option α))
    (positive : 0<successProb trial) : LVComp α :=
  repeatUntil (countedTrial trial) (by rw [countedTrial_successProb];exact positive)

theorem countedRepeatUntil_expectedCost_le (trial : LVComp (Option α))
    (positive : 0<successProb trial) :
    expectedCost (countedRepeatUntil trial positive)≤
      (expectedCost trial+3)/successProb trial := by
  unfold countedRepeatUntil
  have h := repeatUntil_expectedCost_le (countedTrial trial)
    (by rw [countedTrial_successProb];exact positive)
  simpa only [countedTrial_expectedCost,countedTrial_successProb] using h

theorem countedRepeatUntil_alwaysCorrect (trial : LVComp (Option α))
    (positive : 0<successProb trial) (P : α→Prop)
    (correct : ∀ c∈trial.support,∀a,c.val=some a→P a) :
    AlwaysCorrect (countedRepeatUntil trial positive) P := by
  apply repeatUntil_alwaysCorrect
  intro c hc a ha
  obtain ⟨original,member,rfl⟩ := (mem_support_pmfMap_iff _ _ _).mp hc
  apply correct original member a
  simpa using ha
end LVComp
end SSSP.Model
