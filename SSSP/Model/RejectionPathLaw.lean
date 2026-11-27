import SSSP.Model.TrialPathKernel

/-! Operational meaning of rejection: the probability of a finite result is
the sum of probabilities of paths of independent original trials, ending at
the first success. Conditioning/geometric expressions are analysis only. -/
set_option autoImplicit false
namespace SSSP.Model.LVComp.TrialPaths
open Classical
variable {α : Type}

theorem join_empty_prefix (next : Comp α→ENNReal) (result : Comp α) :
    join (ofComp (Comp.pure ())) (fun _=>next) result=next result :=by
  simp [join,ofComp,PMF.pure_apply,Comp.pure]

@[simp] theorem firstHit_zero (trial : LVComp (Option α)) (result : Comp α) :
    firstHit trial 0 result=succeeded trial result :=
  join_empty_prefix _ _

theorem failed_zero (trial : LVComp (Option α)) (noFailure : failProb trial=0)
    (result : Comp Unit) : failed trial result=0 :=by
  have allZero:=ENNReal.tsum_eq_zero.mp noFailure
  simpa only [Bool.false_eq_true,Option.isNone_none,ite_true,failed] using
    allZero (⟨none,result.trace⟩ : Comp (Option α))

theorem failures_succ_zero (trial : LVComp (Option α)) (noFailure : failProb trial=0)
    (k : ℕ) (result : Comp Unit) : failures trial (k+1) result=0 :=by
  simp only [failures,join,failed_zero trial noFailure,zero_mul,tsum_zero]

theorem firstHit_succ_zero (trial : LVComp (Option α)) (noFailure : failProb trial=0)
    (k : ℕ) (result : Comp α) : firstHit trial (k+1) result=0 :=by
  simp only [firstHit,join,failures_succ_zero trial noFailure,zero_mul,tsum_zero]

/-- Exact finite-path law. A path consists of `k` original failed trials
followed by one original successful trial; its traces are concatenated in
execution order. No geometric or conditional sample is an executed operation. -/
theorem repeatUntil_apply (trial : LVComp (Option α)) (positive : 0<successProb trial)
    (result : Comp α) : repeatUntil trial positive result=∑' k : ℕ,firstHit trial k result :=by
  unfold repeatUntil
  split_ifs with failurePositive
  · rw [PMF.bind_apply]
    congr 1
    funext k
    exact (firstHit_eq_conditioned trial positive failurePositive k result).symm
  · have noFailure : failProb trial=0 :=le_antisymm (le_of_not_gt failurePositive) zero_le
    have successOne : successProb trial=1 :=by
      simpa only [noFailure,add_zero] using successProb_add_failProb trial
    rw [tsum_eq_single 0]
    · rw [firstHit_zero,succeeded]
      change trial ⟨some result.val,result.trace⟩/successProb trial=_
      rw [successOne,div_one]
    · intro k nonzero
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero nonzero
      exact firstHit_succ_zero trial noFailure j result

/-- The full mass of the independent finite first-success paths is one.
Consequently the probability of an infinite rejection path is zero. -/
theorem firstHit_total_mass (trial : LVComp (Option α)) (positive : 0<successProb trial) :
    (∑' result : Comp α,∑' k : ℕ,firstHit trial k result)=1 :=by
  simp_rw [←repeatUntil_apply trial positive]
  exact PMF.tsum_coe _

/-- The counted driver has precisely the same independent-trial semantics,
with the call, success-tag comparison and branch retained on every attempt. -/
theorem countedRepeatUntil_apply (trial : LVComp (Option α)) (positive : 0<successProb trial)
    (result : Comp α) :
    countedRepeatUntil trial positive result=∑' k : ℕ,firstHit (countedTrial trial) k result :=
  repeatUntil_apply _ _ result
end SSSP.Model.LVComp.TrialPaths
