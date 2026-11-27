import SSSP.Model.CountedRejection

/-! Unnormalized probabilities of finite execution paths. These are erased
probability semantics, not additional random primitives. Concatenation keeps
exactly the operation traces of the participating executions. -/
set_option autoImplicit false
namespace SSSP.Model.LVComp.TrialPaths
open Classical
variable {α β : Type}

noncomputable def join (first : Comp α→ENNReal) (next : α→Comp β→ENNReal)
    (result : Comp β) : ENNReal :=
  ∑' before : Comp α,first before*∑' after : Comp β,
    if result=(⟨after.val,before.trace++after.trace⟩ : Comp β) then next before.val after else 0

theorem seq_apply (first : LVComp α) (next : α→LVComp β) (result : Comp β) :
    seq first next result=join first (fun value=>next value) result :=by
  simp only [seq,PMF.bind_apply,pmfMap_apply,join]

theorem join_scaled (first : Comp α→ENNReal) (next : α→Comp β→ENNReal)
    (A B : ENNReal) (result : Comp β) :
    join (fun before=>A*first before) (fun value after=>B*next value after) result=
      (A*B)*join first next result :=by
  unfold join
  have inner (before : Comp α) :
      (∑' after : Comp β,if result=(⟨after.val,before.trace++after.trace⟩ : Comp β)
        then B*next before.val after else 0)=
      B*∑' after : Comp β,if result=(⟨after.val,before.trace++after.trace⟩ : Comp β)
        then next before.val after else 0 :=by
    rw [←ENNReal.tsum_mul_left]
    congr 1
    funext after
    split_ifs <;> simp
  simp_rw [inner]
  rw [←ENNReal.tsum_mul_left]
  congr 1
  funext before
  ac_rfl

/-- Raw probability of one failed trial with this exact trace. -/
noncomputable def failed (trial : LVComp (Option α)) (result : Comp Unit) : ENNReal :=
  trial ⟨none,result.trace⟩

/-- Raw probability of one successful trial with this exact value and trace. -/
noncomputable def succeeded (trial : LVComp (Option α)) (result : Comp α) : ENNReal :=
  trial ⟨some result.val,result.trace⟩

theorem failed_eq_conditioned (trial : LVComp (Option α)) (positive : 0<failProb trial)
    (result : Comp Unit) : failed trial result=failProb trial*condFail trial positive result :=by
  have finite : failProb trial≠⊤ :=by
    have leOne : failProb trial≤1 :=by
      calc failProb trial≤successProb trial+failProb trial:=le_add_self
           _=1:=successProb_add_failProb trial
    exact ne_of_lt (lt_of_le_of_lt leOne ENNReal.one_lt_top)
  change _=failProb trial*(failed trial result/failProb trial)
  rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel (ne_of_gt positive) finite,mul_one]

theorem succeeded_eq_conditioned (trial : LVComp (Option α)) (positive : 0<successProb trial)
    (result : Comp α) : succeeded trial result=successProb trial*condSuccess trial positive result :=by
  have finite : successProb trial≠⊤ :=
    ne_of_lt (lt_of_le_of_lt (successProb_le_one trial) ENNReal.one_lt_top)
  change _=successProb trial*(succeeded trial result/successProb trial)
  rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel (ne_of_gt positive) finite,mul_one]

/-- Exactly `k` independent failed trials. Each factor is the raw probability
of the corresponding trial outcome; there is no conditioned draw at runtime. -/
noncomputable def failures (trial : LVComp (Option α)) : ℕ→Comp Unit→ENNReal
  | 0=>fun result=>ofComp (Comp.pure ()) result
  | k+1=>join (failed trial) (fun _=>failures trial k)

/-- Stop on the next successful trial after exactly `k` failures. -/
noncomputable def firstHit (trial : LVComp (Option α)) (k : ℕ) : Comp α→ENNReal :=
  join (failures trial k) (fun _=>succeeded trial)

theorem failures_eq_conditioned (trial : LVComp (Option α)) (positive : 0<failProb trial)
    (k : ℕ) (result : Comp Unit) :
    failures trial k result=failProb trial^k*repeatFailK trial positive k result :=by
  induction k generalizing result with
  | zero=>simp only [failures,repeatFailK,pow_zero,one_mul]
  | succ k ih=>
    simp only [failures,repeatFailK,seq_apply]
    have old : failures trial k=fun result=>failProb trial^k*repeatFailK trial positive k result :=
      funext ih
    have failure : failed trial=fun result=>failProb trial*condFail trial positive result :=
      funext (failed_eq_conditioned trial positive)
    rw [old,failure,join_scaled]
    rw [pow_succ,mul_comm (failProb trial)]

theorem firstHit_eq_conditioned (trial : LVComp (Option α))
    (positive : 0<successProb trial) (failurePositive : 0<failProb trial)
    (k : ℕ) (result : Comp α) :
    firstHit trial k result=(failProb trial^k*successProb trial)*
      seq (repeatFailK trial failurePositive k) (fun _=>condSuccess trial positive) result :=by
  have old : failures trial k=fun result=>failProb trial^k*repeatFailK trial failurePositive k result :=
    funext (failures_eq_conditioned trial failurePositive k)
  have success : succeeded trial=fun result=>successProb trial*condSuccess trial positive result :=
    funext (succeeded_eq_conditioned trial positive)
  rw [firstHit,old,success,join_scaled,seq_apply]
end SSSP.Model.LVComp.TrialPaths
