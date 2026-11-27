import SSSP.Model.CostModel

/-! Erased correctness certificates for supported random outcomes. This removes
semantic validity tests from operational continuations without changing draws
or the concatenation of instruction traces. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Model.LVComp
variable {α β : Type}

noncomputable def seqWith (run : LVComp α)
    (next : (out : Comp α) → out ∈ run.support → LVComp β) : LVComp β :=
  run.bindOnSupport fun (out : Comp α) valid =>
    pmfMap (fun result : Comp β => (⟨result.val,out.trace++result.trace⟩ : Comp β)) (next out valid)

 theorem seqWith_eq_seq (run : LVComp α)
    (next : (out : Comp α) → out ∈ run.support → LVComp β) (reference : α → LVComp β)
    (same : ∀out valid,next out valid=reference out.val) :
    seqWith run next=seq run reference := by
  unfold seqWith seq
  have equality : (fun (out : Comp α) valid =>
      pmfMap (fun result : Comp β => (⟨result.val,out.trace++result.trace⟩ : Comp β)) (next out valid))=
      (fun out (_ : out ∈ run.support) =>
        pmfMap (fun result : Comp β => (⟨result.val,out.trace++result.trace⟩ : Comp β)) (reference out.val)) := by
    funext out valid
    rw [same out valid]
  rw [equality,PMF.bindOnSupport_eq_bind]

 theorem seqWith_alwaysCorrect (run : LVComp α)
    (next : (out : Comp α) → out ∈ run.support → LVComp β) (P : β → Prop)
    (correct : ∀out valid,AlwaysCorrect (next out valid) P) :
    AlwaysCorrect (seqWith run next) P := by
  intro result support
  obtain ⟨out,valid,member⟩ := (PMF.mem_support_bindOnSupport_iff _ _).mp support
  obtain ⟨value,hvalue,equality⟩ := (mem_support_pmfMap_iff _ _ _).mp member
  subst result
  exact correct out valid value hvalue

 theorem tracePrefix_expectedCost_le (before : List Op) (run : LVComp β) :
    expectedCost (pmfMap (fun result : Comp β =>(⟨result.val,before++result.trace⟩ : Comp β)) run)≤
      (before.length : ENNReal)+expectedCost run := by
  have h := seq_expectedCost_le (ofComp (⟨(),before⟩ : Comp Unit)) (fun _=>run)
    (fun _=>True) (before.length : ENNReal) (expectedCost run)
    (ofComp_alwaysCorrect _ _ trivial) (by rw [ofComp_expectedCost];exact le_refl _)
    (fun _ _=>le_refl _)
  simpa only [seq,ofComp,PMF.pure_bind] using h

 theorem seqWith_expectedCost_le (run : LVComp α)
    (next : (out : Comp α) → out ∈ run.support → LVComp β)
    (A B : ENNReal) (first : expectedCost run≤A)
    (second : ∀out valid,expectedCost (next out valid)≤B) :
    expectedCost (seqWith run next)≤A+B := by
  have expansion : expectedCost (seqWith run next)=
      ∑' out : Comp α,if valid : run out=0 then 0 else
        run out*expectedCost
          (pmfMap (fun result : Comp β =>(⟨result.val,out.trace++result.trace⟩ : Comp β))
            (next out valid)) := by
    unfold expectedCost seqWith
    simp only [PMF.bindOnSupport_apply]
    calc
      _ = ∑' result : Comp β,∑' out : Comp α,
          (run out*(if valid : run out=0 then 0 else
            pmfMap (fun value : Comp β =>(⟨value.val,out.trace++value.trace⟩ : Comp β))
              (next out valid) result))*(result.cost : ENNReal) := by
        congr 1
        funext result
        exact ENNReal.tsum_mul_right.symm
      _ = _ := by
        rw [ENNReal.tsum_comm]
        congr 1
        funext out
        by_cases zero : run out=0
        · simp [zero]
        · simp only [dif_neg zero,mul_assoc]
          rw [ENNReal.tsum_mul_left]
  rw [expansion]
  have bound : (∑' out : Comp α,if valid : run out=0 then 0 else
      run out*expectedCost
        (pmfMap (fun result : Comp β =>(⟨result.val,out.trace++result.trace⟩ : Comp β))
          (next out valid)))≤expectedCost run+B := by
    calc
      _ ≤ ∑' out : Comp α,run out*((out.cost : ENNReal)+B) := by
        apply ENNReal.tsum_le_tsum
        intro out
        split_ifs with zero
        · exact zero_le
        · apply mul_le_mul_of_nonneg_left _ zero_le
          exact (tracePrefix_expectedCost_le out.trace (next out zero)).trans
            (add_le_add (le_refl _) (second out zero))
      _ = _ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
        rfl
  exact bound.trans (add_le_add first (le_refl _))
end SSSP.Model.LVComp
