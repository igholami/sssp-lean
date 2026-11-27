import SSSP.Primitives.MedianPruningKernel

/-! Classify a group by median pruning. The expensive monotone predicate is
queried once per halving round, rather than once per member. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def medianPruneClassify {n : ℕ} (test : ℝ →Comp Bool) :
    ℕ →List (MedianRecord n) →Comp (List (Fin n×Bool))
  | 0,_ =>Comp.pure []
  | _+1,[] =>Comp.pure []
  | fuel+1,head::rest =>
    let records:=head::rest
    let keys:=copyMedianKeys records
    let median:=bfprtSelect keys.val (records.length/2) (by
      rw [copyMedianKeys_val,List.length_map]
      exact Nat.div_lt_self (by simp [records]) (by decide))
    let answer:=test median.val
    let branch:=Comp.emit .branch answer.val
    let split:=splitMedianRecords median.val branch.val records
    let recur:=medianPruneClassify test fuel split.val.1
    let result:=tagMedianDiscard branch.val split.val.2 recur.val
    {val:=result.val,trace:=keys.trace++median.trace++answer.trace++branch.trace++split.trace++recur.trace++result.trace}

 theorem medianPruneClassify_cost {n : ℕ} (test : ℝ →Comp Bool) (charge : ℕ)
    (htest : ∀x,(test x).cost≤charge) (fuel : ℕ) (records : List (MedianRecord n)) :
    (medianPruneClassify test fuel records).cost≤1100*records.length+fuel*charge := by
  induction fuel generalizing records with
  | zero =>simp [medianPruneClassify]
  | succ fuel ih =>
    cases records with
    | nil =>simp [medianPruneClassify]
    | cons head rest =>
      let records:=head::rest
      let keys:=copyMedianKeys records
      have hr : records.length/2<keys.val.length :=by
        rw [copyMedianKeys_val,List.length_map]
        exact Nat.div_lt_self (by simp [records]) (by decide)
      let median:=bfprtSelect keys.val (records.length/2) hr
      let answer:=test median.val
      let branch:=Comp.emit .branch answer.val
      let split:=splitMedianRecords median.val branch.val records
      let recur:=medianPruneClassify test fuel split.val.1
      let result:=tagMedianDiscard branch.val split.val.2 recur.val
      have hk:=copyMedianKeys_cost records
      have hm:=bfprtSelect_cost_le keys.val (records.length/2) hr
      have hs:=(bfprtSelect_correct keys.val (records.length/2) hr)
      have hstat : IsOrderStatistic (records.map Prod.fst) (records.length/2) median.val :=by
        change IsOrderStatistic keys.val (records.length/2) median.val at hs
        have hkv : keys.val=records.map Prod.fst :=copyMedianKeys_val records
        simpa only [hkv] using hs
      have hh:=splitMedianRecords_half records median.val hstat branch.val
      change split.val.1.length≤records.length/2 at hh
      have htotal:=splitMedianRecords_total median.val branch.val records
      change split.val.1.length+split.val.2.length=records.length at htotal
      have hsplit:=splitMedianRecords_cost median.val branch.val records
      have hout:=tagMedianDiscard_cost branch.val split.val.2 recur.val
      have hrec:=ih split.val.1
      have ha:=htest median.val
      change keys.cost=2*records.length at hk
      change median.cost≤500*keys.val.length at hm
      have hkl : keys.val.length=records.length :=by rw [copyMedianKeys_val,List.length_map]
      rw [hkl] at hm
      change split.cost=6*records.length at hsplit
      change result.cost=4*split.val.2.length at hout
      change recur.cost≤_ at hrec
      change answer.cost≤charge at ha
      have htwice : 2*split.val.1.length≤records.length :=by omega
      have hpos : 1≤records.length :=by simp [records]
      unfold medianPruneClassify
      simp only [Comp.cost,List.length_append]
      change keys.cost+median.cost+answer.cost+branch.cost+split.cost+recur.cost+result.cost≤_
      have hb : branch.cost=1 :=rfl
      change keys.cost+median.cost+answer.cost+branch.cost+split.cost+recur.cost+result.cost≤
        1100*records.length+(fuel+1)*charge
      nlinarith

end SSSP.Primitives
