import SSSP.Primitives.MedianPruning

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 theorem medianFrozen_flag (predicate : ℝ →Prop) (hmono : Monotone predicate)
    (pivot : ℝ) (flag : Bool) (hflag : flag=decide (predicate pivot)) (value : ℝ)
    (hdiscard : medianKeep pivot flag value=false) : flag=decide (predicate value) := by
  cases flag with
  | true =>
    have hp : predicate pivot :=by
      by_contra hn
      simp [hn] at hflag
    have hle : pivot≤value :=by simpa [medianKeep] using hdiscard
    have hv:=hmono hle hp
    simp [hv]
  | false =>
    have hp : ¬predicate pivot :=by
      intro h
      simp [h] at hflag
    have hle : value≤pivot :=by simpa [medianKeep] using hdiscard
    have hv : ¬predicate value :=fun h =>hp (hmono hle h)
    simp [hv]

 theorem medianPruneClassify_correct {n : ℕ} (test : ℝ →Comp Bool) (predicate : ℝ →Prop)
    (htest : ∀x,(test x).val=decide (predicate x)) (hmono : Monotone predicate)
    (fuel : ℕ) (records : List (MedianRecord n)) (hcap : records.length<2^fuel) :
    let output:=(medianPruneClassify test fuel records).val
    (output.map Prod.fst).Perm (records.map Prod.snd) ∧
    (∀r∈records,(r.2,decide (predicate r.1))∈output) ∧
    (∀id flag,(id,flag)∈output →∃r∈records,r.2=id ∧flag=decide (predicate r.1)) := by
  induction fuel generalizing records with
  | zero =>
    cases records with
    | nil =>simp [medianPruneClassify]
    | cons head rest =>simp at hcap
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
      have hstat : IsOrderStatistic (records.map Prod.fst) (records.length/2) median.val :=by
        have hs:=bfprtSelect_correct keys.val (records.length/2) hr
        change IsOrderStatistic keys.val (records.length/2) median.val at hs
        have hk : keys.val=records.map Prod.fst :=copyMedianKeys_val records
        simpa only [hk] using hs
      have hh:=splitMedianRecords_half records median.val hstat branch.val
      change split.val.1.length≤records.length/2 at hh
      have htwice : 2*split.val.1.length≤records.length :=by omega
      have hnext : split.val.1.length<2^fuel :=by
        change records.length<2^(fuel+1) at hcap
        rw [pow_succ] at hcap
        omega
      have hrec:=ih split.val.1 hnext
      change (recur.val.map Prod.fst).Perm (split.val.1.map Prod.snd) ∧
        (∀r∈split.val.1,(r.2,decide (predicate r.1))∈recur.val) ∧
        (∀id flag,(id,flag)∈recur.val →∃r∈split.val.1,r.2=id ∧flag=decide (predicate r.1)) at hrec
      have hkeep : ∀r,r∈split.val.1 ↔r∈records ∧medianKeep median.val branch.val r.1=true :=by
        intro r
        change r∈(splitMedianRecords median.val branch.val records).val.1 ↔_
        rw [splitMedianRecords_val]
        exact List.mem_filter
      have hdiscard : ∀r,r∈split.val.2 ↔r∈records ∧medianKeep median.val branch.val r.1=false :=by
        intro r
        change r∈(splitMedianRecords median.val branch.val records).val.2 ↔_
        rw [splitMedianRecords_val]
        simp only [List.mem_filter]
        cases medianKeep median.val branch.val r.1 <;> simp
      have hb : branch.val=decide (predicate median.val) :=htest median.val
      have hout : (medianPruneClassify test (fuel+1) records).val=
          split.val.2.map (fun r =>(r.2,branch.val))++recur.val :=by
        change (tagMedianDiscard branch.val split.val.2 recur.val).val=_
        exact tagMedianDiscard_val _ _ _
      change (let output:=(medianPruneClassify test (fuel+1) records).val;_)
      rw [hout]
      refine ⟨?_,?_,?_⟩
      · have hp : (split.val.1++split.val.2).Perm records :=by
          change ((splitMedianRecords median.val branch.val records).val.1++
            (splitMedianRecords median.val branch.val records).val.2).Perm records
          rw [splitMedianRecords_val]
          exact List.filter_append_perm _ _
        have hpi:=hp.map Prod.snd
        rw [List.map_append] at hpi
        simp only [List.map_append,List.map_map]
        change (split.val.2.map Prod.snd++recur.val.map Prod.fst).Perm _
        exact ((List.Perm.append_left _ hrec.1).trans (List.perm_append_comm)).trans hpi
      · intro r hr
        by_cases hk : medianKeep median.val branch.val r.1=true
        · exact List.mem_append.mpr (Or.inr (hrec.2.1 r ((hkeep r).mpr ⟨hr,hk⟩)))
        · have hf : medianKeep median.val branch.val r.1=false :=by
            cases hh : medianKeep median.val branch.val r.1 <;> simp_all
          have he:=medianFrozen_flag predicate hmono median.val branch.val hb r.1 hf
          apply List.mem_append.mpr
          left
          exact List.mem_map.mpr ⟨r,(hdiscard r).mpr ⟨hr,hf⟩,by rw [he]⟩
      · intro id flag hmem
        rcases List.mem_append.mp hmem with hd|hk
        · obtain ⟨r,hr,he⟩:=List.mem_map.mp hd
          have hsrc:=(hdiscard r).mp hr
          have hflag:=medianFrozen_flag predicate hmono median.val branch.val hb r.1 hsrc.2
          have hid : r.2=id :=congrArg Prod.fst he
          have hf : branch.val=flag :=congrArg Prod.snd he
          exact ⟨r,hsrc.1,hid,hf.symm.trans hflag⟩
        · obtain ⟨r,hr,hid,hflag⟩:=hrec.2.2 id flag hk
          exact ⟨r,((hkeep r).mp hr).1,hid,hflag⟩

end SSSP.Primitives
