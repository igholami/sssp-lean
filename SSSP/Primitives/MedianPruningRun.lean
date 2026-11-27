import SSSP.Primitives.MedianPruningCorrectness
import SSSP.Primitives.WordHalvingCount

/-! Compute the median-pruning depth by an actual count/shift scan. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def runMedianPruning {n : ℕ} (test : ℝ →Comp Bool) (records : List (MedianRecord n)) :
    Comp (List (Fin n×Bool)) :=
  let count:=countStoredList records
  let fuel:=wordHalvingCount count.val
  let result:=medianPruneClassify test fuel.val records
  {val:=result.val,trace:=count.trace++fuel.trace++result.trace}

theorem runMedianPruning_cost {n : ℕ} (test : ℝ →Comp Bool) (charge : ℕ)
    (htest : ∀x,(test x).cost≤charge) (records : List (MedianRecord n)) :
    (runMedianPruning test records).cost≤1110*records.length+
      (Nat.log 2 records.length+1)*charge+6 := by
  let count:=countStoredList records
  let fuel:=wordHalvingCount count.val
  let result:=medianPruneClassify test fuel.val records
  have hc : count.val=records.length :=by simp only [count,countStoredList_val,Nat.zero_add]
  have hcc : count.cost=6*records.length+3 :=countStoredList_cost records
  have hf:=wordHalvingCount_cost count.val
  change fuel.cost=4*fuel.val+3 at hf
  have hfl : fuel.val≤records.length :=by
    change (wordHalvingCount count.val).val≤_
    rw [hc]
    exact wordHalvingCount_le _
  have hfg : fuel.val≤Nat.log 2 records.length+1 :=by
    change (wordHalvingCount count.val).val≤_
    rw [hc,wordHalvingCount_log]
    split_ifs <;> omega
  have hr:=medianPruneClassify_cost test charge htest fuel.val records
  change result.cost≤_ at hr
  have hm:=Nat.mul_le_mul_right charge hfg
  unfold runMedianPruning
  simp only [Comp.cost,List.length_append]
  change count.cost+fuel.cost+result.cost≤_
  omega

theorem runMedianPruning_correct {n : ℕ} (test : ℝ →Comp Bool) (predicate : ℝ →Prop)
    (htest : ∀x,(test x).val=decide (predicate x)) (hmono : Monotone predicate)
    (records : List (MedianRecord n)) :
    let output:=(runMedianPruning test records).val
    (output.map Prod.fst).Perm (records.map Prod.snd) ∧
    (∀r∈records,(r.2,decide (predicate r.1))∈output) ∧
    (∀id flag,(id,flag)∈output →∃r∈records,r.2=id ∧flag=decide (predicate r.1)) := by
  have hc : (countStoredList records).val=records.length :=by simp only [countStoredList_val,Nat.zero_add]
  have hf : records.length<2^(wordHalvingCount (countStoredList records).val).val :=by
    calc records.length=(countStoredList records).val :=hc.symm
         _ <2^(wordHalvingCount (countStoredList records).val).val :=wordHalvingCount_capacity _
  exact medianPruneClassify_correct test predicate htest hmono _ records hf

end SSSP.Primitives
