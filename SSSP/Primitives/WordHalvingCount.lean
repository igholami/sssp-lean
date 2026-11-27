import SSSP.Primitives.CountedStorage
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Count halving rounds using actual word shifts; count linked records by an
actual next-pointer/counter scan before using their length as a loop bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def wordHalvingCount (value : ℕ) : Comp ℕ :=
  let zero:=Comp.emit .wordCmp (decide (value=0))
  let branch:=Comp.emit .branch zero.val
  let result : Comp ℕ :=if hzero : branch.val=true then Comp.emit .wordAdd 0 else
    let half:=Comp.emit .wordShift (value/2)
    let recurse:=wordHalvingCount half.val
    let next:=Comp.emit .wordAdd (recurse.val+1)
    {val:=next.val,trace:=half.trace++recurse.trace++next.trace}
  {val:=result.val,trace:=zero.trace++branch.trace++result.trace}
termination_by value
decreasing_by
  change value/2<value
  have hn : value≠0 :=by
    intro hz
    simp only [branch,zero,Comp.emit_val,hz,decide_true] at hzero
    exact hzero True.intro
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

 theorem wordHalvingCount_le (value : ℕ) : (wordHalvingCount value).val≤value := by
  induction value using Nat.strong_induction_on with
  | h value ih =>
    rw [wordHalvingCount]
    simp only [Comp.emit_val,decide_eq_true_eq]
    by_cases hz : value=0
    · simp [hz,Comp.emit_val]
    · simp only [hz,↓reduceDIte,Comp.emit_val]
      have hlt : value/2<value :=Nat.div_lt_self (by omega) (by decide)
      have hh:=ih (value/2) hlt
      omega

 theorem wordHalvingCount_capacity (value : ℕ) : value<2^(wordHalvingCount value).val := by
  induction value using Nat.strong_induction_on with
  | h value ih =>
    rw [wordHalvingCount]
    simp only [Comp.emit_val,decide_eq_true_eq]
    by_cases hz : value=0
    · simp [hz,Comp.emit_val]
    · simp only [hz,↓reduceDIte,Comp.emit_val]
      have hlt : value/2<value :=Nat.div_lt_self (by omega) (by decide)
      have hh:=ih (value/2) hlt
      have hm:=Nat.mod_add_div value 2
      have hr:=Nat.mod_lt value (by decide : 0<2)
      rw [pow_succ]
      omega

 theorem wordHalvingCount_cost (value : ℕ) :
    (wordHalvingCount value).cost=4*(wordHalvingCount value).val+3 := by
  induction value using Nat.strong_induction_on with
  | h value ih =>
    rw [wordHalvingCount]
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    by_cases hz : value=0
    · subst value
      rfl
    · have hlt : value/2<value :=Nat.div_lt_self (by omega) (by decide)
      have hh:=ih (value/2) hlt
      simp only [hz,decide_false,Bool.false_eq_true,↓reduceDIte,List.length_append,
        Comp.emit,List.length_cons,List.length_nil]
      change 1+1+(1+(wordHalvingCount (value/2)).cost+1)=4*((wordHalvingCount (value/2)).val+1)+3
      omega

 theorem wordHalvingCount_log (value : ℕ) :
    (wordHalvingCount value).val=if value=0 then 0 else Nat.log 2 value+1 := by
  induction value using Nat.strong_induction_on with
  | h value ih =>
    rw [wordHalvingCount]
    simp only [Comp.emit_val,decide_eq_true_eq]
    by_cases hz : value=0
    · simp [hz,Comp.emit_val]
    · simp only [hz,↓reduceDIte,Comp.emit_val]
      have hlt : value/2<value :=Nat.div_lt_self (by omega) (by decide)
      rw [ih (value/2) hlt]
      by_cases hone : value=1
      · subst value
        norm_num
      · have hhalf : value/2≠0 :=by omega
        have hlog : Nat.log 2 value=Nat.log 2 (value/2)+1 :=Nat.log_of_one_lt_of_le (by decide) (by omega)
        simp only [hhalf,if_false,hlog]

end SSSP.Primitives
