import SSSP.Routing.RetainedPrunedState
import Mathlib.Tactic.FailIfNoProgress

/-! Timestamped, radius-limited relaxation on current owned scalar columns.
Every radius/timestamp/settled/improvement decision consumes its computed bit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.RetainedPrunedState
open SSSP.Model SSSP.Primitives
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def relax (state : RetainedPrunedState capacity n live)
    (vertex : Fin n) (distance weight radius : ℝ) : Comp (RetainedPrunedState capacity n live) :=
  (Comp.realAdd distance weight).bind fun candidate=>
  (Comp.realLe candidate radius).bind fun within=>
  (Comp.branchValue within).bind fun accepted=>
    if accepted then
      (readRetainedScalar state.stamp state.stampOwned vertex).bind fun stamp=>
      (Comp.wordEq stamp state.epoch).bind fun current=>
      (Comp.branchValue current).bind fun thisEpoch=>
        if thisEpoch then
          (readRetainedScalar state.settled state.settledOwned vertex).bind fun settled=>
          (Comp.branchValue settled).bind fun done=>
            if done then Comp.pure state else
              (readRetainedScalar state.tentative state.tentativeOwned vertex).bind fun old=>
              (Comp.realLt candidate old).bind fun less=>
              (Comp.branchValue less).bind fun improves=>
                if improves then Comp.invoke fun _=>state.installBetter vertex candidate
                else Comp.pure state
        else Comp.invoke fun _=>state.installNew vertex candidate
    else Comp.pure state

 theorem relax_cost (state : RetainedPrunedState capacity n live)
    (vertex : Fin n) (distance weight radius : ℝ) :
    (state.relax vertex distance weight radius).cost=
      if (Comp.realLe (distance+weight) radius).val then
        if (Comp.wordEq (readRetainedScalar state.stamp state.stampOwned vertex).val state.epoch).val then
          if (readRetainedScalar state.settled state.settledOwned vertex).val then 14 else
            if (Comp.realLt (distance+weight)
                (readRetainedScalar state.tentative state.tentativeOwned vertex).val).val then
              21+(state.installBetter vertex (distance+weight)).cost
            else 20
        else 10+(state.installNew vertex (distance+weight)).cost
      else 3 :=by
  unfold relax
  repeat' first
    | split_ifs
    | fail_if_no_progress simp_all only [Comp.bind_cost',Comp.bind_val',Comp.realAdd_val,Comp.realAdd_cost,
        Comp.realLe_cost,Comp.branchValue_cost,Comp.branchValue_val,readRetainedScalar_cost,
        Comp.wordEq_cost,Comp.realLt_cost,Comp.invoke_cost,Comp.pure_cost,↓reduceIte,Bool.false_eq_true]
  all_goals omega

 theorem relax_val (state : RetainedPrunedState capacity n live)
    (vertex : Fin n) (distance weight radius : ℝ) :
    (state.relax vertex distance weight radius).val=
      if (Comp.realLe (distance+weight) radius).val then
        if (Comp.wordEq (readRetainedScalar state.stamp state.stampOwned vertex).val state.epoch).val then
          if (readRetainedScalar state.settled state.settledOwned vertex).val then state else
            if (Comp.realLt (distance+weight)
                (readRetainedScalar state.tentative state.tentativeOwned vertex).val).val then
              (state.installBetter vertex (distance+weight)).val
            else state
        else (state.installNew vertex (distance+weight)).val
      else state :=by
  unfold relax
  repeat' first
    | split_ifs
    | fail_if_no_progress simp_all only [Comp.bind_val',Comp.realAdd_val,Comp.branchValue_val,
        Comp.invoke_val,Comp.pure_val,↓reduceIte,Bool.false_eq_true]
end SSSP.Routing.RetainedPrunedState
