import SSSP.Routing.RetainedRealRunMerge

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem mergeRealRuns_cost {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (sourceOwned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (left mid right stop dest : ℕ)
    (leftBound : left≤mid) (midBound : mid≤right) (rightBound : right≤stop) (stopBound : stop≤n)
    (remainingEq : dest+(mid-left)+(stop-right)=stop)
    (target : RetainedScalarArray capacity (Fin n) n) (targetOwned : ScalarArrayOwnership live target)
    (apart : source.span.Disjoint target.span) (B : ℕ) (body : ∀row,(readWeight row).cost≤B) :
    (mergeRealRuns source sourceOwned readWeight left mid right stop dest leftBound midBound rightBound stopBound
      remainingEq target targetOwned apart).cost≤(2*B+26)*((mid-left)+(stop-right))+2 :=by
  by_cases done : dest=stop
  · rw [mergeRealRuns]
    simp only [Comp.emit_val,done,decide_true,↓reduceDIte,Comp.cost,List.length_append,Comp.emit,
      List.length_cons,List.length_nil,Comp.pure]
    omega
  · have destLess : dest<stop :=by omega
    have nonempty : left<mid ∨right<stop :=by omega
    let choice:=Comp.invoke fun _=>chooseRealMergeHead source sourceOwned readWeight left mid right stop
      leftBound midBound rightBound stopBound nonempty
    let written:=writeRetainedScalar target targetOwned (⟨dest,by omega⟩ : Fin n) choice.val.row
    have nextRemaining : dest+1+(mid-choice.val.nextLeft)+(stop-choice.val.nextRight)=stop :=by
      have progress:=choice.val.progress
      omega
    have tail:=mergeRealRuns_cost source sourceOwned readWeight choice.val.nextLeft mid choice.val.nextRight stop (dest+1)
      choice.val.left_bounds.2 (midBound.trans choice.val.right_bounds.1) choice.val.right_bounds.2 stopBound
      nextRemaining written.val (writeRetainedScalar_owned _ _ _ _)
      (by rw [writeRetainedScalar_span];exact apart) B body
    have selected:=chooseRealMergeHead_cost source sourceOwned readWeight left mid right stop
      leftBound midBound rightBound stopBound nonempty B body
    have stored:=writeRetainedScalar_cost target targetOwned (⟨dest,by omega⟩ : Fin n) choice.val.row
    have progress:=choice.val.progress
    rw [mergeRealRuns]
    simp only [Comp.emit_val,done,decide_false,Bool.false_eq_true,↓reduceDIte]
    rw [←progress,Nat.mul_add,Nat.mul_one]
    dsimp only [choice,written] at tail stored
    dsimp only [choice]
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,Comp.invoke_trace,Comp.invoke_val]
    simp only [Comp.cost,Comp.invoke_val] at tail selected stored
    omega
termination_by (mid-left)+(stop-right)
decreasing_by
  have progress:=choice.val.progress
  dsimp only [choice] at progress
  omega

end SSSP.Routing
