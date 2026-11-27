import SSSP.Routing.RetainedRealMergeChoice

/-! Forward merge into a disjoint retained destination. The remaining-size
expression is used exclusively for termination/cost proofs. The actual stop
test consumes the destination cursor and the cached run-end register. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def mergeRealRuns {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (sourceOwned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (left mid right stop dest : ℕ)
    (leftBound : left≤mid) (midBound : mid≤right) (rightBound : right≤stop) (stopBound : stop≤n)
    (remainingEq : dest+(mid-left)+(stop-right)=stop)
    (target : RetainedScalarArray capacity (Fin n) n) (targetOwned : ScalarArrayOwnership live target)
    (apart : source.span.Disjoint target.span) :
    Comp {next : RetainedScalarArray capacity (Fin n) n // next.span=target.span} :=by
  let tested:=Comp.emit .wordCmp (decide (dest=stop))
  let branch:=Comp.emit .branch tested.val
  let run : Comp {next : RetainedScalarArray capacity (Fin n) n // next.span=target.span} :=
    if done : branch.val=true then Comp.pure ⟨target,rfl⟩ else by
      have destLess : dest<stop :=by
        have ne : dest≠stop :=by intro eq;apply done;simp only [branch,tested,Comp.emit_val,eq,decide_true]
        omega
      have nonempty : left<mid ∨right<stop :=by omega
      let choice:=Comp.invoke fun _=>chooseRealMergeHead source sourceOwned readWeight left mid right stop
        leftBound midBound rightBound stopBound nonempty
      let written:=writeRetainedScalar target targetOwned ⟨dest,by omega⟩ choice.val.row
      let nextDest:=Comp.emit .wordAdd (dest+1)
      have nextRemaining : nextDest.val+(mid-choice.val.nextLeft)+(stop-choice.val.nextRight)=stop :=by
        have progress:=choice.val.progress
        change dest+1+(mid-choice.val.nextLeft)+(stop-choice.val.nextRight)=stop
        omega
      let rest:=mergeRealRuns source sourceOwned readWeight choice.val.nextLeft mid choice.val.nextRight stop nextDest.val
        choice.val.left_bounds.2 (midBound.trans choice.val.right_bounds.1) choice.val.right_bounds.2 stopBound
        nextRemaining written.val (writeRetainedScalar_owned _ _ _ _)
        (by rw [writeRetainedScalar_span];exact apart)
      exact ⟨⟨rest.val.val,rest.val.property.trans (writeRetainedScalar_span target targetOwned _ _)⟩,
        choice.trace++written.trace++nextDest.trace++[Op.call]++rest.trace⟩
  exact ⟨run.val,tested.trace++branch.trace++run.trace⟩
termination_by (mid-left)+(stop-right)
decreasing_by
  have progress:=choice.val.progress
  dsimp only [choice] at progress
  omega

end SSSP.Routing
