import SSSP.Routing.RetainedRealRunMerge
import SSSP.Routing.RetainedRealMergeFront

/-! Prefix correctness of the actual forward merge. The pending-list
condition is erased specification evidence, never an input traversal. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem mergeRealRuns_correct {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (sourceOwned : ScalarArrayOwnership live source)
    (readWeight : Fin n → Comp ℝ) (left mid right stop dest : ℕ)
    (leftBound : left≤mid) (midBound : mid≤right) (rightBound : right≤stop) (stopBound : stop≤n)
    (remainingEq : dest+(mid-left)+(stop-right)=stop)
    (target : RetainedScalarArray capacity (Fin n) n) (targetOwned : ScalarArrayOwnership live target)
    (apart : source.span.Disjoint target.span) (spec : ℕ → Fin n)
    (old : ∀i : Fin n,i.val<dest → target.cells[i.val]'(by rw [target.size_eq];exact i.isLt)=spec i.val)
    (pending : ∀j,j<(mid-left)+(stop-right) → 
      (realMergedSlices source readWeight left mid right stop)[j]?=some (spec (dest+j))) :
    let result:=(mergeRealRuns source sourceOwned readWeight left mid right stop dest leftBound midBound rightBound stopBound
      remainingEq target targetOwned apart).val.val
    ∀i : Fin n,i.val<stop → result.cells[i.val]'(by rw [result.size_eq];exact i.isLt)=spec i.val :=by
  by_cases done : dest=stop
  · rw [mergeRealRuns]
    simp only [Comp.emit_val,done,decide_true,↓reduceDIte,Comp.pure_val]
    exact fun i hi=>old i (by omega)
  · have destLess : dest<stop :=by omega
    have nonempty : left<mid ∨right<stop :=by omega
    let choice:=Comp.invoke fun _=>chooseRealMergeHead source sourceOwned readWeight left mid right stop
      leftBound midBound rightBound stopBound nonempty
    let written:=writeRetainedScalar target targetOwned (⟨dest,by omega⟩ : Fin n) choice.val.row
    have front : realMergedSlices source readWeight left mid right stop=
        choice.val.row::realMergedSlices source readWeight choice.val.nextLeft mid choice.val.nextRight stop :=by
      simpa only [choice,Comp.invoke_val] using
        chooseRealMergeHead_front source sourceOwned readWeight left mid right stop leftBound midBound rightBound stopBound nonempty
    have head:=pending 0 (by omega)
    rw [front,List.getElem?_cons_zero] at head
    simp only [Nat.add_zero,Option.some.injEq] at head
    have nextRemaining : dest+1+(mid-choice.val.nextLeft)+(stop-choice.val.nextRight)=stop :=by
      have progress:=choice.val.progress
      omega
    have nextOld : ∀i : Fin n,i.val<dest+1 → written.val.cells[i.val]'
        (by rw [written.val.size_eq];exact i.isLt)=spec i.val :=by
      intro i prior
      simp only [written,writeRetainedScalar_cells,Array.getElem_set]
      by_cases same : dest=i.val
      · simp only [same,↓reduceIte]
        simpa only [same] using head
      · have before : i.val<dest :=by omega
        simpa only [same,Ne.symm same,↓reduceIte] using old i before
    have nextPending : ∀j,j<(mid-choice.val.nextLeft)+(stop-choice.val.nextRight) → 
        (realMergedSlices source readWeight choice.val.nextLeft mid choice.val.nextRight stop)[j]?=
          some (spec ((dest+1)+j)) :=by
      intro j bound
      have progress:=choice.val.progress
      have prior:=pending (j+1) (by omega)
      rw [front,List.getElem?_cons_succ] at prior
      simpa only [Nat.add_assoc,Nat.add_comm j 1] using prior
    have tail:=mergeRealRuns_correct source sourceOwned readWeight choice.val.nextLeft mid choice.val.nextRight stop (dest+1)
      choice.val.left_bounds.2 (midBound.trans choice.val.right_bounds.1) choice.val.right_bounds.2 stopBound
      nextRemaining written.val (writeRetainedScalar_owned _ _ _ _)
      (by rw [writeRetainedScalar_span];exact apart) spec nextOld nextPending
    rw [mergeRealRuns]
    simp only [Comp.emit_val,done,decide_false,Bool.false_eq_true,↓reduceDIte]
    dsimp only [choice,written] at tail
    simpa only [Comp.invoke_val] using tail
termination_by (mid-left)+(stop-right)
decreasing_by
  have progress:=choice.val.progress
  dsimp only [choice] at progress
  omega

end SSSP.Routing
