import SSSP.Primitives.RetainedEulerAdvance
import SSSP.Primitives.RetainedEulerRetreat

/-! One explicit DFS loop step. All decisions consume returned word tests;
all output words come from actual stack/head/link reads. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedEulerState
open SSSP.Model
variable {capacity n total : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {childBefore : ScalarArena capacity} {childLive : List (ScalarSpan capacity)}
    {forest : RootedForest n} {children : RetainedChildLists parents childBefore childLive}
    {expected : List ℕ} {live : List (ScalarSpan capacity)} {outputSpan : ScalarSpan capacity}

@[inline] noncomputable def step
    (length : expected.length=total)
    (childCorrect : ∀v : Fin n,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (state : RetainedEulerState (total:=total) forest children expected live outputSpan) :
    Comp (Comp.CertifiedStep (β:=RetainedEulerOutput (total:=total) expected live outputSpan)
      (fun after before : RetainedEulerState (total:=total) forest children expected live outputSpan=>after.measure<before.measure) state) :=by
  let guard:=Comp.wordZeroGuard state.stack.nodes.written
  let run : Comp (Comp.CertifiedStep (β:=RetainedEulerOutput (total:=total) expected live outputSpan)
      (fun after before : RetainedEulerState (total:=total) forest children expected live outputSpan=>after.measure<before.measure) state):=if stopped : guard.val.val=true then by
      have empty : state.stack.height=0 :=of_decide_eq_true (by rw [←guard.val.property];exact stopped)
      exact Comp.pure (Comp.CertifiedStep.done (state.finish empty length))
    else by
      have positive : 0<state.stack.height :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply stopped
        rw [guard.val.property]
        change decide (state.stack.height=0)=true
        exact decide_eq_true zero
      let pointer:=state.stack.topLink positive
      let tested:=Comp.wordEq pointer.val n
      let branch:=Comp.branchValue tested.val
      let body : Comp (Comp.CertifiedStep (β:=RetainedEulerOutput (total:=total) expected live outputSpan)
      (fun after before : RetainedEulerState (total:=total) forest children expected live outputSpan=>after.measure<before.measure) state):=if last : branch.val=true then by
          have endpoint : (state.stack.topLink positive).val=n :=of_decide_eq_true last
          exact state.retreat length positive endpoint
        else by
          have notEnd : pointer.val≠n :=by
            intro same
            apply last
            change decide (pointer.val=n)=true
            exact decide_eq_true same
          have bounded:=state.stack.topLink_le positive
          have inside : pointer.val<n :=by change pointer.val≤n at bounded;omega
          let child : Fin n:=⟨pointer.val,inside⟩
          let advanced:=state.descend length childCorrect positive child rfl
          exact {val:=Comp.CertifiedStep.next advanced.val.val advanced.val.property,trace:=advanced.trace}
      exact {val:=body.val,trace:=pointer.trace++tested.trace++branch.trace++body.trace}
  exact {val:=run.val,trace:=guard.trace++run.trace}

theorem step_cost
    (length : expected.length=total)
    (childCorrect : ∀v : Fin n,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (state : RetainedEulerState (total:=total) forest children expected live outputSpan) :
    (step length childCorrect state).cost≤38 :=by
  have retreatBound : ∀positive endpoint,(state.retreat length positive endpoint).cost≤23 :=by
    intro positive endpoint
    exact state.retreat_cost length positive endpoint
  unfold step
  dsimp only
  split_ifs
  all_goals
    simp only [Comp.cost,List.length_append]
    have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
    simp only [asCost,Comp.wordZeroGuard_cost,Comp.wordEq_cost,Comp.branchValue_cost,
      RetainedTraversalStack.topLink_cost,Comp.pure_cost,descend_cost]
    grind only

theorem step_empty_cost
    (length : expected.length=total)
    (childCorrect : ∀v : Fin n,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (state : RetainedEulerState (total:=total) forest children expected live outputSpan)
    (empty : state.stack.height=0) : (step length childCorrect state).cost=2 :=by
  unfold step
  dsimp only
  have same : state.stack.nodes.written=0 :=empty
  simp only [Comp.wordZeroGuard_val,same,decide_true,↓reduceDIte,Comp.cost,List.length_append]
  rfl

theorem height_le_measure (state : RetainedEulerState (total:=total) forest children expected live outputSpan) :
    state.stack.height≤state.measure :=by
  simp only [measure,RetainedEulerZipper.measure,List.length_reverse,RetainedTraversalStack.frames_length]
  omega
end SSSP.Primitives.RetainedEulerState
