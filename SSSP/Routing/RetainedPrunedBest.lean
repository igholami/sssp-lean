import SSSP.Routing.RetainedPrunedState

/-! Global best-distance and first-cover stores. A successful record minimum
updates actual scalar columns; assigning a center consumes the zero-sentinel
comparison, so later centers cannot overwrite an earlier assignment. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.RetainedPrunedState
open SSSP.Model SSSP.Primitives
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def writeBest (state : RetainedPrunedState capacity n live)
    (vertex center : Fin n) (distance : ℝ) : Comp (RetainedPrunedState capacity n live) :=by
  let trueBit:=Comp.wordEq 0 0
  let seen:=writeRetainedScalar state.bestSeen state.bestSeenOwned vertex trueBit.val
  let best:=writeRetainedScalar state.best state.bestOwned vertex distance
  let oldCenter:=readRetainedScalar state.firstCenter state.firstCenterOwned vertex
  let comparison:=Comp.wordEq oldCenter.val 0
  let branch:=Comp.branchValue comparison.val
  let out : Comp (RetainedPrunedState capacity n live):=if branch.val then
    let code:=Comp.wordAdd center.val 1
    let labeled:=writeRetainedScalar state.firstCenter state.firstCenterOwned vertex code.val
    ⟨{state with
        bestSeen:=seen.val
        bestSeenOwned:=writeRetainedScalar_owned _ _ _ _
        best:=best.val
        bestOwned:=writeRetainedScalar_owned _ _ _ _
        firstCenter:=labeled.val
        firstCenterOwned:=writeRetainedScalar_owned _ _ _ _},code.trace++labeled.trace⟩
  else Comp.pure {state with
    bestSeen:=seen.val
    bestSeenOwned:=writeRetainedScalar_owned _ _ _ _
    best:=best.val
    bestOwned:=writeRetainedScalar_owned _ _ _ _}
  exact ⟨out.val,trueBit.trace++seen.trace++best.trace++oldCenter.trace++comparison.trace++branch.trace++out.trace⟩

noncomputable def testAndRecordBest (state : RetainedPrunedState capacity n live)
    (vertex center : Fin n) (distance : ℝ) : Comp (Bool×RetainedPrunedState capacity n live) :=
  (readRetainedScalar state.bestSeen state.bestSeenOwned vertex).bind fun seen=>
  (Comp.branchValue seen).bind fun finite=>
  (if finite then
      (readRetainedScalar state.best state.bestOwned vertex).bind fun old=>Comp.realLt distance old
    else Comp.wordEq 0 0).bind fun improves=>
  (Comp.branchValue improves).bind fun accepted=>
    if accepted then
      (Comp.invoke fun _=>state.writeBest vertex center distance).bind fun updated=>Comp.pure (accepted,updated)
    else Comp.pure (accepted,state)

 theorem writeBest_cost (state : RetainedPrunedState capacity n live)
    (vertex center : Fin n) (distance : ℝ) :
    (state.writeBest vertex center distance).cost=
      15+if (Comp.wordEq (readRetainedScalar state.firstCenter state.firstCenterOwned vertex).val 0).val then 5 else 0 :=by
  by_cases first : (Comp.wordEq (readRetainedScalar state.firstCenter state.firstCenterOwned vertex).val 0).val=true
  all_goals
    simp only [writeBest,Comp.branchValue_val,first,Bool.false_eq_true,↓reduceIte]
    simp only [Comp.cost,List.length_append]
    have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
    simp only [asCost,Comp.wordEq_cost,writeRetainedScalar_cost,readRetainedScalar_cost,
      Comp.branchValue_cost,Comp.wordAdd_cost,Comp.pure_cost] <;> omega

 theorem writeBest_cost_le (state : RetainedPrunedState capacity n live)
    (vertex center : Fin n) (distance : ℝ) : (state.writeBest vertex center distance).cost≤20 :=by
  rw [writeBest_cost]
  split_ifs <;>omega

 theorem testAndRecordBest_cost_le (state : RetainedPrunedState capacity n live)
    (vertex center : Fin n) (distance : ℝ) : (state.testAndRecordBest vertex center distance).cost≤32 :=by
  have bound:=state.writeBest_cost_le vertex center distance
  unfold testAndRecordBest
  simp only [Comp.bind_cost',Comp.bind_val',Comp.branchValue_val,Comp.branchValue_cost,readRetainedScalar_cost]
  by_cases finite : (readRetainedScalar state.bestSeen state.bestSeenOwned vertex).val=true
  all_goals
    simp only [finite,↓reduceIte,Comp.bind_cost',Comp.bind_val',readRetainedScalar_cost,
      Comp.realLt_cost,Comp.wordEq_cost,Comp.wordEq_val,Comp.branchValue_cost,Comp.branchValue_val,
      Comp.invoke_cost,Comp.pure_cost]
    split_ifs <;> simp only [Comp.bind_cost',Comp.invoke_cost,Comp.pure_cost,
      readRetainedScalar_cost,Comp.realLt_cost,Comp.wordEq_cost] <;> omega

end SSSP.Routing.RetainedPrunedState
