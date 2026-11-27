import SSSP.Routing.RetainedDijkstraState

/-! Actual Dijkstra edge relaxation. The settled/reached bits and old label
are loaded from retained scalar columns. Returned comparison/branch bits
select the operation; candidate distances come from the executed addition. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RetainedDijkstraState
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def relaxEdge {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (fromDistance weight : ℝ) : Comp (RetainedDijkstraState capacity n live) :=by
  let settled:=readRetainedScalar state.settled state.settledOwned vertex
  let settledBranch:=Comp.emit .branch settled.val
  let run : Comp (RetainedDijkstraState capacity n live) :=if settledBranch.val then Comp.pure state else
    let candidate:=Comp.realAdd fromDistance weight
    let reached:=readRetainedScalar state.reached state.reachedOwned vertex
    let reachedBranch:=Comp.emit .branch reached.val
    let result : Comp (RetainedDijkstraState capacity n live) :=if reachedBranch.val then
      let old:=readRetainedScalar state.distance state.distanceOwned vertex
      let compare:=Comp.realLt candidate.val old.val
      let branch:=Comp.emit .branch compare.val
      let changed:=if branch.val then Comp.invoke fun _=>state.installBetter vertex edge candidate.val else Comp.pure state
      ⟨changed.val,old.trace++compare.trace++branch.trace++changed.trace⟩
    else
      Comp.invoke fun _=>state.installFirst vertex edge candidate.val
    ⟨result.val,candidate.trace++reached.trace++reachedBranch.trace++result.trace⟩
  exact ⟨run.val,settled.trace++settledBranch.trace++run.trace⟩

 theorem relaxEdge_cost_cases {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (fromDistance weight : ℝ) :
    (state.relaxEdge vertex edge fromDistance weight).cost=
      if (readRetainedScalar state.settled state.settledOwned vertex).val then 5 else
      if (readRetainedScalar state.reached state.reachedOwned vertex).val then
        if (Comp.realLt (fromDistance+weight) (readRetainedScalar state.distance state.distanceOwned vertex).val).val then
          18+(state.installBetter vertex edge (fromDistance+weight)).cost
        else 17
      else 12+(state.installFirst vertex edge (fromDistance+weight)).cost :=by
  unfold relaxEdge
  dsimp only [Comp.emit,Comp.realAdd]
  split_ifs <;>
    simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,
      Comp.realLt,Comp.emit,Comp.pure,readRetainedScalar] <;> omega

 theorem relaxEdge_val {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (fromDistance weight : ℝ) :
    (state.relaxEdge vertex edge fromDistance weight).val=
      if (readRetainedScalar state.settled state.settledOwned vertex).val then state else
      if (readRetainedScalar state.reached state.reachedOwned vertex).val then
        if (Comp.realLt (fromDistance+weight) (readRetainedScalar state.distance state.distanceOwned vertex).val).val then
          (state.installBetter vertex edge (fromDistance+weight)).val
        else state
      else (state.installFirst vertex edge (fromDistance+weight)).val :=by
  unfold relaxEdge
  dsimp only [Comp.emit,Comp.realAdd]
  split_ifs <;>rfl

 theorem relaxEdge_amortized {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (fromDistance weight : ℝ) (consistent : state.HeapWeightsAgree) :
    (state.relaxEdge vertex edge fromDistance weight).cost+
      fibonacciHeapOverhead*(8*(state.relaxEdge vertex edge fromDistance weight).val.heap.potential)≤
        fibonacciHeapOverhead*(8*state.heap.potential+40)+28 :=by
  rw [relaxEdge_cost_cases,relaxEdge_val]
  split_ifs with settled reached improves
  · nlinarith
  · have strict : fromDistance+weight<(readRetainedScalar state.distance state.distanceOwned vertex).val :=
      of_decide_eq_true improves
    have bound:=state.installBetter_amortized vertex edge (fromDistance+weight) (state.key_lowers consistent vertex _ strict)
    omega
  · nlinarith
  · have bound:=state.installFirst_amortized vertex edge (fromDistance+weight)
    nlinarith

end RetainedDijkstraState
end SSSP.Routing
