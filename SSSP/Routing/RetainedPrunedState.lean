import SSSP.Routing.RetainedDijkstraState

/-! Current scalar columns for all centers of pruned Dijkstra. A timestamp
separates per-center tentative/settled values
                      global best/first-cover values
persist. The six columns are allocated once, not once per center. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedPrunedState (capacity n : ℕ) (live : List (ScalarSpan capacity)) where
  stamp : RetainedScalarArray capacity ℕ n
  settled : RetainedScalarArray capacity Bool n
  tentative : RetainedScalarArray capacity ℝ n
  bestSeen : RetainedScalarArray capacity Bool n
  best : RetainedScalarArray capacity ℝ n
  firstCenter : RetainedScalarArray capacity ℕ n
  stampOwned : ScalarArrayOwnership live stamp
  settledOwned : ScalarArrayOwnership live settled
  tentativeOwned : ScalarArrayOwnership live tentative
  bestSeenOwned : ScalarArrayOwnership live bestSeen
  bestOwned : ScalarArrayOwnership live best
  firstCenterOwned : ScalarArrayOwnership live firstCenter
  heap : CountedFibHeap n
  epoch : ℕ

namespace RetainedPrunedState
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def installNew (state : RetainedPrunedState capacity n live)
    (vertex : Fin n) (candidate : ℝ) : Comp (RetainedPrunedState capacity n live) :=by
  let falseBit:=Comp.wordEq 0 1
  let stamps:=writeRetainedScalar state.stamp state.stampOwned vertex state.epoch
  let flags:=writeRetainedScalar state.settled state.settledOwned vertex falseBit.val
  let values:=writeRetainedScalar state.tentative state.tentativeOwned vertex candidate
  let heap:=state.heap.insert ⟨candidate,vertex.val⟩ vertex
  exact ⟨{state with stamp:=stamps.val
                     stampOwned:=writeRetainedScalar_owned _ _ _ _
                     settled:=flags.val
                     settledOwned:=writeRetainedScalar_owned _ _ _ _
                     tentative:=values.val
                     tentativeOwned:=writeRetainedScalar_owned _ _ _ _
                     heap:=heap.val},falseBit.trace++stamps.trace++flags.trace++values.trace++heap.trace⟩

noncomputable def installBetter (state : RetainedPrunedState capacity n live)
    (vertex : Fin n) (candidate : ℝ) : Comp (RetainedPrunedState capacity n live) :=by
  let values:=writeRetainedScalar state.tentative state.tentativeOwned vertex candidate
  let heap:=state.heap.decreaseKey vertex ⟨candidate,vertex.val⟩
  exact ⟨{state with tentative:=values.val
                     tentativeOwned:=writeRetainedScalar_owned _ _ _ _
                     heap:=heap.val},
    values.trace++heap.trace⟩

 theorem installNew_cost (state : RetainedPrunedState capacity n live)
    (vertex : Fin n) (candidate : ℝ) :
    (state.installNew vertex candidate).cost=13+(state.heap.insert ⟨candidate,vertex.val⟩ vertex).cost :=by
  unfold installNew
  simp only [Comp.cost,List.length_append]
  change (Comp.wordEq 0 1).cost+(writeRetainedScalar _ _ _ _).cost+
    (writeRetainedScalar _ _ _ _).cost+(writeRetainedScalar _ _ _ _).cost+_=_
  rw [Comp.wordEq_cost,writeRetainedScalar_cost,writeRetainedScalar_cost,writeRetainedScalar_cost]

 theorem installBetter_cost (state : RetainedPrunedState capacity n live)
    (vertex : Fin n) (candidate : ℝ) :
    (state.installBetter vertex candidate).cost=4+(state.heap.decreaseKey vertex ⟨candidate,vertex.val⟩).cost :=by
  unfold installBetter
  simp only [Comp.cost,List.length_append]
  change (writeRetainedScalar _ _ _ _).cost+_=_
  rw [writeRetainedScalar_cost]

end RetainedPrunedState
end SSSP.Routing
