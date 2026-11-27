import SSSP.Primitives.CountedFibHeapCorrectness
import SSSP.Primitives.RetainedScalarArray
import SSSP.Model.ControlPrimitives

/-! Current scalar-column state for retained Dijkstra. Infinity is represented
by a separate reached bit; the real column contains only real registers.
Predecessors are edge-ID-plus-one words (zero denotes no predecessor). The
heap is the counted known ADT, and every raw backend operation is preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedDijkstraState (capacity n : ℕ) (live : List (ScalarSpan capacity)) where
  reached : RetainedScalarArray capacity Bool n
  settled : RetainedScalarArray capacity Bool n
  distance : RetainedScalarArray capacity ℝ n
  predecessor : RetainedScalarArray capacity ℕ n
  reachedOwned : ScalarArrayOwnership live reached
  settledOwned : ScalarArrayOwnership live settled
  distanceOwned : ScalarArrayOwnership live distance
  predecessorOwned : ScalarArrayOwnership live predecessor
  separate : [predecessor.span,distance.span,settled.span,reached.span].Pairwise ScalarSpan.Disjoint
  heap : CountedFibHeap n

namespace RetainedDijkstraState
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

/-- Improve an existing queue entry. The candidate was returned by the
caller's real addition; this body writes it and the actual predecessor code. -/
noncomputable def installBetter {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) : Comp (RetainedDijkstraState capacity n live) :=by
  let distance:=writeRetainedScalar state.distance state.distanceOwned vertex candidate
  let code:=Comp.wordAdd edge.val 1
  let predecessor:=writeRetainedScalar state.predecessor state.predecessorOwned vertex code.val
  let heap:=state.heap.decreaseKey vertex ⟨candidate,vertex.val⟩
  let out : RetainedDijkstraState capacity n live := {
    state with
    distance:=distance.val
    predecessor:=predecessor.val
    distanceOwned:=writeRetainedScalar_owned _ _ _ _
    predecessorOwned:=writeRetainedScalar_owned _ _ _ _
    heap:=heap.val
    separate:=by simpa only [distance,predecessor,writeRetainedScalar_span] using state.separate }
  exact ⟨out,distance.trace++code.trace++predecessor.trace++heap.trace⟩

noncomputable def installFirst {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) : Comp (RetainedDijkstraState capacity n live) :=by
  let reached:=writeRetainedScalar state.reached state.reachedOwned vertex true
  let distance:=writeRetainedScalar state.distance state.distanceOwned vertex candidate
  let code:=Comp.wordAdd edge.val 1
  let predecessor:=writeRetainedScalar state.predecessor state.predecessorOwned vertex code.val
  let heap:=state.heap.insert ⟨candidate,vertex.val⟩ vertex
  let out : RetainedDijkstraState capacity n live := {
    state with
    reached:=reached.val
    distance:=distance.val
    predecessor:=predecessor.val
    reachedOwned:=writeRetainedScalar_owned _ _ _ _
    distanceOwned:=writeRetainedScalar_owned _ _ _ _
    predecessorOwned:=writeRetainedScalar_owned _ _ _ _
    heap:=heap.val
    separate:=by simpa only [reached,distance,predecessor,writeRetainedScalar_span] using state.separate }
  exact ⟨out,reached.trace++distance.trace++code.trace++predecessor.trace++heap.trace⟩

 theorem installBetter_cost {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) :
    (state.installBetter vertex edge candidate).cost=
      (state.heap.decreaseKey vertex ⟨candidate,vertex.val⟩).cost+9 :=by
  unfold installBetter
  simp only [Comp.cost,List.length_append]
  change (writeRetainedScalar _ _ _ _).cost+(Comp.wordAdd edge.val 1).cost+
    (writeRetainedScalar _ _ _ _).cost+_=_
  rw [writeRetainedScalar_cost,Comp.wordAdd_cost,writeRetainedScalar_cost]
  omega

 theorem installFirst_cost {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) :
    (state.installFirst vertex edge candidate).cost=
      (state.heap.insert ⟨candidate,vertex.val⟩ vertex).cost+13 :=by
  unfold installFirst
  simp only [Comp.cost,List.length_append]
  change (writeRetainedScalar _ _ _ _).cost+(writeRetainedScalar _ _ _ _).cost+
    (Comp.wordAdd edge.val 1).cost+(writeRetainedScalar _ _ _ _).cost+_=_
  rw [writeRetainedScalar_cost,writeRetainedScalar_cost,Comp.wordAdd_cost,writeRetainedScalar_cost]
  omega

 theorem installBetter_amortized {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ)
    (lowers : ∀old,(old,vertex)∈state.heap.logicalView.entries→
      (⟨candidate,vertex.val⟩ : EdgeKey)≤old) :
    (state.installBetter vertex edge candidate).cost+
        fibonacciHeapOverhead*(8*(state.installBetter vertex edge candidate).val.heap.potential)≤
      fibonacciHeapOverhead*(8*state.heap.potential+40)+9 :=by
  have bound:=state.heap.decreaseKey_amortized_logical vertex ⟨candidate,vertex.val⟩ lowers
  rw [installBetter_cost]
  change _+9+fibonacciHeapOverhead*(8*(state.heap.decreaseKey vertex ⟨candidate,vertex.val⟩).val.potential)≤_
  omega

 theorem installFirst_amortized {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) :
    (state.installFirst vertex edge candidate).cost+
        fibonacciHeapOverhead*(8*(state.installFirst vertex edge candidate).val.heap.potential)≤
      fibonacciHeapOverhead*(8*state.heap.potential+12)+13 :=by
  have bound:=state.heap.insert_amortized ⟨candidate,vertex.val⟩ vertex
  rw [installFirst_cost]
  change _+13+fibonacciHeapOverhead*(8*(state.heap.insert ⟨candidate,vertex.val⟩ vertex).val.potential)≤_
  omega

/-- Only a mathematical invariant: each heap label agrees with the actual
real column. It supplies no runtime label lookup or extra stored state. -/
def HeapWeightsAgree (state : RetainedDijkstraState capacity n live) : Prop :=
  ∀key vertex,(key,vertex)∈state.heap.logicalView.entries→
    key.weight=(readRetainedScalar state.distance state.distanceOwned vertex).val

 theorem key_lowers (state : RetainedDijkstraState capacity n live) (consistent : state.HeapWeightsAgree)
    (vertex : Fin n) (candidate : ℝ)
    (improves : candidate<(readRetainedScalar state.distance state.distanceOwned vertex).val) :
    ∀old,(old,vertex)∈state.heap.logicalView.entries→(⟨candidate,vertex.val⟩ : EdgeKey)≤old :=by
  intro old member
  change candidate<old.weight ∨ _
  exact Or.inl (by rw [consistent old vertex member];exact improves)

 theorem installBetter_distance {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) (query : Fin n) :
    (state.installBetter vertex edge candidate).val.distance.cells[query.val]'(by
      rw [(state.installBetter vertex edge candidate).val.distance.size_eq];exact query.isLt)=
      if vertex=query then candidate else state.distance.cells[query.val]'(by rw [state.distance.size_eq];exact query.isLt) :=
  writeRetainedScalar_at state.distance state.distanceOwned vertex query candidate

 theorem installFirst_distance {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) (query : Fin n) :
    (state.installFirst vertex edge candidate).val.distance.cells[query.val]'(by
      rw [(state.installFirst vertex edge candidate).val.distance.size_eq];exact query.isLt)=
      if vertex=query then candidate else state.distance.cells[query.val]'(by rw [state.distance.size_eq];exact query.isLt) :=
  writeRetainedScalar_at state.distance state.distanceOwned vertex query candidate

 theorem installFirst_reached {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) (query : Fin n) :
    (state.installFirst vertex edge candidate).val.reached.cells[query.val]'(by
      rw [(state.installFirst vertex edge candidate).val.reached.size_eq];exact query.isLt)=
      if vertex=query then true else state.reached.cells[query.val]'(by rw [state.reached.size_eq];exact query.isLt) :=
  writeRetainedScalar_at state.reached state.reachedOwned vertex query true

end RetainedDijkstraState
end SSSP.Routing
