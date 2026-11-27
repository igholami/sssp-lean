import SSSP.Routing.RetainedDijkstraState
import SSSP.Primitives.CountedFibHeapExtract

/-! Direct extraction of the counted heap's returned payload, followed by the
actual settled-bit write. Nonemptiness is an erased certificate from the
caller's charged size guard, never a semantic minimum construction. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RetainedDijkstraState
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def extractReady (state : RetainedDijkstraState capacity n live) (nonempty : state.heap.sizeWord≠0) :
    Comp (EdgeKey×Fin n×RetainedDijkstraState capacity n live) :=by
  let extracted:=state.heap.extractNonempty nonempty
  let settled:=writeRetainedScalar state.settled state.settledOwned extracted.val.2.1 true
  let current : RetainedDijkstraState capacity n live := {
    state with
    heap:=extracted.val.2.2
    settled:=settled.val
    settledOwned:=writeRetainedScalar_owned _ _ _ _
    separate:=by simpa only [settled,writeRetainedScalar_span] using state.separate }
  exact ⟨(extracted.val.1,extracted.val.2.1,current),extracted.trace++settled.trace⟩

 theorem extractReady_cost (state : RetainedDijkstraState capacity n live) (nonempty : state.heap.sizeWord≠0) :
    (state.extractReady nonempty).cost=(state.heap.extractNonempty nonempty).cost+4 :=by
  unfold extractReady
  simp only [Comp.cost,List.length_append]
  change (state.heap.extractNonempty nonempty).cost+(writeRetainedScalar _ _ _ _).cost=_
  rw [writeRetainedScalar_cost]
  rfl

 theorem extractReady_spec (state : RetainedDijkstraState capacity n live) (nonempty : state.heap.sizeWord≠0) :
    let out:=(state.extractReady nonempty).val
    out.2.2.heap.sizeWord+1=state.heap.sizeWord ∧
      state.heap.logicalView.entries.Perm ((out.1,out.2.1)::out.2.2.heap.logicalView.entries) ∧
      (∀p∈state.heap.logicalView.entries,out.1≤p.1) ∧
      (state.extractReady nonempty).cost+fibonacciHeapOverhead*(8*out.2.2.heap.potential)≤
        fibonacciHeapOverhead*(8*state.heap.potential+51*(1+Nat.clog 2 (state.heap.sizeWord+1)))+5 :=by
  have result:=state.heap.extractNonempty_spec nonempty
  refine ⟨result.1,result.2.1,result.2.2.1,?_⟩
  rw [extractReady_cost]
  change _+4+fibonacciHeapOverhead*(8*(state.heap.extractNonempty nonempty).val.2.2.potential)≤_
  omega

 theorem extractReady_settled (state : RetainedDijkstraState capacity n live) (nonempty : state.heap.sizeWord≠0)
    (query : Fin n) :
    let out:=(state.extractReady nonempty).val
    out.2.2.settled.cells[query.val]'(by rw [out.2.2.settled.size_eq];exact query.isLt)=
      if out.2.1=query then true else state.settled.cells[query.val]'(by rw [state.settled.size_eq];exact query.isLt) :=
  writeRetainedScalar_at state.settled state.settledOwned _ query true

end RetainedDijkstraState
end SSSP.Routing
