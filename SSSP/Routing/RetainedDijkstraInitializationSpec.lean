import SSSP.Routing.RetainedDijkstraInitialization

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

set_option backward.isDefEq.respectTransparency false in
 theorem buildRetainedDijkstraState_labels {capacity n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (source : Fin n) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+12+4*sizeWord≤capacity) (query : Fin n) :
    let state:=(buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).val.current
    state.reached.cells[query.val]'(by rw [state.reached.size_eq];exact query.isLt)=(if source=query then true else false) ∧
      state.settled.cells[query.val]'(by rw [state.settled.size_eq];exact query.isLt)=false ∧
      state.distance.cells[query.val]'(by rw [state.distance.size_eq];exact query.isLt)=0 ∧
      state.predecessor.cells[query.val]'(by rw [state.predecessor.size_eq];exact query.isLt)=0 :=by
  subst n
  unfold buildRetainedDijkstraState
  simp only [Comp.invoke_val,writeRetainedScalar_at,initializeRetainedScalarArray_at,
    Comp.wordEq_val,Comp.wordAdd_val,Comp.emit_val,Nat.zero_add,decide_true,decide_false]
  norm_num

 theorem buildRetainedDijkstraState_heap {capacity n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (source : Fin n) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+12+4*sizeWord≤capacity) :
    (buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).val.current.heap.logicalView.entries.Perm
      [(⟨0,source.val⟩,source)] :=by
  subst n
  let heap:=CountedFibHeap.create sizeWord (n:=sizeWord) rfl
  have empty : heap.val.logicalView.entries=[] :=by
    change heap.val.view.entries=[]
    rw [CountedFibHeap.create_view]
    rfl
  have inserted:=heap.val.insert_entries ⟨0,source.val⟩ source (by rw [empty];simp)
  rw [empty] at inserted
  exact inserted

end SSSP.Routing
