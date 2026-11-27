import SSSP.Routing.RetainedDijkstraInitialization

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

private theorem initialized_trace {capacity : ℕ} {α : Type} (kind : ScalarCell α) (fill : α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (n : ℕ) (space : before.cursor+3+n≤capacity) :
    (initializeRetainedScalarArray kind fill before live bounded disjoint n space).trace.length=8*n+15 :=
  initializeRetainedScalarArray_cost kind fill before live bounded disjoint n space

private theorem stored_trace {capacity n : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (owned : ScalarArrayOwnership live table)
    (index : Fin n) (value : α) : (writeRetainedScalar table owned index value).trace.length=4 :=
  writeRetainedScalar_cost table owned index value

set_option backward.isDefEq.respectTransparency false in
 theorem buildRetainedDijkstraState_cost {capacity n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (source : Fin n) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+12+4*sizeWord≤capacity) :
    let heap:=CountedFibHeap.create sizeWord size_eq
    (buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).cost=
      32*sizeWord+72+heap.cost+(heap.val.insert ⟨0,source.val⟩ source).cost :=by
  subst n
  unfold buildRetainedDijkstraState
  dsimp only [Comp.invoke,Comp.bind,Comp.emit,Comp.wordEq,Comp.wordAdd]
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,
    initialized_trace,stored_trace,Comp.wordEq,Comp.wordAdd,Comp.emit]
  omega

 theorem buildRetainedDijkstraState_amortized {capacity n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (source : Fin n) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+12+4*sizeWord≤capacity) :
    (buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).cost+
      fibonacciHeapOverhead*(8*(buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).val.current.heap.potential)≤
        32*sizeWord+73+13*fibonacciHeapOverhead :=by
  subst n
  let heap:=CountedFibHeap.create sizeWord (n:=sizeWord) rfl
  have empty : heap.val.potential=0 :=by
    change heap.val.view.potential=0
    rw [CountedFibHeap.create_view]
    rfl
  have made:=CountedFibHeap.create_cost sizeWord (n:=sizeWord) rfl
  have inserted:=heap.val.insert_amortized ⟨0,source.val⟩ source
  rw [empty] at inserted
  rw [buildRetainedDijkstraState_cost]
  change 32*sizeWord+72+heap.cost+(heap.val.insert ⟨0,source.val⟩ source).cost+
    fibonacciHeapOverhead*(8*(heap.val.insert ⟨0,source.val⟩ source).val.potential)≤_
  change heap.cost≤_ at made
  nlinarith

end SSSP.Routing
