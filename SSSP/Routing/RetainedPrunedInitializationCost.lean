import SSSP.Routing.RetainedPrunedInitialization

/-! Exact accounting for the six shared scalar-column initializations. -/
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

set_option backward.isDefEq.respectTransparency false in
 theorem buildRetainedPrunedState_cost {capacity n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+18+6*sizeWord≤capacity) :
    (buildRetainedPrunedState sizeWord size_eq before live bounded disjoint space).cost=
      48*sizeWord+99+(CountedFibHeap.create sizeWord size_eq).cost :=by
  subst n
  unfold buildRetainedPrunedState
  dsimp only [Comp.invoke,Comp.bind,Comp.emit,Comp.wordEq,Comp.wordAdd]
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,
    initialized_trace,Comp.wordEq,Comp.wordAdd,Comp.emit]
  omega

 theorem buildRetainedPrunedState_cost_le {capacity n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+18+6*sizeWord≤capacity) :
    (buildRetainedPrunedState sizeWord size_eq before live bounded disjoint space).cost≤
      48*sizeWord+100+fibonacciHeapOverhead :=by
  rw [buildRetainedPrunedState_cost]
  have made:=CountedFibHeap.create_cost sizeWord size_eq
  omega

end SSSP.Routing
