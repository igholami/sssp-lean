import SSSP.Primitives.RetainedMSTQuotient
import SSSP.Primitives.CountedHeapReferenceBridge

/-! Executed MST frontier state. Heap and best-edge values come from the raw
known implementations; logical/reference views exist solely for reusing the
previous cut and amortization arguments. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedMSTGrowthState (H : Multigraph) where
  heap : CountedFibHeap H.n
  bestEdge : CountedInitializableArray H.n H.m

namespace RetainedMSTGrowthState
variable {H : Multigraph}

noncomputable def reference (state : RetainedMSTGrowthState H) : GrowthState H :=
  ⟨state.heap.reference,state.bestEdge.reference⟩

noncomputable def create {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : ReadonlyGraphInput capacity H live) : Comp (RetainedMSTGrowthState H) :=
  let heap:=CountedFibHeap.create input.nWord input.nWord_eq
  let best:=CountedInitializableArray.create input.nWord input.mWord input.nWord_eq input.mWord_eq
  ⟨⟨heap.val,best.val⟩,heap.trace++best.trace⟩

theorem create_cost {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : ReadonlyGraphInput capacity H live) :
    (create input).cost≤fibonacciHeapOverhead+initializableArrayOverhead+3 :=by
  have heap:=CountedFibHeap.create_cost input.nWord input.nWord_eq
  have best:=CountedInitializableArray.create_cost input.nWord input.mWord input.nWord_eq input.mWord_eq
  simp only [create,Comp.cost,List.length_append]
  simp only [Comp.cost] at heap best
  omega

theorem create_best_empty {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : ReadonlyGraphInput capacity H live) (vertex : Fin H.n) :
    ((create input).val.bestEdge.read vertex).val=none :=
  CountedInitializableArray.create_denotes input.nWord input.mWord input.nWord_eq input.mWord_eq vertex

theorem create_heap_empty {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : ReadonlyGraphInput capacity H live) :
    (create input).val.heap.view=FibHeap.empty :=CountedFibHeap.create_view input.nWord input.nWord_eq
end RetainedMSTGrowthState

/-- Charged guard for the optional growth bound. The optional tag itself is
compared and dispatched before its payload is used. -/
@[inline] def countedGrowthExceeds (limit : Option ℕ) (size : ℕ) : Comp Bool :=
  (Comp.emit .wordCmp limit.isSome).bindCertified fun tested sameTest=>
  (Comp.branchValue tested).bindCertified fun selected sameSelected=>
    if present : selected=true then
      have hasLimit : limit.isSome=true :=by
        have same : selected=limit.isSome :=sameSelected.trans sameTest
        exact same.symm.trans present
      Comp.wordLt (limit.get hasLimit) size
    else Comp.pure false

@[simp] theorem countedGrowthExceeds_val (limit : Option ℕ) (size : ℕ) :
    (countedGrowthExceeds limit size).val=exceedsLimit limit size :=by
  cases limit <;>simp [countedGrowthExceeds,Comp.bindCertified,exceedsLimit]

theorem countedGrowthExceeds_cost (limit : Option ℕ) (size : ℕ) :
    (countedGrowthExceeds limit size).cost≤3 :=by
  cases limit <;>simp [countedGrowthExceeds,Comp.bindCertified,Comp.cost,Comp.emit,Comp.branchValue,Comp.wordLt]

/-- Short-circuit stopping dispatch on the actual loaded heap-size register.
Only the selected continuation runs, and its algorithm-level call is charged. -/
noncomputable def dispatchRetainedGrowth {n : ℕ} {α : Type}
    (limit : Option ℕ) (heap : CountedFibHeap n) (empty large active : Unit→Comp α) : Comp α :=
  (Comp.wordEq heap.sizeWord 0).bind fun isEmpty=>
  (Comp.branchValue isEmpty).bind fun stop=>
    if stop then Comp.invoke empty else
      (countedGrowthExceeds limit heap.sizeWord).bind fun exceeds=>
      (Comp.branchValue exceeds).bind fun stop=>
        if stop then Comp.invoke large else Comp.invoke active

theorem dispatchRetainedGrowth_val {n : ℕ} {α : Type}
    (limit : Option ℕ) (heap : CountedFibHeap n) (empty large active : Unit→Comp α) :
    (dispatchRetainedGrowth limit heap empty large active).val=
      (if heap.sizeWord=0 then empty () else
        if exceedsLimit limit heap.sizeWord then large () else active ()).val :=by
  by_cases zero : heap.sizeWord=0 <;>
    by_cases largeTest : exceedsLimit limit heap.sizeWord=true <;>
    simp [dispatchRetainedGrowth,zero,largeTest]

theorem dispatchRetainedGrowth_cost {n : ℕ} {α : Type}
    (limit : Option ℕ) (heap : CountedFibHeap n) (empty large active : Unit→Comp α) :
    (dispatchRetainedGrowth limit heap empty large active).cost≤7+
      (if heap.sizeWord=0 then empty () else
        if exceedsLimit limit heap.sizeWord then large () else active ()).cost :=by
  have testBound:=countedGrowthExceeds_cost limit heap.sizeWord
  by_cases zero : heap.sizeWord=0 <;>
    by_cases largeTest : exceedsLimit limit heap.sizeWord=true <;>
    simp [dispatchRetainedGrowth,zero,largeTest] <;>omega
end SSSP.Primitives
