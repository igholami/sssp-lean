import SSSP.External.FibonacciHeapRouting
import SSSP.Model.ControlPrimitives

/-! Actual Fibonacci-heap execution with retained capacity and size registers.
The known backend supplies complete traces, including its entry call. Wrappers
preserve these traces; only the returned optional-item dispatch adds a branch.
Logical forests and potentials below occur exclusively in analysis. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure CountedFibHeap (n : ℕ) where
  capacityWord : ℕ
  capacity_eq : capacityWord=n
  handle : FibonacciHeapHandle capacityWord
    (countedFibonacciHeapRouting capacityWord).State
    (countedFibonacciHeapRouting capacityWord).view

namespace CountedFibHeap
variable {n : ℕ}

@[inline] def sizeWord (heap : CountedFibHeap n) : ℕ :=heap.handle.sizeWord

noncomputable def create (capacity : ℕ) (capacity_eq : capacity=n) : Comp (CountedFibHeap n) :=by
  let copied:=Comp.wordAdd capacity 0
  let run:=(countedFibonacciHeapRouting copied.val).create
  exact ⟨⟨copied.val,by simpa only [copied,Comp.wordAdd_val,Nat.add_zero] using capacity_eq,run.val⟩,copied.trace++run.trace⟩

@[inline] noncomputable def insert (heap : CountedFibHeap n) (key : EdgeKey)
    (vertex : Fin n) : Comp (CountedFibHeap n) :=
  let run:=(countedFibonacciHeapRouting heap.capacityWord).insert heap.handle key
    (Fin.cast heap.capacity_eq.symm vertex)
  ⟨{heap with handle:=run.val},run.trace⟩

@[inline] noncomputable def decreaseKey (heap : CountedFibHeap n) (vertex : Fin n)
    (key : EdgeKey) : Comp (CountedFibHeap n) :=
  let run:=(countedFibonacciHeapRouting heap.capacityWord).decrease heap.handle
    (Fin.cast heap.capacity_eq.symm vertex) key
  ⟨{heap with handle:=run.val},run.trace⟩

@[inline] noncomputable def extractMin (heap : CountedFibHeap n) :
    Comp (Option (EdgeKey×Fin n×CountedFibHeap n)) :=
  let run:=(countedFibonacciHeapRouting heap.capacityWord).extract heap.handle
  let dispatched:=Comp.branchValue run.val
  ⟨dispatched.val.map (fun item=>(item.1,Fin.cast heap.capacity_eq item.2.1,
    {heap with handle:=item.2.2})),run.trace++dispatched.trace⟩

/-- Erased logical view; execution uses the loaded `sizeWord` and raw methods. -/
noncomputable def view (heap : CountedFibHeap n) : FibHeap EdgeKey (Fin heap.capacityWord) :=
  (countedFibonacciHeapRouting heap.capacityWord).view heap.handle.state
noncomputable def potential (heap : CountedFibHeap n) : ℕ :=heap.view.potential

theorem size_eq (heap : CountedFibHeap n) : heap.sizeWord=heap.view.size :=heap.handle.size_eq

theorem create_cost (capacity : ℕ) (capacity_eq : capacity=n) :
    (create capacity capacity_eq).cost≤fibonacciHeapOverhead+1 :=by
  have bound:=(countedFibonacciHeapRouting (capacity+0)).create_cost
  simpa only [create,Comp.cost,List.length_append,Comp.wordAdd,Comp.emit,
    List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add,Nat.add_comm] using Nat.add_le_add_left bound 1

@[simp] theorem create_view (capacity : ℕ) (capacity_eq : capacity=n) :
    (create capacity capacity_eq).val.view=FibHeap.empty :=
  (countedFibonacciHeapRouting (capacity+0)).create_view

theorem insert_amortized (heap : CountedFibHeap n) (key : EdgeKey) (vertex : Fin n) :
    (heap.insert key vertex).cost+
      fibonacciHeapOverhead*(8*(heap.insert key vertex).val.potential)≤
      fibonacciHeapOverhead*(8*heap.potential+12) :=
  (countedFibonacciHeapRouting heap.capacityWord).insert_cost heap.handle key
    (Fin.cast heap.capacity_eq.symm vertex)

theorem decreaseKey_amortized (heap : CountedFibHeap n) (vertex : Fin n) (key : EdgeKey)
    (lowers : ∀old,(old,Fin.cast heap.capacity_eq.symm vertex)∈heap.view.entries→key≤old) :
    (heap.decreaseKey vertex key).cost+
      fibonacciHeapOverhead*(8*(heap.decreaseKey vertex key).val.potential)≤
      fibonacciHeapOverhead*(8*heap.potential+40) :=
  (countedFibonacciHeapRouting heap.capacityWord).decrease_cost heap.handle
    (Fin.cast heap.capacity_eq.symm vertex) key lowers

/-- This is an identity for the actual raw trace, not a declared operation charge. -/
theorem extractMin_cost (heap : CountedFibHeap n) :
    (heap.extractMin).cost=
      ((countedFibonacciHeapRouting heap.capacityWord).extract heap.handle).cost+1 :=by
  simp only [extractMin,Comp.cost,List.length_append]
  rfl
end CountedFibHeap
end SSSP.Primitives
