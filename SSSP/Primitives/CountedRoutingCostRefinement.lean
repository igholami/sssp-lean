import SSSP.Primitives.CountedHeapReferenceBridge

/-! Uniform raw-versus-reference cost observations. These apply pointwise to
the same backend executions, and introduce no budget premise on the caller.
They allow existing complete-algorithm amortization lemmas to be reused while
preserving raw traces in the actual implementation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

namespace CountedFibHeap
variable {n : ℕ}

theorem insert_cost_reference (heap : CountedFibHeap n) (key : EdgeKey) (vertex : Fin n) :
    (heap.insert key vertex).cost≤fibonacciHeapOverhead*(heap.reference.insert key vertex).cost :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  exact Reference.actual_cost_le fibonacciHeapOverhead
    ((countedFibonacciHeapRouting capacity).insert handle key vertex) fibonacciHeapOverhead_pos

theorem decreaseKey_cost_reference (heap : CountedFibHeap n) (vertex : Fin n) (key : EdgeKey) :
    (heap.decreaseKey vertex key).cost≤fibonacciHeapOverhead*(heap.reference.decreaseKey vertex key).cost :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  exact Reference.actual_cost_le fibonacciHeapOverhead
    ((countedFibonacciHeapRouting capacity).decrease handle vertex key) fibonacciHeapOverhead_pos

theorem extractMin_cost_reference (heap : CountedFibHeap n) :
    heap.extractMin.cost≤fibonacciHeapOverhead*heap.reference.extractMin.cost+1 :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  rw [extractMin_cost]
  exact Nat.add_le_add_right (Reference.actual_cost_le fibonacciHeapOverhead
    ((countedFibonacciHeapRouting capacity).extract handle) fibonacciHeapOverhead_pos) 1
end CountedFibHeap

namespace CountedInitializableArray
variable {n m : ℕ}

theorem read_cost_reference (array : CountedInitializableArray n m) (index : Fin n) :
    (array.read index).cost≤ initializableArrayOverhead*(array.reference.read index).cost :=by
  rw [KnownInitializableArray.read_cost,Nat.mul_one]
  exact array.read_cost index

theorem write_cost_reference (array : CountedInitializableArray n m) (index : Fin n)
    (value : Option (Fin m)) :
    (array.write index value).cost≤ initializableArrayOverhead*(array.reference.write index value).cost :=by
  rw [KnownInitializableArray.write_cost,Nat.mul_one]
  exact array.write_cost index value
end CountedInitializableArray

/-- One absolute analysis scale, independent of every graph and edge weight. -/
noncomputable def knownRoutingScale : ℕ :=fibonacciHeapOverhead+initializableArrayOverhead+20

theorem knownRoutingScale_bounds : 20≤knownRoutingScale ∧fibonacciHeapOverhead≤knownRoutingScale ∧
    initializableArrayOverhead≤knownRoutingScale :=by
  unfold knownRoutingScale
  omega
end SSSP.Primitives
