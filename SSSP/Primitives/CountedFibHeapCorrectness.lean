import SSSP.Primitives.CountedFibHeap

/-! Erased value and amortization analysis of the raw heap wrappers. These
lemmas observe the very same executions; they introduce no algorithmic work. -/
set_option autoImplicit false
namespace SSSP.Primitives.CountedFibHeap
open SSSP.Model
variable {n : ℕ}

/-- Proof-only view at the caller's vertex type. -/
noncomputable def logicalView (heap : CountedFibHeap n) : FibHeap EdgeKey (Fin n) :=
  cast (congrArg (fun k=>FibHeap EdgeKey (Fin k)) heap.capacity_eq) heap.view

theorem logicalView_valid (heap : CountedFibHeap n) : heap.logicalView.Valid :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  exact (countedFibonacciHeapRouting capacity).valid handle.state

theorem logicalView_nodup (heap : CountedFibHeap n) : (heap.logicalView.entries.map Prod.snd).Nodup :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  exact (countedFibonacciHeapRouting capacity).nodup handle.state

theorem logicalView_potential (heap : CountedFibHeap n) :
    heap.logicalView.potential=heap.potential :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  rfl

theorem insert_entries (heap : CountedFibHeap n) (key : EdgeKey) (vertex : Fin n)
    (fresh : vertex∉heap.logicalView.entries.map Prod.snd) :
    (heap.insert key vertex).val.logicalView.entries.Perm ((key,vertex)::heap.logicalView.entries) :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  exact (countedFibonacciHeapRouting capacity).insert_entries handle key vertex fresh

theorem decreaseKey_entries (heap : CountedFibHeap n) (vertex : Fin n) (key : EdgeKey)
    (member : ∃old,(old,vertex)∈heap.logicalView.entries)
    (lowers : ∀old,(old,vertex)∈heap.logicalView.entries→key≤old) :
    ∃old rest,heap.logicalView.entries.Perm ((old,vertex)::rest) ∧
      (heap.decreaseKey vertex key).val.logicalView.entries.Perm ((key,vertex)::rest) :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  exact (countedFibonacciHeapRouting capacity).decrease_entries handle vertex key member lowers

theorem decreaseKey_amortized_logical (heap : CountedFibHeap n) (vertex : Fin n) (key : EdgeKey)
    (lowers : ∀old,(old,vertex)∈heap.logicalView.entries→key≤old) :
    (heap.decreaseKey vertex key).cost+
      fibonacciHeapOverhead*(8*(heap.decreaseKey vertex key).val.potential)≤
      fibonacciHeapOverhead*(8*heap.potential+40) :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  exact (⟨capacity,rfl,handle⟩ : CountedFibHeap capacity).decreaseKey_amortized vertex key lowers

theorem extractMin_spec (heap : CountedFibHeap n) (nonempty : heap.logicalView.roots≠[]) :
    ∃key vertex next,heap.extractMin.val=some (key,vertex,next) ∧
      next.sizeWord+1=heap.sizeWord ∧
      heap.logicalView.entries.Perm ((key,vertex)::next.logicalView.entries) ∧
      (∀p∈heap.logicalView.entries,key≤p.1) ∧
      heap.extractMin.cost+fibonacciHeapOverhead*(8*next.potential)≤
        fibonacciHeapOverhead*(8*heap.potential+51*(1+Nat.clog 2 (heap.sizeWord+1)))+1 :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  obtain ⟨key,vertex,next,returned,size,permutation,minimum,bound⟩:=
    (countedFibonacciHeapRouting capacity).extract_spec handle nonempty
  refine ⟨key,vertex,⟨capacity,rfl,next⟩,?_,size,permutation,minimum,?_⟩
  · simp only [extractMin,Comp.branchValue_val,returned,Option.map_some,Fin.cast_refl,id_eq]
  · rw [extractMin_cost]
    change ((countedFibonacciHeapRouting capacity).extract handle).cost+1+
      fibonacciHeapOverhead*(8*((countedFibonacciHeapRouting capacity).view next.state).potential)≤_
    change _≤fibonacciHeapOverhead*(8*((countedFibonacciHeapRouting capacity).view handle.state).potential+
      51*(1+Nat.clog 2 (handle.sizeWord+1)))+1
    omega
end SSSP.Primitives.CountedFibHeap
