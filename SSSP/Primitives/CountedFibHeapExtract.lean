import SSSP.Primitives.CountedFibHeapCorrectness

/-! Consume a nonempty heap result directly from its executed extraction.
The nonemptiness certificate comes from the caller's charged size guard; no
mathematical minimum or existential choice supplies the returned payload. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.CountedFibHeap
open SSSP.Model
variable {n : ℕ}

theorem logicalView_size (heap : CountedFibHeap n) : heap.logicalView.size=heap.sizeWord :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  exact handle.size_eq.symm

theorem roots_nonempty (heap : CountedFibHeap n) (nonempty : heap.sizeWord≠0) :
    heap.logicalView.roots≠[] :=by
  intro empty
  have size:=heap.logicalView_size
  simp only [FibHeap.size,empty,FibTree.sizeList] at size
  exact nonempty size.symm

@[inline] noncomputable def extractNonempty (heap : CountedFibHeap n) (nonempty : heap.sizeWord≠0) :
    Comp (EdgeKey×Fin n×CountedFibHeap n) :=by
  let run:=heap.extractMin
  have success : run.val.isSome=true :=by
    obtain ⟨key,vertex,next,returned,_⟩:=heap.extractMin_spec (heap.roots_nonempty nonempty)
    rw [returned]
    rfl
  exact ⟨run.val.get success,run.trace⟩

theorem extractNonempty_spec (heap : CountedFibHeap n) (nonempty : heap.sizeWord≠0) :
    let output:=(heap.extractNonempty nonempty).val
    output.2.2.sizeWord+1=heap.sizeWord ∧
      heap.logicalView.entries.Perm ((output.1,output.2.1)::output.2.2.logicalView.entries) ∧
      (∀p∈heap.logicalView.entries,output.1≤p.1) ∧
      (heap.extractNonempty nonempty).cost+fibonacciHeapOverhead*(8*output.2.2.potential)≤
        fibonacciHeapOverhead*(8*heap.potential+51*(1+Nat.clog 2 (heap.sizeWord+1)))+1 :=by
  obtain ⟨key,vertex,next,returned,size,permutation,minimum,bound⟩:=
    heap.extractMin_spec (heap.roots_nonempty nonempty)
  simpa only [extractNonempty,returned,Option.get_some,Comp.cost] using
    (⟨size,permutation,minimum,bound⟩ :
      next.sizeWord+1=heap.sizeWord ∧
      heap.logicalView.entries.Perm ((key,vertex)::next.logicalView.entries) ∧
      (∀p∈heap.logicalView.entries,key≤p.1) ∧
      heap.extractMin.cost+fibonacciHeapOverhead*(8*next.potential)≤
        fibonacciHeapOverhead*(8*heap.potential+51*(1+Nat.clog 2 (heap.sizeWord+1)))+1)
end SSSP.Primitives.CountedFibHeap
