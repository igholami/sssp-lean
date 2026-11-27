import SSSP.Primitives.CountedFibHeapCorrectness
import SSSP.Primitives.CountedInitializableArray

/-! Erased bridges to the established MST and heap analysis. These functions
are proof observations: runtime code keeps the raw backend computations. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

namespace CountedFibHeap
variable {n : ℕ}
noncomputable def reference (heap : CountedFibHeap n) : KnownFibHeap n :=
  heap.capacity_eq ▸ (⟨heap.handle,heap.sizeWord,rfl⟩ : KnownFibHeap heap.capacityWord)


theorem create_reference (capacity : ℕ) (same : capacity=n) :
    (create capacity same).val.reference=(KnownFibHeap.empty : KnownFibHeap n) :=by
  subst n
  rfl

theorem insert_reference (heap : CountedFibHeap n) (key : EdgeKey) (vertex : Fin n) :
    (heap.insert key vertex).val.reference=(heap.reference.insert key vertex).val :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  rfl

theorem decreaseKey_reference (heap : CountedFibHeap n) (vertex : Fin n) (key : EdgeKey) :
    (heap.decreaseKey vertex key).val.reference=(heap.reference.decreaseKey vertex key).val :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  rfl

theorem extractMin_reference (heap : CountedFibHeap n) :
    heap.extractMin.val.map (fun item=>(item.1,item.2.1,item.2.2.reference))=
      heap.reference.extractMin.val :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  change Option.map _ (Option.map _ ((countedFibonacciHeapRouting capacity).extract handle).val)=
    Option.map (fun item=>(item.1,item.2.1,
      (⟨item.2.2,item.2.2.sizeWord,rfl⟩ : KnownFibHeap capacity)))
      ((countedFibonacciHeapRouting capacity).extract handle).val
  cases output : ((countedFibonacciHeapRouting capacity).extract handle).val with
  | none=>rfl
  | some item=>rfl

theorem reference_view (heap : CountedFibHeap n) : heap.reference.view=heap.logicalView :=by
  rcases heap with ⟨capacity,same,handle⟩
  subst n
  rfl
end CountedFibHeap

namespace CountedInitializableArray
variable {n m : ℕ}
noncomputable def reference (array : CountedInitializableArray n m) : KnownInitializableArray n m :=
  cast (congrArg₂ KnownInitializableArray array.length_eq array.range_eq)
    (⟨array.state⟩ : KnownInitializableArray array.lengthWord array.rangeWord)


theorem create_reference (length range : ℕ) (sameLength : length=n) (sameRange : range=m) :
    (create length range sameLength sameRange).val.reference=
      (KnownInitializableArray.empty : KnownInitializableArray n m) :=by
  subst n;subst m
  rfl

theorem read_reference (array : CountedInitializableArray n m) (index : Fin n) :
    (array.read index).val=(array.reference.read index).val :=by
  rcases array with ⟨length,sameLength,range,sameRange,state⟩
  subst n;subst m
  rfl

theorem write_reference (array : CountedInitializableArray n m) (index : Fin n)
    (value : Option (Fin m)) :
    (array.write index value).val.reference=(array.reference.write index value).val :=by
  rcases array with ⟨length,sameLength,range,sameRange,state⟩
  subst n;subst m
  rfl
end CountedInitializableArray
end SSSP.Primitives
