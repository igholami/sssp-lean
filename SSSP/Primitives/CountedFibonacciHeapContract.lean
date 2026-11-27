import SSSP.Primitives.FibonacciHeapReference
import SSSP.Model.CostUnits

/-! Known Fibonacci heaps in the project's primitive cost model. The external
result supplies one positive overhead uniformly across all sizes. Operation
traces are the complete backend traces. The loaded size register is returned
with the state, so emptiness tests need no uncharged logical-forest traversal.
The normalized interface below is an erased/reference analysis observation;
actual implementations must call the counted operations directly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure FibonacciHeapHandle (n : ℕ) (State : Type) (view : State→FibHeap EdgeKey (Fin n)) where
  state : State
  sizeWord : ℕ
  size_eq : sizeWord=(view state).size

structure CountedFibonacciHeapRouting (scale n : ℕ) where
  State : Type
  view : State→FibHeap EdgeKey (Fin n)
  valid : ∀s,(view s).Valid
  nodup : ∀s,((view s).entries.map Prod.snd).Nodup
  create : Comp (FibonacciHeapHandle n State view)
  create_view : view create.val.state=FibHeap.empty
  create_cost : create.cost≤scale
  create_call : create.trace.head?=some Op.call
  create_no_random : Op.randWord∉create.trace
  insert : FibonacciHeapHandle n State view→EdgeKey→Fin n→Comp (FibonacciHeapHandle n State view)
  insert_entries : ∀s k v,v∉(view s.state).entries.map Prod.snd→
    (view (insert s k v).val.state).entries.Perm ((k,v)::(view s.state).entries)
  insert_cost : ∀s k v,(insert s k v).cost+scale*(8*(view (insert s k v).val.state).potential)≤
    scale*(8*(view s.state).potential+12)
  insert_call : ∀s k v,(insert s k v).trace.head?=some Op.call
  insert_no_random : ∀s k v,Op.randWord∉(insert s k v).trace
  decrease : FibonacciHeapHandle n State view→Fin n→EdgeKey→Comp (FibonacciHeapHandle n State view)
  decrease_entries : ∀s v k,(∃old,(old,v)∈(view s.state).entries)→
    (∀old,(old,v)∈(view s.state).entries→k≤old)→
    ∃old rest,(view s.state).entries.Perm ((old,v)::rest) ∧
      (view (decrease s v k).val.state).entries.Perm ((k,v)::rest)
  decrease_cost : ∀s v k,(∀old,(old,v)∈(view s.state).entries→k≤old)→
    (decrease s v k).cost+scale*(8*(view (decrease s v k).val.state).potential)≤
      scale*(8*(view s.state).potential+40)
  decrease_call : ∀s v k,(decrease s v k).trace.head?=some Op.call
  decrease_no_random : ∀s v k,Op.randWord∉(decrease s v k).trace
  extract : FibonacciHeapHandle n State view→Comp (Option (EdgeKey×Fin n×FibonacciHeapHandle n State view))
  extract_spec : ∀s,(view s.state).roots≠[]→
    ∃k v next,(extract s).val=some (k,v,next) ∧ next.sizeWord+1=s.sizeWord ∧
      (view s.state).entries.Perm ((k,v)::(view next.state).entries) ∧
      (∀p∈(view s.state).entries,k≤p.1) ∧
      (extract s).cost+scale*(8*(view next.state).potential)≤
        scale*(8*(view s.state).potential+51*(1+Nat.clog 2 (s.sizeWord+1)))
  extract_call : ∀s,(extract s).trace.head?=some Op.call
  extract_no_random : ∀s,Op.randWord∉(extract s).trace

/-- The overhead is chosen once, before any heap size or input graph. -/
structure CountedFibonacciHeapFamily where
  overhead : ℕ
  positive : 0<overhead
  routing : ∀n,CountedFibonacciHeapRouting overhead n

namespace CountedFibonacciHeapRouting
variable {scale n : ℕ}

/-- Analysis reference only. Values agree exactly; raw traces remain available
on `backend` and are what the actual instrumented algorithm must return. -/
def reference (backend : CountedFibonacciHeapRouting scale n) (positive : 0<scale) : FibonacciHeapRouting n := {
  State:=FibonacciHeapHandle n backend.State backend.view
  view:=fun s=>backend.view s.state
  cachedSize:=FibonacciHeapHandle.sizeWord
  cachedSize_eq:=fun s=>s.size_eq
  valid:=fun s=>backend.valid s.state
  nodup:=fun s=>backend.nodup s.state
  empty:=backend.create.val
  empty_view:=backend.create_view
  insert:=fun s k v=>Reference.costUnits scale (backend.insert s k v)
  insert_entries:=fun s k v fresh=>backend.insert_entries s k v fresh
  insert_cost:=by
    intro s k v
    have rounded:=roundCost_amortized scale (backend.insert s k v).cost
      (8*(backend.view (backend.insert s k v).val.state).potential)
      (8*(backend.view s.state).potential+12) positive (backend.insert_cost s k v)
    simpa only [Reference.costUnits_cost,Reference.costUnits_val] using rounded
  decrease:=fun s v k=>Reference.costUnits scale (backend.decrease s v k)
  decrease_entries:=fun s v k member lowers=>backend.decrease_entries s v k member lowers
  decrease_cost:=by
    intro s v k lowers
    have rounded:=roundCost_amortized scale (backend.decrease s v k).cost
      (8*(backend.view (backend.decrease s v k).val.state).potential)
      (8*(backend.view s.state).potential+40) positive (backend.decrease_cost s v k lowers)
    simpa only [Reference.costUnits_cost,Reference.costUnits_val] using rounded
  extract:=fun s=>Reference.costUnits scale (backend.extract s)
  extract_spec:=by
    intro s nonempty
    obtain ⟨key,vertex,next,returned,size,permutation,minimum,cost⟩:=backend.extract_spec s nonempty
    refine ⟨key,vertex,next,returned,size,permutation,minimum,?_⟩
    have rounded:=roundCost_amortized scale (backend.extract s).cost
      (8*(backend.view next.state).potential)
      (8*(backend.view s.state).potential+51*(1+Nat.clog 2 (s.sizeWord+1))) positive cost
    simpa only [Reference.costUnits_cost,Reference.costUnits_val] using rounded }
end CountedFibonacciHeapRouting
end SSSP.Primitives
