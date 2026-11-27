import SSSP.Primitives.FibonacciHeapModel

/-! The normalized Fibonacci-heap interface used by the existing mathematical
MST analysis. Its operation counts are reference units, not literal counts of
all word/array instructions in an external implementation. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure FibonacciHeapRouting (n : ℕ) where
  State : Type
  view : State → FibHeap EdgeKey (Fin n)
  cachedSize : State → ℕ
  cachedSize_eq : ∀s,cachedSize s=(view s).size
  valid : ∀s,(view s).Valid
  nodup : ∀s,((view s).entries.map Prod.snd).Nodup
  empty : State
  empty_view : view empty=FibHeap.empty
  insert : State → EdgeKey → Fin n → Comp State
  insert_entries : ∀s k v,v∉(view s).entries.map Prod.snd →
    (view (insert s k v).val).entries.Perm ((k,v)::(view s).entries)
  insert_cost : ∀s k v,(insert s k v).cost+8*(view (insert s k v).val).potential≤
    8*(view s).potential+12
  decrease : State → Fin n → EdgeKey → Comp State
  decrease_entries : ∀s v k,(∃old,(old,v)∈(view s).entries) →
    (∀old,(old,v)∈(view s).entries →k≤old) →
    ∃old rest,(view s).entries.Perm ((old,v)::rest) ∧
      (view (decrease s v k).val).entries.Perm ((k,v)::rest)
  decrease_cost : ∀s v k,(∀old,(old,v)∈(view s).entries →k≤old) →
    (decrease s v k).cost+8*(view (decrease s v k).val).potential≤8*(view s).potential+40
  extract : State → Comp (Option (EdgeKey×Fin n×State))
  extract_spec : ∀s,(view s).roots≠[] →
    ∃k v next,(extract s).val=some (k,v,next) ∧
      cachedSize next+1=cachedSize s ∧
      (view s).entries.Perm ((k,v)::(view next).entries) ∧
      (∀p∈(view s).entries,k≤p.1) ∧
      (extract s).cost+8*(view next).potential≤
        8*(view s).potential+51*(1+Nat.clog 2 (cachedSize s+1))

end SSSP.Primitives
