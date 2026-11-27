import SSSP.Primitives.CountedFibonacciHeapContract

/-!
# Known indexed Fibonacci heaps, with uniform primitive-operation overhead

Fredman--Tarjan, JACM34(3),1987, Theorem1 and its potential analysis:
https://www.cl.cam.ac.uk/teaching/1011/AlgorithII/1987-FredmanTar-fibonacci.pdf

The external result supplies one implementation family and one positive
absolute overhead for every input size. Full traces include word, array,
comparison and call work. Each method returns its loaded size header and is
deterministic. The constants12/40/51 describe normalized analysis units;
the corresponding raw bounds multiply them and the potential by the uniform
overhead. They are not assumed literal counts of machine instructions.

`fibonacciHeapRouting`/`KnownFibHeap` below preserve the normalized reference
interface for existing mathematical analysis. Actual instrumented code must
use `countedFibonacciHeapRouting` and retain the raw method traces.
-/
set_option autoImplicit false

namespace SSSP.External
axiom fibonacciHeapRouting_exists : Nonempty SSSP.Primitives.CountedFibonacciHeapFamily
end SSSP.External

namespace SSSP.Primitives
open SSSP.Model


noncomputable def fibonacciHeapFamily : CountedFibonacciHeapFamily :=
  Classical.choice SSSP.External.fibonacciHeapRouting_exists

noncomputable def fibonacciHeapOverhead : ℕ :=fibonacciHeapFamily.overhead

theorem fibonacciHeapOverhead_pos : 0<fibonacciHeapOverhead :=fibonacciHeapFamily.positive

noncomputable def countedFibonacciHeapRouting (n : ℕ) : CountedFibonacciHeapRouting fibonacciHeapOverhead n :=
  fibonacciHeapFamily.routing n

/-- Normalized analysis interface; this does not expose the raw execution trace. -/
noncomputable def fibonacciHeapRouting (n : ℕ) : FibonacciHeapRouting n :=
  (countedFibonacciHeapRouting n).reference fibonacciHeapOverhead_pos

/-- State for the normalized analysis interface. Its size is a returned backend
register; actual executions use the counted interface and its full traces. -/
structure KnownFibHeap (n : ℕ) where
  state : (fibonacciHeapRouting n).State
  size : ℕ
  size_eq : size=(fibonacciHeapRouting n).cachedSize state

namespace KnownFibHeap
variable {n : ℕ}

noncomputable def ofState (s : (fibonacciHeapRouting n).State) : KnownFibHeap n :=
  ⟨s,(fibonacciHeapRouting n).cachedSize s,rfl⟩
noncomputable def view (H : KnownFibHeap n) : FibHeap EdgeKey (Fin n) :=
  (fibonacciHeapRouting n).view H.state
noncomputable def roots (H : KnownFibHeap n) : List (FibTree EdgeKey (Fin n)) := H.view.roots
noncomputable def entries (H : KnownFibHeap n) : List (EdgeKey×Fin n) := H.view.entries
noncomputable def potential (H : KnownFibHeap n) : ℕ := H.view.potential
noncomputable def Valid (H : KnownFibHeap n) : Prop := H.view.Valid
/-- Reference emptiness predicate; execution must charge its test and branch. -/
def isEmpty (H : KnownFibHeap n) : Bool := decide (H.size=0)
noncomputable def empty : KnownFibHeap n := ofState (fibonacciHeapRouting n).empty
noncomputable def insert (H : KnownFibHeap n) (k : EdgeKey) (v : Fin n) : Comp (KnownFibHeap n) :=
  Comp.map ofState ((fibonacciHeapRouting n).insert H.state k v)
noncomputable def decreaseKey (H : KnownFibHeap n) (v : Fin n) (k : EdgeKey) : Comp (KnownFibHeap n) :=
  Comp.map ofState ((fibonacciHeapRouting n).decrease H.state v k)
noncomputable def extractMin (H : KnownFibHeap n) : Comp (Option (EdgeKey×Fin n×KnownFibHeap n)) :=
  Comp.map (Option.map fun item =>(item.1,item.2.1,ofState item.2.2))
    ((fibonacciHeapRouting n).extract H.state)

theorem size_view (H : KnownFibHeap n) : H.size=H.view.size :=
  H.size_eq.trans ((fibonacciHeapRouting n).cachedSize_eq H.state)
@[simp] theorem empty_view : (empty : KnownFibHeap n).view=FibHeap.empty :=
  (fibonacciHeapRouting n).empty_view
@[simp] theorem empty_entries : (empty : KnownFibHeap n).entries=[] := by
  simp only [entries,empty_view,FibHeap.empty_entries]
@[simp] theorem empty_potential : (empty : KnownFibHeap n).potential=0 := by
  simp only [potential,empty_view,FibHeap.empty_potential]
theorem empty_valid : (empty : KnownFibHeap n).Valid :=
  (fibonacciHeapRouting n).valid _

theorem isEmpty_roots (H : KnownFibHeap n) : H.isEmpty=H.roots.isEmpty := by
  rw [isEmpty,size_view]
  cases hr : H.view.roots with
  | nil =>simp [FibHeap.size,FibTree.sizeList,roots,hr]
  | cons r rest =>
    have positive := r.size_pos
    simp only [FibHeap.size,FibTree.sizeList,roots,hr,List.isEmpty_cons]
    exact decide_eq_false (by omega)

theorem insert_valid (H : KnownFibHeap n) (k : EdgeKey) (v : Fin n) : (H.insert k v).val.Valid :=
  (fibonacciHeapRouting n).valid _
theorem insert_entries_perm (H : KnownFibHeap n) (k : EdgeKey) (v : Fin n)
    (fresh : v∉H.entries.map Prod.snd) :
    (H.insert k v).val.entries.Perm ((k,v)::H.entries) :=
  (fibonacciHeapRouting n).insert_entries H.state k v fresh

theorem insert_amortized (H : KnownFibHeap n) (k : EdgeKey) (v : Fin n) :
    (H.insert k v).cost+FibHeap.potWeight edgeKeyCmp*(H.insert k v).val.potential≤
      FibHeap.potWeight edgeKeyCmp*H.potential+(2*edgeKeyCmp.costBound+6) :=
  (fibonacciHeapRouting n).insert_cost H.state k v

theorem decreaseKey_valid (H : KnownFibHeap n) (v : Fin n) (k : EdgeKey) :
    (H.decreaseKey v k).val.Valid := (fibonacciHeapRouting n).valid _

theorem decreaseKey_entries_perm (H : KnownFibHeap n) (v : Fin n) (k : EdgeKey)
    (member : ∃old,(old,v)∈H.entries) (decreases : ∀old,(old,v)∈H.entries →k≤old) :
    ∃old rest,H.entries.Perm ((old,v)::rest) ∧ (H.decreaseKey v k).val.entries.Perm ((k,v)::rest) :=
  (fibonacciHeapRouting n).decrease_entries H.state v k member decreases

theorem decreaseKey_amortized (H : KnownFibHeap n) (v : Fin n) (k : EdgeKey)
    (decreases : ∀old,(old,v)∈H.entries →k≤old) :
    (H.decreaseKey v k).cost+FibHeap.potWeight edgeKeyCmp*(H.decreaseKey v k).val.potential≤
      FibHeap.potWeight edgeKeyCmp*H.potential+(5*edgeKeyCmp.costBound+25) :=
  (fibonacciHeapRouting n).decrease_cost H.state v k decreases

theorem entries_length (H : KnownFibHeap n) : H.entries.length=H.size := by
  rw [size_view]
  exact FibTree.entriesList_length H.view.roots

theorem extractMin_spec (H : KnownFibHeap n) (nonempty : H.roots≠[]) :
    ∃k v next,(H.extractMin).val=some (k,v,next) ∧ next.Valid ∧ next.size+1=H.size ∧
      H.entries.Perm ((k,v)::next.entries) ∧ (∀p∈H.entries,k≤p.1) ∧
      (H.extractMin).cost+FibHeap.potWeight edgeKeyCmp*next.potential≤
        FibHeap.potWeight edgeKeyCmp*H.potential+
          (6*edgeKeyCmp.costBound+33)*(1+Nat.clog 2 (H.size+1)) := by
  obtain ⟨k,v,next,returned,size,permutation,minimum,cost⟩ :=
    (fibonacciHeapRouting n).extract_spec H.state nonempty
  refine ⟨k,v,ofState next,?_,(fibonacciHeapRouting n).valid _,?_,permutation,minimum,?_⟩
  · change Option.map _ ((fibonacciHeapRouting n).extract H.state).val=_
    rw [returned]
    rfl
  · simpa only [ofState,H.size_eq] using size
  · change ((fibonacciHeapRouting n).extract H.state).cost+8*((fibonacciHeapRouting n).view next).potential≤
      8*((fibonacciHeapRouting n).view H.state).potential+51*(1+Nat.clog 2 (H.size+1))
    rw [H.size_eq]
    exact cost
end KnownFibHeap
end SSSP.Primitives
