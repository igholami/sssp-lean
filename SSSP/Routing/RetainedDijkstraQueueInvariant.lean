import SSSP.Routing.RetainedDijkstraInitializationSpec

/-! Erased queue/column invariant for the actual retained Dijkstra state. It
asserts precisely which unprocessed discovered vertices are in the raw heap;
none of the functions in these propositions replaces an executed reader. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RetainedDijkstraState
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

structure QueueInvariant (state : RetainedDijkstraState capacity n live) : Prop where
  weights : state.HeapWeightsAgree
  membership : ∀vertex,vertex∈state.heap.logicalView.entries.map Prod.snd ↔
    (readRetainedScalar state.reached state.reachedOwned vertex).val=true ∧
    (readRetainedScalar state.settled state.settledOwned vertex).val=false

 theorem installFirst_reachedRead {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) (query : Fin n) :
    (readRetainedScalar (state.installFirst vertex edge candidate).val.reached
      (state.installFirst vertex edge candidate).val.reachedOwned query).val=
      if vertex=query then true else (readRetainedScalar state.reached state.reachedOwned query).val :=by
  simp only [readRetainedScalar_val,installFirst_reached]

 theorem installFirst_distanceRead {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) (query : Fin n) :
    (readRetainedScalar (state.installFirst vertex edge candidate).val.distance
      (state.installFirst vertex edge candidate).val.distanceOwned query).val=
      if vertex=query then candidate else (readRetainedScalar state.distance state.distanceOwned query).val :=by
  simp only [readRetainedScalar_val,installFirst_distance]

 theorem installBetter_distanceRead {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ) (query : Fin n) :
    (readRetainedScalar (state.installBetter vertex edge candidate).val.distance
      (state.installBetter vertex edge candidate).val.distanceOwned query).val=
      if vertex=query then candidate else (readRetainedScalar state.distance state.distanceOwned query).val :=by
  simp only [readRetainedScalar_val,installBetter_distance]

 theorem installFirst_heap_entries {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ)
    (fresh : vertex∉state.heap.logicalView.entries.map Prod.snd) :
    (state.installFirst vertex edge candidate).val.heap.logicalView.entries.Perm
      ((⟨candidate,vertex.val⟩,vertex)::state.heap.logicalView.entries) :=
  state.heap.insert_entries ⟨candidate,vertex.val⟩ vertex fresh

 theorem installBetter_heap_entries {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (vertex : Fin n) (edge : Fin m) (candidate : ℝ)
    (member : ∃old,(old,vertex)∈state.heap.logicalView.entries)
    (lowers : ∀old,(old,vertex)∈state.heap.logicalView.entries→(⟨candidate,vertex.val⟩ : EdgeKey)≤old) :
    ∃old rest,state.heap.logicalView.entries.Perm ((old,vertex)::rest) ∧
      (state.installBetter vertex edge candidate).val.heap.logicalView.entries.Perm ((⟨candidate,vertex.val⟩,vertex)::rest) :=
  state.heap.decreaseKey_entries vertex ⟨candidate,vertex.val⟩ member lowers

end RetainedDijkstraState

 theorem buildRetainedDijkstraState_queueInvariant {capacity n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (source : Fin n) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+12+4*sizeWord≤capacity) :
    (buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).val.current.QueueInvariant :=by
  let out:=(buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).val
  have heap:=buildRetainedDijkstraState_heap sizeWord size_eq source before live bounded disjoint space
  refine ⟨?_,?_⟩
  · intro key vertex member
    have pair : (key,vertex)=(⟨0,source.val⟩,source) :=List.mem_singleton.mp (heap.mem_iff.mp member)
    have weight : key.weight=0 :=congrArg (fun p : EdgeKey×Fin n=>p.1.weight) pair
    have labels:=buildRetainedDijkstraState_labels sizeWord size_eq source before live bounded disjoint space vertex
    rw [weight,readRetainedScalar_val]
    exact labels.2.2.1.symm
  · intro vertex
    have mapped:=heap.map Prod.snd
    rw [mapped.mem_iff]
    simp only [List.map_cons,List.map_nil,Prod.snd,List.mem_singleton]
    have labels:=buildRetainedDijkstraState_labels sizeWord size_eq source before live bounded disjoint space vertex
    simp only [readRetainedScalar_val]
    rw [labels.1,labels.2.1]
    by_cases same : source=vertex <;> simp [same,eq_comm]

end SSSP.Routing
