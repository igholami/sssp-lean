import SSSP.Routing.RetainedDijkstraQueueInvariant

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.RetainedDijkstraState
open SSSP.Model SSSP.Primitives
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

 theorem installFirst_queueInvariant {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (invariant : state.QueueInvariant) (vertex : Fin n) (edge : Fin m) (candidate : ℝ)
    (unreached : (readRetainedScalar state.reached state.reachedOwned vertex).val=false)
    (unsettled : (readRetainedScalar state.settled state.settledOwned vertex).val=false) :
    (state.installFirst vertex edge candidate).val.QueueInvariant :=by
  have fresh : vertex∉state.heap.logicalView.entries.map Prod.snd :=by
    intro member
    have reached:=(invariant.membership vertex).mp member |>.1
    rw [unreached] at reached
    contradiction
  have heap:=state.installFirst_heap_entries vertex edge candidate fresh
  refine ⟨?_,?_⟩
  · intro key query member
    have alternatives : (key,query)=(⟨candidate,vertex.val⟩,vertex) ∨ (key,query)∈state.heap.logicalView.entries :=by
      simpa only [List.mem_cons] using heap.mem_iff.mp member
    rcases alternatives with equal|old
    · rcases Prod.mk.inj equal with ⟨rfl,rfl⟩
      simp [installFirst_distanceRead]
    · have different : vertex≠query :=by
        intro equal
        apply fresh
        have mapped : query∈state.heap.logicalView.entries.map Prod.snd :=List.mem_map.mpr ⟨(key,query),old,rfl⟩
        simpa only [equal] using mapped
      rw [installFirst_distanceRead,if_neg different]
      exact invariant.weights key query old
  · intro query
    have mapped:=heap.map Prod.snd
    rw [mapped.mem_iff]
    simp only [List.map_cons,Prod.snd,List.mem_cons]
    rw [installFirst_reachedRead]
    change (query=vertex ∨ query∈state.heap.logicalView.entries.map Prod.snd) ↔
      (if vertex=query then true else (readRetainedScalar state.reached state.reachedOwned query).val)=true ∧
      (readRetainedScalar state.settled state.settledOwned query).val=false
    by_cases same : vertex=query
    · subst query
      simp [unsettled]
    · have reverse : query≠vertex :=Ne.symm same
      simp only [same,reverse,↓reduceIte,false_or]
      exact invariant.membership query

end SSSP.Routing.RetainedDijkstraState
