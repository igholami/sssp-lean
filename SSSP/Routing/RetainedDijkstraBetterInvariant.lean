import SSSP.Routing.RetainedDijkstraFirstInvariant

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.RetainedDijkstraState
open SSSP.Model SSSP.Primitives
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

 theorem installBetter_queueInvariant {m : ℕ} (state : RetainedDijkstraState capacity n live)
    (invariant : state.QueueInvariant) (vertex : Fin n) (edge : Fin m) (candidate : ℝ)
    (reached : (readRetainedScalar state.reached state.reachedOwned vertex).val=true)
    (unsettled : (readRetainedScalar state.settled state.settledOwned vertex).val=false)
    (improves : candidate<(readRetainedScalar state.distance state.distanceOwned vertex).val) :
    (state.installBetter vertex edge candidate).val.QueueInvariant :=by
  have member : ∃old,(old,vertex)∈state.heap.logicalView.entries :=by
    have inMap:=(invariant.membership vertex).mpr ⟨reached,unsettled⟩
    obtain ⟨⟨old,storedVertex⟩,inside,equal⟩:=List.mem_map.mp inMap
    dsimp only at equal
    subst storedVertex
    exact ⟨old,inside⟩
  obtain ⟨old,rest,oldHeap,newHeap⟩:=state.installBetter_heap_entries vertex edge candidate member
    (state.key_lowers invariant.weights vertex candidate improves)
  have oldVertices:=oldHeap.map Prod.snd
  have newVertices:=newHeap.map Prod.snd
  have unique : (vertex::rest.map Prod.snd).Nodup :=by
    simpa only [List.map_cons,Prod.snd] using oldVertices.nodup_iff.mp state.heap.logicalView_nodup
  have absent : vertex∉rest.map Prod.snd :=(List.nodup_cons.mp unique).1
  refine ⟨?_,?_⟩
  · intro key query inside
    have alternatives : (key,query)=(⟨candidate,vertex.val⟩,vertex) ∨ (key,query)∈rest :=by
      simpa only [List.mem_cons] using newHeap.mem_iff.mp inside
    rcases alternatives with equal|inRest
    · rcases Prod.mk.inj equal with ⟨rfl,rfl⟩
      simp [installBetter_distanceRead]
    · have different : vertex≠query :=by
        intro equal
        apply absent
        have mapped : query∈rest.map Prod.snd :=List.mem_map.mpr ⟨(key,query),inRest,rfl⟩
        simpa only [equal] using mapped
      have previous : (key,query)∈state.heap.logicalView.entries :=
        oldHeap.mem_iff.mpr (List.mem_cons_of_mem _ inRest)
      rw [installBetter_distanceRead,if_neg different]
      exact invariant.weights key query previous
  · intro query
    simp only [List.map_cons,Prod.snd] at oldVertices newVertices
    exact (newVertices.mem_iff.trans oldVertices.mem_iff.symm).trans (invariant.membership query)

end SSSP.Routing.RetainedDijkstraState
