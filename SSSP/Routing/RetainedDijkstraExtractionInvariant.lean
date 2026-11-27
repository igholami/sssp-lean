import SSSP.Routing.RetainedDijkstraQueueInvariant
import SSSP.Routing.RetainedDijkstraExtract

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.RetainedDijkstraState
open SSSP.Model SSSP.Primitives
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

 theorem extractReady_settledRead (state : RetainedDijkstraState capacity n live)
    (nonempty : state.heap.sizeWord≠0) (query : Fin n) :
    let out:=(state.extractReady nonempty).val
    (readRetainedScalar out.2.2.settled out.2.2.settledOwned query).val=
      if out.2.1=query then true else (readRetainedScalar state.settled state.settledOwned query).val :=by
  simp only [readRetainedScalar_val,extractReady_settled]

 theorem extractReady_wasUnsettled (state : RetainedDijkstraState capacity n live)
    (invariant : state.QueueInvariant) (nonempty : state.heap.sizeWord≠0) :
    let out:=(state.extractReady nonempty).val
    (readRetainedScalar state.reached state.reachedOwned out.2.1).val=true ∧
      (readRetainedScalar state.settled state.settledOwned out.2.1).val=false :=by
  have heap:=(state.extractReady_spec nonempty).2.1
  apply (invariant.membership _).mp
  rw [(heap.map Prod.snd).mem_iff]
  simp only [List.map_cons,Prod.snd,List.mem_cons,eq_self,true_or]

 theorem extractReady_queueInvariant (state : RetainedDijkstraState capacity n live)
    (invariant : state.QueueInvariant) (nonempty : state.heap.sizeWord≠0) :
    (state.extractReady nonempty).val.2.2.QueueInvariant :=by
  let out:=(state.extractReady nonempty).val
  have heap:=(state.extractReady_spec nonempty).2.1
  have mapped:=heap.map Prod.snd
  have unique : (out.2.1::out.2.2.heap.logicalView.entries.map Prod.snd).Nodup :=by
    simpa only [List.map_cons,Prod.snd] using mapped.nodup_iff.mp state.heap.logicalView_nodup
  have absent : out.2.1∉out.2.2.heap.logicalView.entries.map Prod.snd :=(List.nodup_cons.mp unique).1
  dsimp only [out] at *
  refine ⟨?_,?_⟩
  · intro key query member
    have old : (key,query)∈state.heap.logicalView.entries :=heap.mem_iff.mpr (List.mem_cons_of_mem _ member)
    exact invariant.weights key query old
  · intro query
    change query∈out.2.2.heap.logicalView.entries.map Prod.snd ↔
      (readRetainedScalar state.reached state.reachedOwned query).val=true ∧
        (readRetainedScalar out.2.2.settled out.2.2.settledOwned query).val=false
    dsimp only [out]
    rw [extractReady_settledRead]
    by_cases same : (state.extractReady nonempty).val.2.1=query
    · subst query
      simp [absent]
    · have reverse : query≠(state.extractReady nonempty).val.2.1 :=Ne.symm same
      rw [if_neg same]
      have relation : query∈state.heap.logicalView.entries.map Prod.snd ↔
          query∈(state.extractReady nonempty).val.2.2.heap.logicalView.entries.map Prod.snd :=by
        rw [mapped.mem_iff]
        simp only [List.map_cons,Prod.snd,List.mem_cons,reverse,false_or]
      exact relation.symm.trans (invariant.membership query)

end SSSP.Routing.RetainedDijkstraState
