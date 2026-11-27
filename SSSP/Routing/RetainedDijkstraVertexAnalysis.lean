import SSSP.Routing.RetainedDijkstraDriver
import SSSP.Routing.RetainedDijkstraIncidenceAnalysis

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem scanDijkstraVertex_analysis {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (vertex : Fin G.n) (fromDistance : ℝ)
    (state : RetainedDijkstraState capacity G.n currentLive) (invariant : state.QueueInvariant) :
    let run:=scanDijkstraVertex incidences vertex fromDistance state
    run.val.QueueInvariant ∧ run.val.settled=state.settled ∧
      run.cost+fibonacciHeapOverhead*(8*run.val.heap.potential)≤
        fibonacciHeapOverhead*(8*state.heap.potential)+
          (40*fibonacciHeapOverhead+48)*
            (incidences.buckets.chain (Fin.cast incidences.nodeCount_eq.symm vertex)).length+7 :=by
  have work:=scanDijkstraIncidences_analysis incidences fromDistance (incidences.first vertex).val
    (incidences.first_le vertex) state invariant
  refine ⟨work.1,work.2.1,?_⟩
  have cost:=work.2.2
  rw [incidences.first_chain] at cost
  have firstCost:=incidences.first_cost vertex
  unfold scanDijkstraVertex
  simp only [Comp.invoke_val,Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at cost firstCost
  omega

end SSSP.Routing
