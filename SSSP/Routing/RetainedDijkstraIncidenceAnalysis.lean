import SSSP.Routing.RetainedDijkstraIncidenceLoop
import SSSP.Routing.RetainedDijkstraRelaxationInvariant

/-! Ordinary amortized analysis of the actual pointer loop. A scalar reader
is executed once per chain node; no list enumeration supplies the run. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem scanDijkstraIncidences_analysis {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (fromDistance : ℝ)
    (position : ℕ) (bounded : position≤ incidences.handleCountWord)
    (state : RetainedDijkstraState capacity G.n currentLive) (invariant : state.QueueInvariant) :
    let run:=scanDijkstraIncidences incidences fromDistance position bounded state
    run.val.QueueInvariant ∧ run.val.settled=state.settled ∧
      run.cost+fibonacciHeapOverhead*(8*run.val.heap.potential)≤
        fibonacciHeapOverhead*(8*state.heap.potential)+
          (40*fibonacciHeapOverhead+48)*(incidences.buckets.chainFrom position).length+2 :=by
  dsimp only
  rw [scanDijkstraIncidences]
  simp only [Comp.bindCertified_cost,Comp.bindCertified_val,Comp.wordEq_val,Comp.wordEq_cost,
    Comp.branchValue_val,Comp.branchValue_cost]
  by_cases ended : position=incidences.handleCountWord
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_cost,Comp.pure_val,
      RetainedHandleBuckets.chainFrom_sentinel,List.length_nil,Nat.mul_zero]
    exact ⟨invariant,True.intro,by omega⟩
  · have active : position< incidences.handleCountWord :=lt_of_le_of_ne bounded ended
    let handle : Fin incidences.handleCountWord:=⟨position,active⟩
    let next:=incidences.follow handle
    have next_eq : next.val=incidences.buckets.link handle :=incidences.follow_val handle
    have next_bound : next.val≤ incidences.handleCountWord :=incidences.follow_le handle
    have progress : position< next.val :=by rw [next_eq];exact incidences.buckets.advances handle
    let packet:=readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle
    let updated:=Comp.invoke fun _=>state.relaxEdge packet.val.vertex packet.val.edge fromDistance packet.val.weight
    have updatedInv : updated.val.QueueInvariant :=
      state.relaxEdge_queueInvariant invariant packet.val.vertex packet.val.edge fromDistance packet.val.weight
    have step:=state.relaxEdge_amortized packet.val.vertex packet.val.edge fromDistance packet.val.weight invariant.weights
    have stepBound : updated.cost+fibonacciHeapOverhead*(8*updated.val.heap.potential)≤
        fibonacciHeapOverhead*(8*state.heap.potential)+40*fibonacciHeapOverhead+29 :=by
      simp only [updated,Comp.invoke_cost,Comp.invoke_val]
      nlinarith
    have rest:=scanDijkstraIncidences_analysis incidences fromDistance next.val next_bound updated.val updatedInv
    have chain : (incidences.buckets.chainFrom next.val).length+1=
        (incidences.buckets.chainFrom position).length :=by
      rw [next_eq]
      exact (congrArg List.length (RetainedHandleBuckets.chainFrom_node incidences.buckets handle)).symm
    simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_cost,Comp.bindCertified_val,
      Comp.invoke_val]
    simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
    refine ⟨rest.1,?_,?_⟩
    · exact rest.2.1.trans (state.relaxEdge_settled packet.val.vertex packet.val.edge fromDistance packet.val.weight)
    · change 1+(1+((incidences.follow handle).cost+
        (packet.cost+updated.cost+1+(scanDijkstraIncidences incidences fromDistance next.val next_bound updated.val).cost)))+
        fibonacciHeapOverhead*(8*(scanDijkstraIncidences incidences fromDistance next.val next_bound updated.val).val.heap.potential)≤_
      rw [incidences.follow_cost,readDijkstraIncident_cost]
      rw [←chain]
      have tailBound:=rest.2.2
      nlinarith
termination_by incidences.handleCountWord-position
decreasing_by
  have next_eq : next.val=incidences.buckets.link handle :=incidences.follow_val handle
  have advances:=incidences.buckets.advances handle
  have bounds:=incidences.buckets.next_le handle
  change position< incidences.buckets.link handle at advances
  rw [next_eq]
  omega

end SSSP.Routing
