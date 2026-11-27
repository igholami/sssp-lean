import SSSP.Routing.RetainedDijkstraIncidenceLoop

/-! Erased invariant induction for the actual pointer traversal. Stability
is a mathematical proof obligation; it does not alter the executed scan. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem scanDijkstraIncidences_preserves {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (distance : ℝ)
    (position : ℕ) (bounded : position≤ incidences.handleCountWord)
    (predicate : RetainedDijkstraState capacity G.n currentLive→Prop)
    (state : RetainedDijkstraState capacity G.n currentLive) (initial : predicate state)
    (stable : ∀current,predicate current→∀handle∈incidences.buckets.chainFrom position,
      let packet:=(readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle).val
      predicate (current.relaxEdge packet.vertex packet.edge distance packet.weight).val) :
    predicate (scanDijkstraIncidences incidences distance position bounded state).val :=by
  rw [scanDijkstraIncidences]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : position=incidences.handleCountWord
  · simpa only [ended,decide_true,↓reduceDIte,Comp.pure_val] using initial
  · have active : position< incidences.handleCountWord :=lt_of_le_of_ne bounded ended
    let handle : Fin incidences.handleCountWord:=⟨position,active⟩
    let next:=incidences.follow handle
    have next_eq : next.val=incidences.buckets.link handle :=incidences.follow_val handle
    have next_bound : next.val≤ incidences.handleCountWord :=incidences.follow_le handle
    let packet:=readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle
    let updated:=state.relaxEdge packet.val.vertex packet.val.edge distance packet.val.weight
    have chain : incidences.buckets.chainFrom position=
        handle::incidences.buckets.chainFrom next.val :=by
      rw [next_eq]
      exact RetainedHandleBuckets.chainFrom_node incidences.buckets handle
    have first : predicate updated.val :=by
      apply stable state initial handle
      rw [chain]
      exact List.mem_cons_self
    have tailStable : ∀current,predicate current→∀later∈incidences.buckets.chainFrom next.val,
        let item:=(readDijkstraIncident incidences.borrowInput incidences.handleCount_eq later).val
        predicate (current.relaxEdge item.vertex item.edge distance item.weight).val :=by
      intro current holds later member
      apply stable current holds later
      rw [chain]
      exact List.mem_cons_of_mem _ member
    have rest:=scanDijkstraIncidences_preserves incidences distance next.val next_bound predicate updated.val first tailStable
    simpa only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_val,Comp.invoke_val] using rest
termination_by incidences.handleCountWord-position
decreasing_by
  have next_eq : next.val=incidences.buckets.link handle :=incidences.follow_val handle
  have advances:=incidences.buckets.advances handle
  have bounds:=incidences.buckets.next_le handle
  change position< incidences.buckets.link handle at advances
  rw [next_eq]
  omega

end SSSP.Routing
