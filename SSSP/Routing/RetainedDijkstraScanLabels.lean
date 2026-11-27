import SSSP.Routing.RetainedDijkstraIncidenceAnalysis
import SSSP.Routing.RetainedDijkstraRelaxationLabels

/-! Label consequences of the actual incidence-pointer traversal. The chain
is used solely as the erased specification of the visited pointers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

 theorem scanDijkstraIncidences_labels {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (distance : ℝ)
    (position : ℕ) (bounded : position≤ incidences.handleCountWord)
    (state : RetainedDijkstraState capacity G.n currentLive) :
    let result:=(scanDijkstraIncidences incidences distance position bounded state).val
    (∀query,label result query≤label state query) ∧
    (∀query,settled state query=true→label result query=label state query) ∧
    ∀handle∈incidences.buckets.chainFrom position,
      let packet:=(readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle).val
      settled state packet.vertex=false→
        label result packet.vertex≤((distance+packet.weight : ℝ) : WithTop ℝ) :=by
  dsimp only
  rw [scanDijkstraIncidences]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : position=incidences.handleCountWord
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_val,
      RetainedHandleBuckets.chainFrom_sentinel,List.not_mem_nil,false_implies,forall_const]
    exact ⟨fun _=>le_refl _,fun _ _=>True.intro,fun _=>True.intro⟩
  · have active : position< incidences.handleCountWord :=lt_of_le_of_ne bounded ended
    let handle : Fin incidences.handleCountWord:=⟨position,active⟩
    let next:=incidences.follow handle
    have next_eq : next.val=incidences.buckets.link handle :=incidences.follow_val handle
    have next_bound : next.val≤ incidences.handleCountWord :=incidences.follow_le handle
    let packet:=readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle
    let updated:=state.relaxEdge packet.val.vertex packet.val.edge distance packet.val.weight
    have rest:=scanDijkstraIncidences_labels incidences distance next.val next_bound updated.val
    simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_val,
      Comp.invoke_val]
    change (∀query,label (scanDijkstraIncidences incidences distance next.val next_bound updated.val).val query≤label state query) ∧
      (∀query,settled state query=true→label (scanDijkstraIncidences incidences distance next.val next_bound updated.val).val query=label state query) ∧ _
    refine ⟨?_,?_,?_⟩
    · intro query
      exact (rest.1 query).trans (label_relaxEdge_le state _ _ _ _ query)
    · intro query processed
      have updatedProcessed : settled updated.val query=true :=by
        dsimp only [updated]
        unfold settled
        simp only [readRetainedScalar_val,RetainedDijkstraState.relaxEdge_settled]
        exact (readRetainedScalar_val state.settled state.settledOwned query).symm.trans processed
      exact (rest.2.1 query updatedProcessed).trans (label_relaxEdge_processed state _ _ _ _ query processed)
    · intro current member
      have chain : incidences.buckets.chainFrom position=
          handle::incidences.buckets.chainFrom next.val :=by
        rw [next_eq]
        exact RetainedHandleBuckets.chainFrom_node incidences.buckets handle
      rw [chain] at member
      rcases List.mem_cons.mp member with same|later
      · subst current
        intro notProcessed
        exact (rest.1 packet.val.vertex).trans (label_relaxEdge_at state _ _ _ _ notProcessed)
      · intro notProcessed
        have updatedFalse : settled updated.val
            (readDijkstraIncident incidences.borrowInput incidences.handleCount_eq current).val.vertex=false :=by
          dsimp only [updated]
          unfold settled
          simp only [readRetainedScalar_val,RetainedDijkstraState.relaxEdge_settled]
          exact (readRetainedScalar_val state.settled state.settledOwned _).symm.trans notProcessed
        exact rest.2.2 current later updatedFalse
termination_by incidences.handleCountWord-position
decreasing_by
  have next_eq : next.val=incidences.buckets.link handle :=incidences.follow_val handle
  have advances:=incidences.buckets.advances handle
  have bounds:=incidences.buckets.next_le handle
  change position< incidences.buckets.link handle at advances
  rw [next_eq]
  omega

end SSSP.Routing.DijkstraAnalysis
