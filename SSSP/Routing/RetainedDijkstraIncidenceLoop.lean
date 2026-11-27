import SSSP.Routing.RetainedDijkstraIncidenceRead
import SSSP.Routing.RetainedDijkstraRelaxation
import SSSP.Primitives.HandleBucketSemantics

/-! Pointer-driven Dijkstra relaxation. The source/next/weight columns are
read; no semantic adjacency list drives execution. The arithmetic termination
measure is erased, while all executed tests, dispatches and calls are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def scanDijkstraIncidences {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (fromDistance : ℝ)
    (position : ℕ) (bounded : position≤ incidences.handleCountWord)
    (state : RetainedDijkstraState capacity G.n currentLive) :
    Comp (RetainedDijkstraState capacity G.n currentLive) :=
  (Comp.wordEq position incidences.handleCountWord).bindCertified fun compared sameComparison =>
  (Comp.branchValue compared).bindCertified fun branch sameBranch =>
    if stopped : branch=true then Comp.pure state else
      have active : position< incidences.handleCountWord :=by
        have different : position≠incidences.handleCountWord :=by
          intro equal
          apply stopped
          have actual : branch=decide (position=incidences.handleCountWord) :=sameBranch.trans sameComparison
          simpa only [equal,decide_true] using actual
        omega
      let handle : Fin incidences.handleCountWord:=⟨position,active⟩
      (incidences.follow handle).bindCertified fun next sameNext =>
        have next_eq : next=incidences.buckets.link handle :=sameNext.trans (incidences.follow_val handle)
        have next_bound : next≤ incidences.handleCountWord :=by rw [next_eq];exact incidences.buckets.next_le handle
        have advance : position< next :=by rw [next_eq];exact incidences.buckets.advances handle
        let packet:=readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle
        let updated:=Comp.invoke fun _=>state.relaxEdge packet.val.vertex packet.val.edge fromDistance packet.val.weight
        let tail:=scanDijkstraIncidences incidences fromDistance next next_bound updated.val
        ⟨tail.val,packet.trace++updated.trace++[Op.call]++tail.trace⟩
termination_by incidences.handleCountWord-position
decreasing_by omega

end SSSP.Routing
