import SSSP.Routing.RetainedPrunedRelaxation
import SSSP.Routing.RetainedPrunedBest
import SSSP.Routing.RetainedDijkstraIncidenceRead
import SSSP.Primitives.HandleBucketSemantics
import SSSP.Primitives.CountedFibHeapExtract

/-! Actual timestamped multi-center execution. All centers share the six
initialized columns. Incidence heads/links and the supplied center-order
column drive the scans; no mathematical adjacency list or permutation getter
is executed. The bounded countdown uses the returned heap capacity word. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

namespace RetainedPrunedState
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def extractReady (state : RetainedPrunedState capacity n live) (nonempty : state.heap.sizeWord≠0) :
    Comp (EdgeKey×Fin n×RetainedPrunedState capacity n live) :=by
  let extracted:=state.heap.extractNonempty nonempty
  let trueBit:=Comp.wordEq 0 0
  let settled:=writeRetainedScalar state.settled state.settledOwned extracted.val.2.1 trueBit.val
  exact ⟨(extracted.val.1,extracted.val.2.1,
    {state with heap:=extracted.val.2.2
                settled:=settled.val
                settledOwned:=writeRetainedScalar_owned _ _ _ _}),extracted.trace++trueBit.trace++settled.trace⟩

noncomputable def beginCenter (state : RetainedPrunedState capacity n live) (center : Fin n) :
    Comp (RetainedPrunedState capacity n live) :=by
  let epoch:=Comp.wordAdd state.epoch 1
  let zero:=Comp.emit .realZero (0:ℝ)
  let heap:=CountedFibHeap.create state.heap.capacityWord state.heap.capacity_eq
  let fresh : RetainedPrunedState capacity n live:={state with
    epoch:=epoch.val
    heap:=heap.val}
  let installed:=Comp.invoke fun _=>fresh.installNew center zero.val
  exact ⟨installed.val,epoch.trace++zero.trace++heap.trace++installed.trace⟩

end RetainedPrunedState

noncomputable def scanPrunedIncidences {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (distance radius : ℝ)
    (position : ℕ) (bounded : position≤ incidences.handleCountWord)
    (state : RetainedPrunedState capacity G.n currentLive) :
    Comp (RetainedPrunedState capacity G.n currentLive) :=
  (Comp.wordEq position incidences.handleCountWord).bindCertified fun compared sameComparison=>
  (Comp.branchValue compared).bindCertified fun branch sameBranch=>
    if stopped : branch=true then Comp.pure state else
      have active : position< incidences.handleCountWord :=by
        have different : position≠incidences.handleCountWord :=by
          intro equal
          apply stopped
          have actual : branch=decide (position=incidences.handleCountWord) :=sameBranch.trans sameComparison
          simpa only [equal,decide_true] using actual
        omega
      let handle : Fin incidences.handleCountWord:=⟨position,active⟩
      (incidences.follow handle).bindCertified fun next sameNext=>
        have next_eq : next=incidences.buckets.link handle :=sameNext.trans (incidences.follow_val handle)
        have next_bound : next≤ incidences.handleCountWord :=by rw [next_eq];exact incidences.buckets.next_le handle
        have advance : position<next :=by rw [next_eq];exact incidences.buckets.advances handle
        let packet:=readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle
        let updated:=Comp.invoke fun _=>state.relax packet.val.vertex distance packet.val.weight radius
        let tail:=scanPrunedIncidences incidences distance radius next next_bound updated.val
        ⟨tail.val,packet.trace++updated.trace++[Op.call]++tail.trace⟩
termination_by incidences.handleCountWord-position
decreasing_by omega

noncomputable def scanPrunedVertex {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (vertex : Fin G.n) (distance radius : ℝ)
    (state : RetainedPrunedState capacity G.n currentLive) : Comp (RetainedPrunedState capacity G.n currentLive) :=by
  let first:=incidences.first vertex
  let result:=Comp.invoke fun _=>scanPrunedIncidences incidences distance radius first.val (incidences.first_le vertex) state
  exact ⟨result.val,first.trace++result.trace⟩

noncomputable def runPrunedSearch {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (center : Fin G.n) (radius : ℝ) (remaining : ℕ)
    (state : RetainedPrunedState capacity G.n currentLive) : Comp (RetainedPrunedState capacity G.n currentLive) :=
  (Comp.wordZeroGuard remaining).bind fun finished=>
  if stopped : finished.val=true then Comp.pure state else
    (Comp.wordZeroGuard state.heap.sizeWord).bind fun empty=>
    if emptyHeap : empty.val=true then Comp.pure state else
      have nonempty : state.heap.sizeWord≠0 :=by
        intro zero
        exact emptyHeap (by rw [empty.property,zero];rfl)
      let extracted:=Comp.invoke fun _=>state.extractReady nonempty
      let recorded:=Comp.invoke fun _=>extracted.val.2.2.testAndRecordBest extracted.val.2.1 center extracted.val.1.weight
      let accepted:=Comp.branchValue recorded.val.1
      let scanned:=if accepted.val then
        Comp.invoke fun _=>scanPrunedVertex incidences extracted.val.2.1 extracted.val.1.weight radius recorded.val.2
        else Comp.pure recorded.val.2
      let next:=Comp.wordSub remaining 1
      let tail:=runPrunedSearch incidences center radius next.val scanned.val
      ⟨tail.val,extracted.trace++recorded.trace++accepted.trace++scanned.trace++next.trace++[Op.call]++tail.trace⟩
termination_by remaining
decreasing_by
  have positive : remaining≠0 :=by
    intro zero
    apply stopped
    rw [finished.property,zero]
    rfl
  change remaining-1<remaining
  omega

noncomputable def runPrunedCenter {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (center : Fin G.n) (radius : ℝ)
    (state : RetainedPrunedState capacity G.n currentLive) : Comp (RetainedPrunedState capacity G.n currentLive) :=
  (Comp.invoke fun _=>state.beginCenter center).bind fun fresh=>
    Comp.invoke fun _=>runPrunedSearch incidences center radius fresh.heap.capacityWord fresh

end SSSP.Routing
