import SSSP.Routing.RetainedDijkstraIncidenceLoop
import SSSP.Routing.RetainedDijkstraExtract

/-! Bounded retained Dijkstra execution. The outer countdown is the actual
returned vertex-count register; each iteration consumes charged remaining/
heap-size guards and the actual heap extraction. No mathematical distance,
adjacency enumeration, minimum selection, or logarithm drives the program. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def scanDijkstraVertex {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (vertex : Fin G.n) (fromDistance : ℝ)
    (state : RetainedDijkstraState capacity G.n currentLive) :
    Comp (RetainedDijkstraState capacity G.n currentLive) :=by
  let first:=incidences.first vertex
  let result:=Comp.invoke fun _=>scanDijkstraIncidences incidences fromDistance first.val (incidences.first_le vertex) state
  exact ⟨result.val,first.trace++result.trace⟩

noncomputable def runRetainedDijkstraSteps {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (remaining : ℕ)
    (state : RetainedDijkstraState capacity G.n currentLive) :
    Comp (RetainedDijkstraState capacity G.n currentLive) :=
  (Comp.wordZeroGuard remaining).bind fun finished =>
  if stopped : finished.val=true then Comp.pure state else
    have positive : 0< remaining :=by
      by_contra not
      have zero : remaining=0 :=by omega
      exact stopped (by rw [finished.property,zero];rfl)
    (Comp.wordZeroGuard state.heap.sizeWord).bind fun empty =>
    if emptyHeap : empty.val=true then Comp.pure state else
      have nonempty : state.heap.sizeWord≠0 :=by
        intro zero
        exact emptyHeap (by rw [empty.property,zero];rfl)
      let extracted:=Comp.invoke fun _=>state.extractReady nonempty
      let scanned:=Comp.invoke fun _=>scanDijkstraVertex incidences extracted.val.2.1 extracted.val.1.weight extracted.val.2.2
      let next:=Comp.wordSub remaining 1
      let tail:=runRetainedDijkstraSteps incidences next.val scanned.val
      ⟨tail.val,extracted.trace++scanned.trace++next.trace++[Op.call]++tail.trace⟩
termination_by remaining
decreasing_by change remaining-1< remaining;omega

end SSSP.Routing
