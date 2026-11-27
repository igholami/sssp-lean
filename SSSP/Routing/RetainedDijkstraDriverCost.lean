import SSSP.Routing.RetainedDijkstraDriverStep
import SSSP.Routing.RetainedDijkstraVertexAnalysis
import SSSP.Routing.RetainedDijkstraRemainingWork

/-! Ordinary weighted-potential proof for the actual driver. Each vertex
pays for its own incidence chain once when its settled bit becomes true. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def dijkstraProcessingWeight {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G live}
    (incidences : RetainedIncidences input) (vertex : Fin G.n) : ℕ :=
  51*fibonacciHeapOverhead*(1+Nat.clog 2 (G.n+1))+20+
    (40*fibonacciHeapOverhead+48)*(incidences.buckets.chain (Fin.cast incidences.nodeCount_eq.symm vertex)).length

 theorem runRetainedDijkstraSteps_amortized {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (remaining : ℕ)
    (state : RetainedDijkstraState capacity G.n currentLive) (invariant : state.QueueInvariant) :
    let run:=runRetainedDijkstraSteps incidences remaining state
    run.cost+fibonacciHeapOverhead*(8*run.val.heap.potential)+
        dijkstraRemainingWork (dijkstraProcessingWeight incidences) run.val≤
      fibonacciHeapOverhead*(8*state.heap.potential)+
        dijkstraRemainingWork (dijkstraProcessingWeight incidences) state+4 :=by
  dsimp only
  induction remaining generalizing state with
  | zero =>
    rw [runRetainedDijkstraSteps]
    simp only [Comp.bind_cost',Comp.bind_val',Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost,
      decide_true,↓reduceDIte,Comp.pure_cost,Comp.pure_val]
    omega
  | succ remaining ih =>
    by_cases empty : state.heap.sizeWord=0
    · rw [runRetainedDijkstraSteps]
      simp only [Comp.bind_cost',Comp.bind_val',Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost,
        Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,↓reduceDIte,
        empty,decide_true,Comp.pure_cost,Comp.pure_val]
      omega
    · let pulled:=state.extractReady empty
      let scanned:=scanDijkstraVertex incidences pulled.val.2.1 pulled.val.1.weight pulled.val.2.2
      have pulledInv:=state.extractReady_queueInvariant invariant empty
      have scanInfo:=scanDijkstraVertex_analysis incidences pulled.val.2.1 pulled.val.1.weight pulled.val.2.2 pulledInv
      have scanBound:=scanInfo.2.2
      have scanWork:=dijkstraRemainingWork_congr (dijkstraProcessingWeight incidences) scanned.val pulled.val.2.2 scanInfo.2.1
      have removed:=dijkstraRemainingWork_extract (dijkstraProcessingWeight incidences) state invariant empty
      have tail:=ih scanned.val scanInfo.1
      rw [scanWork] at tail
      have extractBound:=(state.extractReady_spec empty).2.2.2
      have sizeBound:=countedHeap_size_le state.heap
      have logBound:=Nat.clog_mono_right 2 (show state.heap.sizeWord+1≤G.n+1 by omega)
      have scaled:=Nat.mul_le_mul_left (51*fibonacciHeapOverhead) (Nat.add_le_add_left logBound 1)
      have extraction : pulled.cost+fibonacciHeapOverhead*(8*pulled.val.2.2.heap.potential)≤
          fibonacciHeapOverhead*(8*state.heap.potential)+
            51*fibonacciHeapOverhead*(1+Nat.clog 2 (G.n+1))+5 :=by
        nlinarith
      rw [runRetainedDijkstraSteps_step_cost incidences remaining state empty,
        runRetainedDijkstraSteps_step_val incidences remaining state empty]
      change 8+pulled.cost+scanned.cost+(runRetainedDijkstraSteps incidences remaining scanned.val).cost+
          fibonacciHeapOverhead*(8*(runRetainedDijkstraSteps incidences remaining scanned.val).val.heap.potential)+
          dijkstraRemainingWork (dijkstraProcessingWeight incidences) (runRetainedDijkstraSteps incidences remaining scanned.val).val≤_
      dsimp only [dijkstraProcessingWeight] at removed
      nlinarith

end SSSP.Routing
