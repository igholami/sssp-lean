import SSSP.Routing.RetainedDijkstraDriverInvariant
import SSSP.Routing.RetainedDijkstraRemainingWork
import SSSP.Routing.RetainedDijkstraDriverStep

/-! The cached vertex-count countdown suffices: each extracted vertex becomes
settled once, and the pointer scan never changes settled flags. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem heap_empty_of_no_unsettled {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity n live) (invariant : state.QueueInvariant)
    (zero : dijkstraRemainingWork (fun _=>1) state=0) : state.heap.sizeWord=0 :=by
  by_contra nonempty
  let vertex:=(state.extractReady nonempty).val.2.1
  have notProcessed:=(state.extractReady_wasUnsettled invariant nonempty).2
  change (readRetainedScalar state.settled state.settledOwned vertex).val=false at notProcessed
  have positive : 1≤dijkstraRemainingWork (fun _=>1) state :=by
    unfold dijkstraRemainingWork
    have bound:=Finset.single_le_sum (fun v (_ : v∈(Finset.univ : Finset (Fin n)))=>
      Nat.zero_le (if (readRetainedScalar state.settled state.settledOwned v).val then 0 else 1))
      (Finset.mem_univ vertex)
    simpa only [notProcessed,Bool.false_eq_true,↓reduceIte] using bound
  omega

 theorem runRetainedDijkstraSteps_exhausted {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (remaining : ℕ)
    (state : RetainedDijkstraState capacity G.n currentLive) (invariant : state.QueueInvariant)
    (enough : dijkstraRemainingWork (fun _=>1) state≤remaining) :
    (runRetainedDijkstraSteps incidences remaining state).val.heap.sizeWord=0 :=by
  induction remaining generalizing state with
  | zero =>
    have empty:=heap_empty_of_no_unsettled state invariant (Nat.eq_zero_of_le_zero enough)
    rw [runRetainedDijkstraSteps]
    simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val] using empty
  | succ remaining ih =>
    by_cases empty : state.heap.sizeWord=0
    · rw [runRetainedDijkstraSteps]
      simpa only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
        decide_false,Bool.false_eq_true,↓reduceDIte,empty,decide_true,Comp.pure_val] using empty
    · let extracted:=state.extractReady empty
      let scanned:=scanDijkstraVertex incidences extracted.val.2.1 extracted.val.1.weight extracted.val.2.2
      have removed:=dijkstraRemainingWork_extract (fun _=>1) state invariant empty
      have scanAnalysis:=scanDijkstraVertex_analysis incidences extracted.val.2.1 extracted.val.1.weight
        extracted.val.2.2 (state.extractReady_queueInvariant invariant empty)
      have same : dijkstraRemainingWork (fun _=>1) scanned.val=
          dijkstraRemainingWork (fun _=>1) extracted.val.2.2 :=
        dijkstraRemainingWork_congr _ _ _ scanAnalysis.2.1
      have budget : dijkstraRemainingWork (fun _=>1) scanned.val≤remaining :=by
        rw [same]
        change dijkstraRemainingWork (fun _=>1) extracted.val.2.2+1=
          dijkstraRemainingWork (fun _=>1) state at removed
        omega
      rw [runRetainedDijkstraSteps_step_val incidences remaining state empty]
      exact ih scanned.val scanAnalysis.1 budget

end SSSP.Routing
