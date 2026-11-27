import SSSP.Routing.RetainedDijkstraDriver

/-! Exact executed recurrence of one nonempty outer iteration. Eight units
are the two guards, two routine calls, countdown subtraction and back-edge. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem runRetainedDijkstraSteps_step_val {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (remaining : ℕ)
    (state : RetainedDijkstraState capacity G.n currentLive) (nonempty : state.heap.sizeWord≠0) :
    let pulled:=state.extractReady nonempty
    let scanned:=scanDijkstraVertex incidences pulled.val.2.1 pulled.val.1.weight pulled.val.2.2
    (runRetainedDijkstraSteps incidences (remaining+1) state).val=
      (runRetainedDijkstraSteps incidences remaining scanned.val).val :=by
  rw [runRetainedDijkstraSteps]
  simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
    decide_false,Bool.false_eq_true,↓reduceDIte,nonempty,Comp.invoke_val,Comp.wordSub_val,Nat.add_sub_cancel]

 theorem runRetainedDijkstraSteps_step_cost {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (remaining : ℕ)
    (state : RetainedDijkstraState capacity G.n currentLive) (nonempty : state.heap.sizeWord≠0) :
    let pulled:=state.extractReady nonempty
    let scanned:=scanDijkstraVertex incidences pulled.val.2.1 pulled.val.1.weight pulled.val.2.2
    (runRetainedDijkstraSteps incidences (remaining+1) state).cost=
      8+pulled.cost+scanned.cost+(runRetainedDijkstraSteps incidences remaining scanned.val).cost :=by
  rw [runRetainedDijkstraSteps]
  simp only [Comp.bind_cost',Comp.bind_val',Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost,
    Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,↓reduceDIte,nonempty,
    Comp.invoke_val,Comp.wordSub_val,Nat.add_sub_cancel]
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,Comp.wordSub,Comp.emit]
  omega

end SSSP.Routing
