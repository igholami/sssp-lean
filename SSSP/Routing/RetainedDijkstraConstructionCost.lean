import SSSP.Routing.RetainedDijkstraConstruction
import SSSP.Routing.RetainedDijkstraDriverCost
import SSSP.Primitives.RetainedIncidenceWork

/-! Full actual single-source cost, including graph incidence construction,
all initialized columns, raw heap work, and driver controls. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

private theorem sumFinCast {a b : ℕ} (same : a=b) (f : Fin a→ℕ) :
    (∑v : Fin b,f (Fin.cast same.symm v))=∑v : Fin a,f v :=by
  subst b
  rfl

 theorem dijkstraRemainingWork_le {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (weight : Fin n→ℕ) (state : RetainedDijkstraState capacity n live) :
    dijkstraRemainingWork weight state≤∑vertex : Fin n,weight vertex :=by
  unfold dijkstraRemainingWork
  apply Finset.sum_le_sum
  intro vertex _
  split_ifs <;>omega

 theorem dijkstraProcessingWeight_sum_constructed {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (space : input.arena.cursor+3+G.n+3+2*G.m≤capacity) :
    (∑vertex : Fin G.n,dijkstraProcessingWeight (buildRetainedIncidences input space).val vertex)=
      G.n*(51*fibonacciHeapOverhead*(1+Nat.clog 2 (G.n+1))+20)+
        (40*fibonacciHeapOverhead+48)*(2*G.m) :=by
  let inc:=(buildRetainedIncidences input space).val
  have degrees : (∑v : Fin G.n,(inc.buckets.chain (Fin.cast inc.nodeCount_eq.symm v)).length)=2*G.m :=by
    rw [sumFinCast inc.nodeCount_eq (fun key=>(inc.buckets.chain key).length)]
    exact buildRetainedIncidences_total_work input space
  unfold dijkstraProcessingWeight
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  rw [degrees]
  simp only [Nat.cast_id]

 theorem buildRetainedDijkstra_amortized {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live) (source : Fin G.n)
    (space : input.arena.cursor+18+5*G.n+2*G.m≤capacity) :
    (buildRetainedDijkstra input source space).cost+
      fibonacciHeapOverhead*(8*(buildRetainedDijkstra input source space).val.current.heap.potential)≤
        G.n*(51*fibonacciHeapOverhead*(1+Nat.clog 2 (G.n+1))+60)+
          G.m*(80*fibonacciHeapOverhead+162)+13*fibonacciHeapOverhead+119 :=by
  have incidenceSpace : input.arena.cursor+3+G.n+3+2*G.m≤capacity :=by omega
  let inc:=buildRetainedIncidences input incidenceSpace
  have initializationSpace : inc.val.after.cursor+12+4*inc.val.nodeCountWord≤capacity :=by
    have cursor:=inc.val.cursor_eq
    have nodes:=inc.val.nodeCount_eq
    have handles:=inc.val.handleCount_eq
    omega
  let initial:=buildRetainedDijkstraState inc.val.nodeCountWord inc.val.nodeCount_eq source inc.val.after
    (inc.val.next.span::inc.val.heads.span::live) inc.val.bounded inc.val.next_owned.2 initializationSpace
  let finished:=runRetainedDijkstraSteps inc.val initial.val.countWord initial.val.current
  have initialInv:=buildRetainedDijkstraState_queueInvariant inc.val.nodeCountWord inc.val.nodeCount_eq source inc.val.after
    (inc.val.next.span::inc.val.heads.span::live) inc.val.bounded inc.val.next_owned.2 initializationSpace
  have runBound:=runRetainedDijkstraSteps_amortized inc.val initial.val.countWord initial.val.current initialInv
  have initializeBound:=buildRetainedDijkstraState_amortized inc.val.nodeCountWord inc.val.nodeCount_eq source inc.val.after
    (inc.val.next.span::inc.val.heads.span::live) inc.val.bounded inc.val.next_owned.2 initializationSpace
  have initializeRight : 32*inc.val.nodeCountWord+73+13*fibonacciHeapOverhead=
      32*G.n+73+13*fibonacciHeapOverhead :=by rw [inc.val.nodeCount_eq]
  rw [initializeRight] at initializeBound
  have incidenceBound:=buildRetainedIncidences_cost input incidenceSpace
  have workBound:=dijkstraRemainingWork_le (dijkstraProcessingWeight inc.val) initial.val.current
  have totalWork:=dijkstraProcessingWeight_sum_constructed input incidenceSpace
  change (∑v : Fin G.n,dijkstraProcessingWeight inc.val v)=_ at totalWork
  rw [totalWork] at workBound
  unfold buildRetainedDijkstra
  simp only [Comp.invoke_val]
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  change (1+inc.cost)+(1+initial.cost)+(1+finished.cost)+
      fibonacciHeapOverhead*(8*finished.val.heap.potential)≤_
  change finished.cost+fibonacciHeapOverhead*(8*finished.val.heap.potential)+
      dijkstraRemainingWork (dijkstraProcessingWeight inc.val) finished.val≤
    fibonacciHeapOverhead*(8*initial.val.current.heap.potential)+
      dijkstraRemainingWork (dijkstraProcessingWeight inc.val) initial.val.current+4 at runBound
  change initial.cost+fibonacciHeapOverhead*(8*initial.val.current.heap.potential)≤_ at initializeBound
  change inc.cost≤_ at incidenceBound
  nlinarith

 theorem buildRetainedDijkstra_cost {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live) (source : Fin G.n)
    (space : input.arena.cursor+18+5*G.n+2*G.m≤capacity) :
    (buildRetainedDijkstra input source space).cost≤
      G.n*(51*fibonacciHeapOverhead*(1+Nat.clog 2 (G.n+1))+60)+
        G.m*(80*fibonacciHeapOverhead+162)+13*fibonacciHeapOverhead+119 :=by
  have bound:=buildRetainedDijkstra_amortized input source space
  exact le_trans (Nat.le_add_right _ _) bound

end SSSP.Routing
