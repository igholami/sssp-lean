import SSSP.Primitives.RetainedMSTIncidence

/-! Count the actual decode/endpoint/owner/control trace and compose it with
the proved raw-heap amortized update; no per-incidence budget is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

 theorem inspectRetainedMSTIncidence_cost {capacity count : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (count_eq : count=2*Q.H.m)
    (visited : RetainedScalarArray capacity ℕ Q.H.n)
    (visited_owned : ScalarArrayOwnership live visited) (growthCode : ℕ)
    (handle : Fin count) (state : RetainedMSTGrowthState Q.H) :
    (inspectRetainedMSTIncidence input count_eq visited visited_owned growthCode handle state).cost=
      let edge:=incidenceEdgeSpec count_eq handle
      let vertex:=if incidenceForwardSpec handle.val then Q.H.v edge else Q.H.u edge
      14+if visited.cells[vertex.val]'(by rw [visited.size_eq];exact vertex.isLt)=growthCode then 0
        else (relaxRetainedMSTBoundary input edge vertex state).cost :=by
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [inspectRetainedMSTIncidence,Comp.bind,Comp.cost,List.length_append]
  by_cases forward : incidenceForwardSpec handle.val=true
  all_goals
    simp [asCost,decodeRetainedIncidence_val,forward,readRetainedScalar_val]
    split_ifs <;>simp_all [readRetainedScalar_cost,Comp.pure_cost] <;>omega

 theorem inspectRetainedMSTIncidence_amortized {capacity count : ℕ} {G : Multigraph}
    {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}
    (input : RetainedMSTQuotient Q live) (count_eq : count=2*Q.H.m)
    (visited : RetainedScalarArray capacity ℕ Q.H.n)
    (visited_owned : ScalarArrayOwnership live visited) (growthCode : ℕ)
    (handle : Fin count) (state : RetainedMSTGrowthState Q.H)
    (consistent : RetainedMSTBestConsistent input state) :
    (inspectRetainedMSTIncidence input count_eq visited visited_owned growthCode handle state).cost+
      fibonacciHeapOverhead*(8*(inspectRetainedMSTIncidence input count_eq visited visited_owned
        growthCode handle state).val.heap.potential)≤
      fibonacciHeapOverhead*(8*state.heap.potential)+
        2*initializableArrayOverhead+40*fibonacciHeapOverhead+38 :=by
  let edge:=incidenceEdgeSpec count_eq handle
  let vertex:=if incidenceForwardSpec handle.val then Q.H.v edge else Q.H.u edge
  have updateBound:=relaxRetainedMSTBoundary_amortized input edge vertex state consistent
  rw [inspectRetainedMSTIncidence_cost,inspectRetainedMSTIncidence_val]
  change 14+(if visited.cells[vertex.val]'_=growthCode then 0 else
    (relaxRetainedMSTBoundary input edge vertex state).cost)+
    fibonacciHeapOverhead*(8*(if visited.cells[vertex.val]'_=growthCode then state else
      (relaxRetainedMSTBoundary input edge vertex state).val).heap.potential)≤_
  by_cases inside : visited.cells[vertex.val]'(by rw [visited.size_eq];exact vertex.isLt)=growthCode <;>
    simp only [inside,↓reduceIte] <;>
    nlinarith [Nat.zero_le initializableArrayOverhead,Nat.zero_le fibonacciHeapOverhead]
end SSSP.Primitives
