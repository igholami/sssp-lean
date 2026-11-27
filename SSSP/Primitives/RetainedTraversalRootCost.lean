import SSSP.Primitives.RetainedTraversalRootVisit

/-! One root test retains the unpaid incidence potential across all components.
The cost includes the owner read, guard, root-code computation, source enqueue,
subroutine invocations and the actual component traversal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

 theorem visitRoot_cost_amortized (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (state : RetainedTraversalState G layout) (source : Fin G.n)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost ≤ B) :
    (visitRoot input buckets count_eq node_eq eligible state source).cost+
      pendingWork buckets node_eq B (visitRoot input buckets count_eq node_eq eligible state source).val ≤
        pendingWork buckets node_eq B state+33 :=by
  rw [visitRoot]
  simp only [Comp.bindCertified_cost,Comp.bindCertified_val,Comp.wordEq_cost,Comp.wordEq_val,
    Comp.branchValue_cost,Comp.branchValue_val,readRetainedScalar_cost,readRetainedScalar_val]
  by_cases fresh : state.owner.cells[source.val]'(by rw [state.owner.size_eq];exact source.isLt)=0
  · have positive : 0 < (Comp.wordAdd source.val 1).val :=by change 0 < source.val+1;omega
    have fits : (Comp.wordAdd source.val 1).val ≤ G.n :=by change source.val+1 ≤ G.n;omega
    let started:=state.startComponent source (Comp.wordAdd source.val 1).val positive fits fresh
    have rest:=drain_cost_amortized input buckets count_eq node_eq eligible started.val B bound
    have same:=startComponent_pending buckets node_eq B state source
      (Comp.wordAdd source.val 1).val positive fits fresh
    change pendingWork buckets node_eq B started.val=pendingWork buckets node_eq B state at same
    rw [same] at rest
    simp only [fresh,decide_true,↓reduceDIte,Comp.bindCertified_cost,Comp.bindCertified_val,
      Comp.wordAdd_cost,Comp.bind_cost',Comp.bind_val',Comp.invoke_cost,Comp.invoke_val,startComponent_cost]
    dsimp only [started] at rest
    omega
  · simp only [fresh,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_cost,Comp.pure_val]
    omega
end SSSP.Primitives.RetainedTraversalState
