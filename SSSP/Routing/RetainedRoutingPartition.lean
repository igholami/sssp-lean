import SSSP.Routing.RetainedRoutingUFInitializationCost
import SSSP.Routing.RetainedRoutingUFPassAnalysis

/-! Materialized routing connectivity: singleton scalar columns followed by one
forward union pass. The proof relation to the paper UF is erased. The output
retains only current columns and allocation receipts. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedRoutingPartition {capacity r count : ℕ} (readEdge : Fin count→Comp (Fin r×Fin r))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  compSpan : ScalarSpan capacity
  nextSpan : ScalarSpan capacity
  sizeSpan : ScalarSpan capacity
  headSpan : ScalarSpan capacity
  tailSpan : ScalarSpan capacity
  after : ScalarArena capacity
  current : RoutingUFColumns capacity r (tailSpan::headSpan::sizeSpan::nextSpan::compSpan::live)
  bounded : ∀span∈tailSpan::headSpan::sizeSpan::nextSpan::compSpan::live,span.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+15+5*r
  correct : ∃reference : SmallLargeUF r,
    SLInv (routingUFPassEdges readEdge count 0 (by omega) ∅) reference ∧current.Refines reference

noncomputable def buildRetainedRoutingPartition {capacity r count : ℕ}
    (readEdge : Fin count→Comp (Fin r×Fin r))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+15+5*r≤capacity) : Comp (RetainedRoutingPartition readEdge before live) :=by
  let initial:=Comp.invoke fun _=>buildRetainedRoutingUF r before live bounded disjoint space
  let run:=Comp.invoke fun _=>runRetainedRoutingUFPass readEdge count 0 (by omega)
    (RoutingUFColumns.ofState initial.val.state)
  have correct : ∃reference : SmallLargeUF r,
      SLInv (routingUFPassEdges readEdge count 0 (by omega) ∅) reference ∧run.val.Refines reference :=by
    have readerBound : ∀i,(readEdge i).cost≤∑j : Fin count,(readEdge j).cost :=by
      intro i
      exact Finset.single_le_sum (fun (j : Fin count) (_ : j∈Finset.univ)=>Nat.zero_le (readEdge j).cost)
        (Finset.mem_univ i)
    obtain ⟨reference,inv,refines,_⟩:=runRetainedRoutingUFPass_analysis readEdge _ readerBound count 0 (by omega)
      (RoutingUFColumns.ofState initial.val.state) (slInit r) ∅ ⟨initial.val.state,rfl⟩ (slInit_inv r)
    exact ⟨reference,inv,refines⟩
  exact ⟨{
    compSpan:=initial.val.compSpan,nextSpan:=initial.val.nextSpan,sizeSpan:=initial.val.sizeSpan
    headSpan:=initial.val.headSpan,tailSpan:=initial.val.tailSpan,after:=initial.val.after
    current:=run.val,bounded:=initial.val.bounded,cursor_eq:=initial.val.cursor_eq
    correct:=correct},initial.trace++run.trace⟩

 theorem slPotential_init (r : ℕ) : slPotential (slInit r)=r*Nat.clog 2 (r+1) :=by
  simp [slPotential,slInit]

 theorem buildRetainedRoutingPartition_cost {capacity r count : ℕ}
    (readEdge : Fin count→Comp (Fin r×Fin r))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+15+5*r≤capacity)
    (B : ℕ) (body : ∀i,(readEdge i).cost≤B) :
    (buildRetainedRoutingPartition readEdge before live bounded disjoint space).cost≤
      50*r+85+(B+63)*count+16*(r*Nat.clog 2 (r+1)) :=by
  let initial:=buildRetainedRoutingUF r before live bounded disjoint space
  have initCost:=buildRetainedRoutingUF_cost r before live bounded disjoint space
  obtain ⟨reference,inv,refines,runCost⟩:=runRetainedRoutingUFPass_analysis readEdge B body count 0 (by omega)
    (RoutingUFColumns.ofState initial.val.state) (slInit r) ∅ ⟨initial.val.state,rfl⟩ (slInit_inv r)
  rw [slPotential_init] at runCost
  unfold buildRetainedRoutingPartition
  simp only [Comp.invoke_val]
  dsimp only [initial] at runCost
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at initCost runCost
  omega

end SSSP.Routing
