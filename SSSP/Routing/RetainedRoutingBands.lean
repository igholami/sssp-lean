import SSSP.Routing.RetainedRoutingBandInitialization

/-! Materialize every assigned band and the used anchor prefix by one forward
scan over the actual indexed weight reader. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingBandsResult {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  anchorSpan : ScalarSpan capacity
  assignedSpan : ScalarSpan capacity
  after : ScalarArena capacity
  processed : ℕ
  current : RoutingBandColumns capacity n processed (assignedSpan::anchorSpan::live)
  processed_eq : processed=n
  bounded : ∀span∈assignedSpan::anchorSpan::live,span.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+6+2*n

noncomputable def buildRoutingBands {capacity : ℕ} (n : ℕ)
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) : Comp (RoutingBandsResult n before live) :=by
  let initial:=Comp.invoke fun _=>buildRoutingBandColumns n before live bounded disjoint space
  let run:=Comp.invoke fun _=>runRoutingBandPass readWeight exponent n 0 (by omega) initial.val.current
  exact ⟨{
    anchorSpan:=initial.val.anchorSpan,assignedSpan:=initial.val.assignedSpan,after:=initial.val.after
    processed:=run.val.1,current:=run.val.2,processed_eq:=by
      simpa only [run,Comp.invoke_val,Nat.zero_add] using runRoutingBandPass_cursor readWeight exponent n 0 (by omega) initial.val.current
    bounded:=initial.val.bounded,cursor_eq:=initial.val.cursor_eq },initial.trace++run.trace⟩

 theorem buildRoutingBands_cost {capacity : ℕ} (n : ℕ)
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) (B : ℕ) (body : ∀i,(readWeight i).cost≤B) :
    (buildRoutingBands n readWeight exponent before live bounded disjoint space).cost≤(B+5*exponent+42)*n+37 :=by
  let initial:=buildRoutingBandColumns n before live bounded disjoint space
  have hi:=buildRoutingBandColumns_cost n before live bounded disjoint space
  have hr:=runRoutingBandPass_cost readWeight exponent n 0 (by omega) initial.val.current B body
  unfold buildRoutingBands
  simp only [Comp.invoke_val]
  dsimp only [initial] at hr
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at hi hr
  have arithmetic : (B+5*exponent+42)*n=(B+5*exponent+24)*n+18*n :=by ring
  rw [arithmetic]
  omega

end SSSP.Routing
