import SSSP.Routing.RetainedRoutingDepthScanCost

/-! Materialize all routing depths in one caller-allocated scalar column, then
retain the current version. The source size is an actual loaded word argument. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingDepthAllocation {capacity : ℕ} (size : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  span : ScalarSpan capacity
  after : ScalarArena capacity
  depths : RetainedScalarArray capacity ℕ size
  owned : ScalarArrayOwnership (span::live) depths
  span_eq : depths.span=span
  bounded : ∀slot∈span::live,slot.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+3+size

noncomputable def buildRoutingDepths {capacity : ℕ} (size : ℕ)
    (readParent : Fin size→Comp ℕ) (valid : IncreasingRoutingParentWords readParent)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+size≤capacity) : Comp (RoutingDepthAllocation size before live) :=by
  let initial:=Comp.invoke fun _=>generateRetainedScalarArray .word before live bounded disjoint size space
    (fun _=>Comp.pure (0:ℕ))
  let run:=Comp.invoke fun _=>scanRoutingDepths size readParent valid size le_rfl initial.val.table initial.val.owned
  exact ⟨{
    span:=initial.val.table.span,after:=initial.val.after,depths:=run.val.val
    owned:=⟨by rw [run.val.property];exact initial.val.owned.1,initial.val.owned.2⟩
    span_eq:=run.val.property,bounded:=initial.val.live_bounded,cursor_eq:=initial.val.after_cursor },
    initial.trace++run.trace⟩

 theorem buildRoutingDepths_cost {capacity : ℕ} (size : ℕ)
    (readParent : Fin size→Comp ℕ) (valid : IncreasingRoutingParentWords readParent)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+size≤capacity)
    (B : ℕ) (body : ∀i,(readParent i).cost≤B) :
    (buildRoutingDepths size readParent valid before live bounded disjoint space).cost≤(B+27)*size+19 :=by
  let initial:=generateRetainedScalarArray .word before live bounded disjoint size space (fun _=>Comp.pure (0:ℕ))
  have initCost:=generateRetainedScalarArray_cost .word before live bounded disjoint size space
    (fun _=>Comp.pure (0:ℕ)) 0 (by intro i;exact le_rfl)
  have runCost:=scanRoutingDepths_cost size readParent valid size le_rfl initial.val.table initial.val.owned B body
  unfold buildRoutingDepths
  simp only [Comp.invoke_val]
  dsimp only [initial] at runCost
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at initCost runCost
  have arithmetic : (B+27)*size=(B+18)*size+9*size :=by ring
  rw [arithmetic]
  omega

end SSSP.Routing
