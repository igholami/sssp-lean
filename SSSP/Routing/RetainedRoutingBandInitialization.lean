import SSSP.Routing.RetainedRoutingBandPassCost

/-! Allocate actual fixed band/anchor columns in the caller arena. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingBandAllocation {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  anchorSpan : ScalarSpan capacity
  assignedSpan : ScalarSpan capacity
  after : ScalarArena capacity
  current : RoutingBandColumns capacity n 0 (assignedSpan::anchorSpan::live)
  bounded : ∀span∈assignedSpan::anchorSpan::live,span.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+6+2*n

noncomputable def buildRoutingBandColumns {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) : Comp (RoutingBandAllocation n before live) :=by
  let anchors:=Comp.invoke fun _=>generateRetainedScalarArray .real before live bounded disjoint n
    (by omega) (fun _=>Comp.pure (0:ℝ))
  let assigned:=Comp.invoke fun _=>generateRetainedScalarArray .word anchors.val.after _
    anchors.val.live_bounded anchors.val.owned.2 n
    (by have:=anchors.val.after_cursor;omega) (fun _=>Comp.pure (0:ℕ))
  let zero:=Comp.emit .wordAdd (0+0)
  let current : RoutingBandColumns capacity n 0 _ :={
    anchors:=anchors.val.table,assigned:=assigned.val.table
    anchorsOwned:=assigned.val.preserveOwnership _ anchors.val.owned,assignedOwned:=assigned.val.owned
    separate:=Or.inl (assigned.val.old_before _ (List.mem_cons_self ..))
    used:=zero.val,used_le:=le_rfl,currentBand:=zero.val,current_valid:=by intro h;change 0<0 at h;omega
    upper:=0 }
  exact ⟨{
    anchorSpan:=anchors.val.table.span,assignedSpan:=assigned.val.table.span,after:=assigned.val.after
    current:=current,bounded:=assigned.val.live_bounded,cursor_eq:=by
      have a:=anchors.val.after_cursor;have b:=assigned.val.after_cursor;omega },
    anchors.trace++assigned.trace++zero.trace⟩

 theorem buildRoutingBandColumns_cost {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) :
    (buildRoutingBandColumns n before live bounded disjoint space).cost≤18*n+33 :=by
  let anchors:=Comp.invoke fun _=>generateRetainedScalarArray .real before live bounded disjoint n
    (by omega) (fun _=>Comp.pure (0:ℝ))
  let assigned:=Comp.invoke fun _=>generateRetainedScalarArray .word anchors.val.after _
    anchors.val.live_bounded anchors.val.owned.2 n
    (by have:=anchors.val.after_cursor;omega) (fun _=>Comp.pure (0:ℕ))
  have ha : anchors.cost≤9*n+16 :=by
    have h:=generateRetainedScalarArray_cost .real before live bounded disjoint n (by omega)
      (fun _=>Comp.pure (0:ℝ)) 0 (fun _=>le_rfl)
    dsimp only [anchors]
    rw [Comp.invoke_cost]
    omega
  have hb : assigned.cost≤9*n+16 :=by
    have h:=generateRetainedScalarArray_cost .word anchors.val.after _ anchors.val.live_bounded anchors.val.owned.2 n
      (by have:=anchors.val.after_cursor;omega) (fun _=>Comp.pure (0:ℕ)) 0 (fun _=>le_rfl)
    dsimp only [assigned]
    rw [Comp.invoke_cost]
    omega
  have total : (buildRoutingBandColumns n before live bounded disjoint space).cost=anchors.cost+assigned.cost+1 :=by
    unfold buildRoutingBandColumns
    dsimp only [anchors,assigned,Comp.invoke_val]
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  rw [total]
  omega

end SSSP.Routing
