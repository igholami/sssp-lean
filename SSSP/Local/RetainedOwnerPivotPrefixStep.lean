import SSSP.Local.RetainedOwnerPrefixFrame
import SSSP.Local.RetainedOwnerSteinerDegreeStepSemantics

/-! Append actual pivot IDs into an initialized retained prefix. The source
columns stay readonly; no mathematical pivot-list view is evaluated. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedScalarPrefix
variable {capacity n m : ℕ} {α : Type}
@[inline] def castReserved (table : RetainedScalarPrefix capacity α n) (same : n=m) :
    RetainedScalarPrefix capacity α m:=same ▸ table
@[simp] theorem castReserved_span (table : RetainedScalarPrefix capacity α n) (same : n=m) :
    (table.castReserved same).span=table.span:=by cases same;rfl
@[simp] theorem castReserved_written (table : RetainedScalarPrefix capacity α n) (same : n=m) :
    (table.castReserved same).written=table.written:=by cases same;rfl
@[simp] theorem castReserved_cells (table : RetainedScalarPrefix capacity α n) (same : n=m) :
    (table.castReserved same).cells=table.cells:=by cases same;rfl
 theorem castReserved_owned {live : List (ScalarSpan capacity)} (table : RetainedScalarPrefix capacity α n)
    (same : n=m) (owned : SSSP.Primitives.ScalarPrefixOwnership live table) :
    SSSP.Primitives.ScalarPrefixOwnership live (table.castReserved same) :=by cases same;exact owned
end SSSP.Primitives.RetainedScalarPrefix

namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure PivotPrefixState (input : RetainedMSTSelectionInput G T root capacity live) where
  source : DegreeState input
  table : RetainedScalarPrefix capacity (Fin G.n) G.n
  owned : ScalarPrefixOwnership live table
  all_disjoint : [table.span,source.degree.span,source.values.marked.span,source.values.pending.span,
    input.graph.source.span,input.graph.target.span,input.graph.weight.span,input.selected.span,input.flags.span,
    input.parentCode.span,input.parentEdge.span,input.depth.span,input.order.span].Pairwise ScalarSpan.Disjoint

namespace PivotPrefixState
variable {input : RetainedMSTSelectionInput G T root capacity live}

@[inline] def fromReservation {reserved : ℕ} (source : DegreeState input)
    (reservation : RetainedPrefixAllocation (Fin G.n) reserved input.graph.arena live) (same : reserved=G.n) :
    PivotPrefixState (input.extendPrefix reservation) := {
  source:=source.extendPrefix reservation
  table:=reservation.table.castReserved same
  owned:=RetainedScalarPrefix.castReserved_owned _ _ reservation.owned
  all_disjoint:=by
    change ((reservation.table.castReserved same).span::[source.degree.span,source.values.marked.span,
      source.values.pending.span,input.graph.source.span,input.graph.target.span,input.graph.weight.span,
      input.selected.span,input.flags.span,input.parentCode.span,input.parentEdge.span,input.depth.span,input.order.span]).Pairwise ScalarSpan.Disjoint
    rw [RetainedScalarPrefix.castReserved_span]
    apply List.pairwise_cons.mpr
    refine ⟨?_,source.all_disjoint⟩
    intro span member
    apply Or.inr
    apply reservation.old_before
    rcases List.mem_cons.mp member with degree|old
    · subst span;exact source.degree_owned.1
    · exact State.columns_mem input source.values span old }

@[inline] def append (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) :
    Comp (PivotPrefixState input) :=by
  let stored:=appendRetainedScalarPrefix state.table state.owned v room
  exact {
    val:={
      source:=state.source
      table:=stored.val
      owned:=appendRetainedScalarPrefix_owned state.table state.owned v room
      all_disjoint:=by simpa only [stored,appendRetainedScalarPrefix_span] using state.all_disjoint}
    trace:=stored.trace }
@[simp] theorem append_written (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) :
    (state.append v room).val.table.written=state.table.written+1:=appendRetainedScalarPrefix_written state.table state.owned v room
@[simp] theorem append_source (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) :
    (state.append v room).val.source=state.source:=rfl
@[simp] theorem append_cost (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) :
    (state.append v room).cost=5:=appendRetainedScalarPrefix_cost state.table state.owned v room
end PivotPrefixState

@[inline] def collectPivotAt (input : RetainedMSTSelectionInput G T root capacity live)
    (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) : Comp (PivotPrefixState input) :=
  Comp.bind (readRetainedScalar state.source.values.marked state.source.values.marked_owned v) fun marked =>
  Comp.bind (Comp.branchValue marked) fun selected =>
    if selected then state.append v room else Comp.pure state

 theorem collectPivotAt_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) :
    (collectPivotAt input state v room).cost≤10 :=by
  unfold collectPivotAt
  simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.branchValue_cost]
  split <;> simp only [PivotPrefixState.append_cost,Comp.pure_cost] <;> omega

 theorem collectPivotAt_written (input : RetainedMSTSelectionInput G T root capacity live)
    (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) :
    (collectPivotAt input state v room).val.table.written≤state.table.written+1 :=by
  unfold collectPivotAt
  simp only [Comp.bind_val']
  split <;> simp only [PivotPrefixState.append_written,Comp.pure_val] <;> omega

 theorem collectPivotAt_source (input : RetainedMSTSelectionInput G T root capacity live)
    (state : PivotPrefixState input) (v : Fin G.n) (room : state.table.written<G.n) :
    (collectPivotAt input state v room).val.source=state.source :=by
  unfold collectPivotAt
  simp only [Comp.bind_val']
  split <;> simp only [PivotPrefixState.append_source,Comp.pure_val]

end SSSP.Local.RetainedOwnerResidual
