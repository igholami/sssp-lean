import SSSP.Local.RetainedOwnerResidualInitialization
import SSSP.Local.RetainedOwnerResidualStepSemantics

/-! Erased shape/ownership transport of the two actually initialized columns.
No cells or spans are synthesized by this adapter. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem inputColumns_mem (input : RetainedMSTSelectionInput G T root capacity live)
    (span : ScalarSpan capacity)
    (member : span∈[input.graph.source.span,input.graph.target.span,input.graph.weight.span,
      input.selected.span,input.flags.span,input.parentCode.span,input.parentEdge.span,input.depth.span,input.order.span]) :
    span∈live :=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h <;> subst span
  · exact input.graph.source_owned.1
  · exact input.graph.target_owned.1
  · exact input.graph.weight_owned.1
  · exact input.selected_owned.1
  · exact input.flags_owned.1
  · exact input.parentCode_owned.1
  · exact input.parentEdge_owned.1
  · exact input.depth_owned.1
  · exact input.order_owned.1

namespace InitialColumns
variable {input : RetainedMSTSelectionInput G T root capacity live}

@[inline] def extendedInput (columns : InitialColumns input) :
    RetainedMSTSelectionInput G T root capacity (columns.marked.table.span::columns.pending.table.span::live) :=
  (input.extend columns.pending).extend columns.marked

@[inline] def state (columns : InitialColumns input) : State columns.extendedInput := {
  pending:=columns.pending.table.castLength columns.nodeWord_eq
  marked:=columns.marked.table.castLength columns.nodeWord_eq
  pending_owned:=RetainedScalarArray.castLength_owned _ _
    (columns.marked.preserveOwnership columns.pending.table columns.pending.owned)
  marked_owned:=RetainedScalarArray.castLength_owned _ _ columns.marked.owned
  all_disjoint:=by
    change [((columns.marked.table).castLength columns.nodeWord_eq).span,
      ((columns.pending.table).castLength columns.nodeWord_eq).span,
      input.graph.source.span,input.graph.target.span,input.graph.weight.span,input.selected.span,input.flags.span,
      input.parentCode.span,input.parentEdge.span,input.depth.span,input.order.span].Pairwise ScalarSpan.Disjoint
    simp only [RetainedScalarArray.castLength_span]
    apply List.pairwise_cons.mpr
    constructor
    · intro span member
      apply Or.inr
      apply columns.marked.old_before
      apply List.mem_cons.mpr
      rcases List.mem_cons.mp member with h|h
      · exact Or.inl h
      · exact Or.inr (inputColumns_mem input span h)
    · apply List.pairwise_cons.mpr
      constructor
      · intro span member
        exact Or.inr (columns.pending.old_before span (inputColumns_mem input span member))
      · exact input.columns_disjoint }

 theorem state_pending (columns : InitialColumns input) (v : Fin G.n) :
    columns.state.pendingValue v=1 :=by
  change (columns.pending.table.castLength columns.nodeWord_eq).cells[v.val]'_=1
  simpa only [RetainedScalarArray.castLength_cells] using
    columns.pending_initial ⟨v.val,by rw [columns.nodeWord_eq];exact v.isLt⟩

 theorem state_marked (columns : InitialColumns input) (v : Fin G.n) :
    columns.state.markedValue v=false :=by
  change (columns.marked.table.castLength columns.nodeWord_eq).cells[v.val]'_=false
  simpa only [RetainedScalarArray.castLength_cells] using
    columns.marked_initial ⟨v.val,by rw [columns.nodeWord_eq];exact v.isLt⟩

end InitialColumns
end SSSP.Local.RetainedOwnerResidual
