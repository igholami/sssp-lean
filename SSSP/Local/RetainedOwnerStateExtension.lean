import SSSP.Local.RetainedOwnerResidualStepSemantics

/-! Preserve the existing owner columns when the ambient frame allocates a
new live scalar column. This is descriptor/erased ownership transport only. -/
set_option autoImplicit false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace State
variable {input : RetainedMSTSelectionInput G T root capacity live}

@[inline] def extend {α : Type} {length : ℕ} (state : State input)
    (allocation : RetainedScalarAllocation α length input.graph.arena live) : State (input.extend allocation) := {
  pending:=state.pending
  marked:=state.marked
  pending_owned:=allocation.preserveOwnership state.pending state.pending_owned
  marked_owned:=allocation.preserveOwnership state.marked state.marked_owned
  all_disjoint:=state.all_disjoint }

 theorem columns_mem (input : RetainedMSTSelectionInput G T root capacity live) (state : State input)
    (span : ScalarSpan capacity)
    (member : span∈[state.marked.span,state.pending.span,input.graph.source.span,input.graph.target.span,input.graph.weight.span,
      input.selected.span,input.flags.span,input.parentCode.span,input.parentEdge.span,input.depth.span,input.order.span]) :
    span∈live :=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h <;> subst span
  · exact state.marked_owned.1
  · exact state.pending_owned.1
  · exact input.graph.source_owned.1
  · exact input.graph.target_owned.1
  · exact input.graph.weight_owned.1
  · exact input.selected_owned.1
  · exact input.flags_owned.1
  · exact input.parentCode_owned.1
  · exact input.parentEdge_owned.1
  · exact input.depth_owned.1
  · exact input.order_owned.1

@[simp] theorem extend_pending {α : Type} {length : ℕ} (state : State input)
    (allocation : RetainedScalarAllocation α length input.graph.arena live) :
    (state.extend allocation).pending=state.pending :=rfl
@[simp] theorem extend_marked {α : Type} {length : ℕ} (state : State input)
    (allocation : RetainedScalarAllocation α length input.graph.arena live) :
    (state.extend allocation).marked=state.marked :=rfl

end State
end SSSP.Local.RetainedOwnerResidual
