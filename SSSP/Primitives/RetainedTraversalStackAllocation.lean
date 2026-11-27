import SSSP.Primitives.RetainedTraversalStack

/-! Reserve two disjoint, initially unread scalar columns for explicit DFS
frames. Only append operations expose cells to later stack reads. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure TraversalStackAllocation {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  nodes : RetainedScalarPrefix capacity ℕ n
  links : RetainedScalarPrefix capacity ℕ n
  nodes_owned : ScalarPrefixOwnership (links.span::nodes.span::live) nodes
  links_owned : ScalarPrefixOwnership (links.span::nodes.span::live) links
  separate : nodes.span.Disjoint links.span
  nodes_empty : nodes.written=0
  links_empty : links.written=0
  cursor_eq : after.cursor=before.cursor+3+n+3+n
  bounded : ∀span∈links.span::nodes.span::live,span.limit≤after.cursor

@[inline] def TraversalStackAllocation.stack {capacity n : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : TraversalStackAllocation n before live) :
    RetainedTraversalStack capacity n (allocation.links.span::allocation.nodes.span::live) where
  nodes:=allocation.nodes
  links:=allocation.links
  nodes_owned:=allocation.nodes_owned
  links_owned:=allocation.links_owned
  separate:=allocation.separate
  same_height:=by rw [allocation.links_empty,allocation.nodes_empty]
  nodes_valid:=by intro i readable;rw [allocation.nodes_empty] at readable;omega
  links_valid:=by intro i readable;rw [allocation.links_empty] at readable;omega

noncomputable def allocateTraversalStack {capacity : ℕ} (size : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+size+3+size≤capacity) : Comp (TraversalStackAllocation size before live) :=by
  let nodeCall:=Comp.emit .call ()
  let nodes:=reserveRetainedScalarPrefix .word 0 before live bounded disjoint size (by omega)
  have nodeCursor : nodes.val.after.cursor=before.cursor+3+size :=by
    rw [nodes.val.cursor_eq,nodes.val.table.span.limit_eq,nodes.val.table.span.payload_eq,
      nodes.val.header_eq,nodes.val.table.span_length_eq]
  have nodeBounded : ∀span∈nodes.val.table.span::live,span.limit≤nodes.val.after.cursor :=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span;exact nodes.val.cursor_eq.symm.le
    · have oldBound:=bounded span old;rw [nodeCursor];omega
  let linkCall:=Comp.emit .call ()
  let links:=reserveRetainedScalarPrefix .word 0 nodes.val.after (nodes.val.table.span::live)
    nodeBounded nodes.val.owned.2 size (by rw [nodeCursor];exact space)
  have linkCursor : links.val.after.cursor=nodes.val.after.cursor+3+size :=by
    rw [links.val.cursor_eq,links.val.table.span.limit_eq,links.val.table.span.payload_eq,
      links.val.header_eq,links.val.table.span_length_eq]
  let result : TraversalStackAllocation size before live := {
    after:=links.val.after
    nodes:=nodes.val.table
    links:=links.val.table
    nodes_owned:=⟨List.mem_cons_of_mem _ nodes.val.owned.1,links.val.owned.2⟩
    links_owned:=links.val.owned
    separate:=by apply Or.inl;rw [links.val.header_eq,←nodes.val.cursor_eq]
    nodes_empty:=rfl
    links_empty:=rfl
    cursor_eq:=by rw [linkCursor,nodeCursor]
    bounded:=by
      intro span member
      rcases List.mem_cons.mp member with same|old
      · subst span;exact links.val.cursor_eq.symm.le
      · have oldBound:=nodeBounded span old;rw [linkCursor];omega }
  exact ⟨result,nodeCall.trace++nodes.trace++linkCall.trace++links.trace⟩

theorem allocateTraversalStack_cost {capacity : ℕ} (size : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+size+3+size≤capacity) :
    (allocateTraversalStack size before live bounded disjoint space).cost=24 :=by
  unfold allocateTraversalStack
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.emit_cost,reserveRetainedScalarPrefix_cost]
end SSSP.Primitives
