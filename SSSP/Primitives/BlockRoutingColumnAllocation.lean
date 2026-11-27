import SSSP.Primitives.BlockRoutingColumns

/-! Reserve three disjoint scalar columns without filling their unread cells. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure BlockRoutingColumnAllocation {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  ids : RetainedScalarPrefix capacity ℕ n
  offsets : RetainedScalarPrefix capacity ℕ n
  starts : RetainedScalarPrefix capacity ℕ n
  ids_owned : ScalarPrefixOwnership (starts.span::offsets.span::ids.span::live) ids
  offsets_owned : ScalarPrefixOwnership (starts.span::offsets.span::ids.span::live) offsets
  starts_owned : ScalarPrefixOwnership (starts.span::offsets.span::ids.span::live) starts
  ids_empty : ids.written=0
  offsets_empty : offsets.written=0
  starts_empty : starts.written=0
  cursor_eq : after.cursor=before.cursor+3+n+3+n+3+n
  bounded : ∀span∈starts.span::offsets.span::ids.span::live,span.limit≤after.cursor

@[inline] def BlockRoutingColumnAllocation.columns {capacity n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (allocation : BlockRoutingColumnAllocation n before live) :
    BlockRoutingColumns capacity n (allocation.starts.span::allocation.offsets.span::allocation.ids.span::live) where
  ids:=allocation.ids
  offsets:=allocation.offsets
  starts:=allocation.starts
  ids_owned:=allocation.ids_owned
  offsets_owned:=allocation.offsets_owned
  starts_owned:=allocation.starts_owned
  separate:=by
    have all : ([allocation.starts.span,allocation.offsets.span,allocation.ids.span]++live).Pairwise ScalarSpan.Disjoint :=allocation.starts_owned.2
    exact (List.pairwise_append.mp all).1
  offsets_written:=by rw [allocation.offsets_empty,allocation.ids_empty]
  starts_written:=by rw [allocation.starts_empty,allocation.ids_empty]

noncomputable def allocateBlockRoutingColumns {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+n+3+n+3+n≤capacity) :
    Comp (BlockRoutingColumnAllocation n before live) :=by
  let firstCall:=Comp.emit .call ()
  let first:=reserveRetainedScalarPrefix .word 0 before live bounded disjoint n (by omega)
  have cursorFirst : first.val.after.cursor=before.cursor+3+n :=by
    rw [first.val.cursor_eq,first.val.table.span.limit_eq,first.val.table.span.payload_eq,
      first.val.header_eq,first.val.table.span_length_eq]
  have boundedFirst : ∀span∈first.val.table.span::live,span.limit≤first.val.after.cursor :=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span;exact first.val.cursor_eq.symm.le
    · have h:=bounded span old;rw [cursorFirst];omega
  let secondCall:=Comp.emit .call ()
  let second:=reserveRetainedScalarPrefix .word 0 first.val.after (first.val.table.span::live)
    boundedFirst first.val.owned.2 n (by rw [cursorFirst];omega)
  have cursorSecond : second.val.after.cursor=first.val.after.cursor+3+n :=by
    rw [second.val.cursor_eq,second.val.table.span.limit_eq,second.val.table.span.payload_eq,
      second.val.header_eq,second.val.table.span_length_eq]
  have boundedSecond : ∀span∈second.val.table.span::first.val.table.span::live,span.limit≤second.val.after.cursor :=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span;exact second.val.cursor_eq.symm.le
    · have h:=boundedFirst span old;rw [cursorSecond];omega
  let thirdCall:=Comp.emit .call ()
  let third:=reserveRetainedScalarPrefix .word 0 second.val.after (second.val.table.span::first.val.table.span::live)
    boundedSecond second.val.owned.2 n (by rw [cursorSecond,cursorFirst];exact space)
  have cursorThird : third.val.after.cursor=second.val.after.cursor+3+n :=by
    rw [third.val.cursor_eq,third.val.table.span.limit_eq,third.val.table.span.payload_eq,
      third.val.header_eq,third.val.table.span_length_eq]
  let result : BlockRoutingColumnAllocation n before live := {
    after:=third.val.after
    ids:=first.val.table
    offsets:=second.val.table
    starts:=third.val.table
    ids_owned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ first.val.owned.1),third.val.owned.2⟩
    offsets_owned:=⟨List.mem_cons_of_mem _ second.val.owned.1,third.val.owned.2⟩
    starts_owned:=third.val.owned
    ids_empty:=rfl
    offsets_empty:=rfl
    starts_empty:=rfl
    cursor_eq:=by rw [cursorThird,cursorSecond,cursorFirst]
    bounded:=by
      intro span member
      rcases List.mem_cons.mp member with same|old
      · subst span;exact third.val.cursor_eq.symm.le
      · have h:=boundedSecond span old;rw [cursorThird];omega }
  exact ⟨result,firstCall.trace++first.trace++secondCall.trace++second.trace++thirdCall.trace++third.trace⟩

theorem allocateBlockRoutingColumns_cost {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+n+3+n+3+n≤capacity) :
    (allocateBlockRoutingColumns n before live bounded disjoint space).cost=36 :=by
  unfold allocateBlockRoutingColumns
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.emit_cost,reserveRetainedScalarPrefix_cost]
end SSSP.Primitives
