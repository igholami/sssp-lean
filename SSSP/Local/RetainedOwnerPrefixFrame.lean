import SSSP.Local.RetainedOwnerSteinerDegreeStep
import SSSP.Primitives.RetainedScalarPrefix

/-! Extend the actual readonly MST/rooting frame by an actual prefix reservation.
No columns are synthesized from semantic views and no old span is released. -/
set_option autoImplicit false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem preserveByPrefix {α β : Type} {reserved n : ℕ} {before : ScalarArena capacity}
    (allocation : RetainedPrefixAllocation α reserved before live)
    (table : RetainedScalarArray capacity β n) (permission : ScalarArrayOwnership live table) :
    ScalarArrayOwnership (allocation.table.span::live) table :=
  ⟨List.mem_cons_of_mem _ permission.1,allocation.owned.2⟩

@[inline] private def growReadonlyByPrefix {G : Multigraph} {α : Type} {reserved : ℕ}
    (input : ReadonlyGraphInput capacity G live)
    (allocation : RetainedPrefixAllocation α reserved input.arena live) :
    ReadonlyGraphInput capacity G (allocation.table.span::live) := {
  arena:=allocation.after
  nWord:=input.nWord
  mWord:=input.mWord
  nWord_eq:=input.nWord_eq
  mWord_eq:=input.mWord_eq
  node_bound:=input.node_bound
  edge_bound:=input.edge_bound
  source:=input.source
  target:=input.target
  weight:=input.weight
  source_owned:=preserveByPrefix allocation input.source input.source_owned
  target_owned:=preserveByPrefix allocation input.target input.target_owned
  weight_owned:=preserveByPrefix allocation input.weight input.weight_owned
  bounded:=by
    intro span member
    rcases List.mem_cons.mp member with same|old
    · subst span;exact le_of_eq allocation.cursor_eq.symm
    · have prior:=allocation.old_before span old
      have payload:=allocation.table.span.payload_eq
      have limit:=allocation.table.span.limit_eq
      rw [allocation.cursor_eq]
      omega
  disjoint:=allocation.owned.2
  columns_disjoint:=input.columns_disjoint
  source_spec:=input.source_spec
  target_spec:=input.target_spec
  weight_spec:=input.weight_spec }

variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
end SSSP.Local.RetainedOwnerResidual

namespace SSSP.Local.RetainedMSTSelectionInput
open SSSP.Model SSSP.Primitives SSSP.Local.RetainedOwnerResidual
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def extendPrefix {α : Type} {length : ℕ} (input : RetainedMSTSelectionInput G T root capacity live)
    (allocation : RetainedPrefixAllocation α length input.graph.arena live) :
    RetainedMSTSelectionInput G T root capacity (allocation.table.span::live) := {
  graph:=growReadonlyByPrefix input.graph allocation
  isMST:=input.isMST
  rootWord:=input.rootWord
  rootWord_eq:=input.rootWord_eq
  selectedCount:=input.selectedCount
  selectedCount_eq:=input.selectedCount_eq
  selected:=input.selected
  flags:=input.flags
  parentCode:=input.parentCode
  parentEdge:=input.parentEdge
  depth:=input.depth
  order:=input.order
  selected_owned:=preserveByPrefix allocation input.selected input.selected_owned
  flags_owned:=preserveByPrefix allocation input.flags input.flags_owned
  parentCode_owned:=preserveByPrefix allocation input.parentCode input.parentCode_owned
  parentEdge_owned:=preserveByPrefix allocation input.parentEdge input.parentEdge_owned
  depth_owned:=preserveByPrefix allocation input.depth input.depth_owned
  order_owned:=preserveByPrefix allocation input.order input.order_owned
  columns_disjoint:=input.columns_disjoint
  selected_nodup:=input.selected_nodup
  selected_spec:=input.selected_spec
  flags_spec:=input.flags_spec
  parentCode_spec:=input.parentCode_spec
  parentEdge_bound:=input.parentEdge_bound
  parentEdge_root:=input.parentEdge_root
  parentEdge_spec:=input.parentEdge_spec
  depth_spec:=input.depth_spec
  depth_bound:=input.depth_bound
  order_perm:=input.order_perm
  order_before:=input.order_before }

end SSSP.Local.RetainedMSTSelectionInput

namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace DegreeState
variable {input : RetainedMSTSelectionInput G T root capacity live}

@[inline] def extendPrefix {α : Type} {reserved : ℕ} (state : DegreeState input)
    (allocation : RetainedPrefixAllocation α reserved input.graph.arena live) : DegreeState (input.extendPrefix allocation) := {
  values:={
    pending:=state.values.pending
    marked:=state.values.marked
    pending_owned:=preserveByPrefix allocation state.values.pending state.values.pending_owned
    marked_owned:=preserveByPrefix allocation state.values.marked state.values.marked_owned
    all_disjoint:=state.values.all_disjoint }
  degree:=state.degree
  degree_owned:=preserveByPrefix allocation state.degree state.degree_owned
  all_disjoint:=state.all_disjoint }

end DegreeState
end SSSP.Local.RetainedOwnerResidual
