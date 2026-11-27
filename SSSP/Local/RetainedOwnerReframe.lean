import SSSP.Local.RetainedOwnerSteinerDegreeStep

/-! Administrative transport of existing scalar descriptors to a genuinely
advanced caller arena. It allocates no cells and synthesizes no graph data.
The caller supplies membership of every old live span in the actual new frame. -/
set_option autoImplicit false
namespace SSSP.Local.RetainedMSTSelectionInput
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
  {live nextLive : List (ScalarSpan capacity)}

@[inline] def reframe (input : RetainedMSTSelectionInput G T root capacity live)
    (arena : ScalarArena capacity) (bounded : ∀span∈nextLive,span.limit≤arena.cursor)
    (disjoint : nextLive.Pairwise ScalarSpan.Disjoint)
    (old_mem : ∀span∈live,span∈nextLive) : RetainedMSTSelectionInput G T root capacity nextLive :=by
  have preservePermission {α : Type} {n : ℕ} (table : RetainedScalarArray capacity α n)
      (permission : ScalarArrayOwnership live table) : ScalarArrayOwnership nextLive table :=
    ⟨old_mem table.span permission.1,disjoint⟩
  exact {
    graph:={
      arena:=arena
      nWord:=input.graph.nWord
      mWord:=input.graph.mWord
      nWord_eq:=input.graph.nWord_eq
      mWord_eq:=input.graph.mWord_eq
      node_bound:=input.graph.node_bound
      edge_bound:=input.graph.edge_bound
      source:=input.graph.source
      target:=input.graph.target
      weight:=input.graph.weight
      source_owned:=preservePermission input.graph.source input.graph.source_owned
      target_owned:=preservePermission input.graph.target input.graph.target_owned
      weight_owned:=preservePermission input.graph.weight input.graph.weight_owned
      bounded:=bounded
      disjoint:=disjoint
      columns_disjoint:=input.graph.columns_disjoint
      source_spec:=input.graph.source_spec
      target_spec:=input.graph.target_spec
      weight_spec:=input.graph.weight_spec }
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
    selected_owned:=preservePermission input.selected input.selected_owned
    flags_owned:=preservePermission input.flags input.flags_owned
    parentCode_owned:=preservePermission input.parentCode input.parentCode_owned
    parentEdge_owned:=preservePermission input.parentEdge input.parentEdge_owned
    depth_owned:=preservePermission input.depth input.depth_owned
    order_owned:=preservePermission input.order input.order_owned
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
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
  {live nextLive : List (ScalarSpan capacity)}

@[inline] def State.reframe {input : RetainedMSTSelectionInput G T root capacity live}
    (state : State input) (arena : ScalarArena capacity)
    (bounded : ∀span∈nextLive,span.limit≤arena.cursor)
    (disjoint : nextLive.Pairwise ScalarSpan.Disjoint)
    (old_mem : ∀span∈live,span∈nextLive) : State (input.reframe arena bounded disjoint old_mem) := {
  pending:=state.pending
  marked:=state.marked
  pending_owned:=⟨old_mem _ state.pending_owned.1,disjoint⟩
  marked_owned:=⟨old_mem _ state.marked_owned.1,disjoint⟩
  all_disjoint:=state.all_disjoint }

@[inline] def DegreeState.reframe {input : RetainedMSTSelectionInput G T root capacity live}
    (state : DegreeState input) (arena : ScalarArena capacity)
    (bounded : ∀span∈nextLive,span.limit≤arena.cursor)
    (disjoint : nextLive.Pairwise ScalarSpan.Disjoint)
    (old_mem : ∀span∈live,span∈nextLive) : DegreeState (input.reframe arena bounded disjoint old_mem) := {
  values:=state.values.reframe arena bounded disjoint old_mem
  degree:=state.degree
  degree_owned:=⟨old_mem _ state.degree_owned.1,disjoint⟩
  all_disjoint:=state.all_disjoint }

end SSSP.Local.RetainedOwnerResidual
