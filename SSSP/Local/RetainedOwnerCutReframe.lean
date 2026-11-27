import SSSP.Local.RetainedOwnerCutInitialization
import SSSP.Local.RetainedOwnerReframe

/-! Preserve current owner state while extending its actual live inventory.
All functions below alias retained descriptors; their certificates are erased. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
  {live nextLive : List (ScalarSpan capacity)}

@[inline] def ComponentState.reframe {input : RetainedMSTSelectionInput G T root capacity live}
    (state : ComponentState input) (arena : ScalarArena capacity)
    (bounded : ∀span∈nextLive,span.limit≤arena.cursor) (disjoint : nextLive.Pairwise ScalarSpan.Disjoint)
    (old_mem : ∀span∈live,span∈nextLive) : ComponentState (input.reframe arena bounded disjoint old_mem) := {
  source:=state.source.reframe arena bounded disjoint old_mem
  labels:=state.labels
  labels_owned:=⟨old_mem _ state.labels_owned.1,disjoint⟩ }

@[inline] def BoundaryState.reframe {input : RetainedMSTSelectionInput G T root capacity live}
    (state : BoundaryState input) (arena : ScalarArena capacity)
    (bounded : ∀span∈nextLive,span.limit≤arena.cursor) (disjoint : nextLive.Pairwise ScalarSpan.Disjoint)
    (old_mem : ∀span∈live,span∈nextLive) : BoundaryState (input.reframe arena bounded disjoint old_mem) := {
  components:=state.components.reframe arena bounded disjoint old_mem
  firstPivot:=state.firstPivot
  firstChild:=state.firstChild
  secondPivot:=state.secondPivot
  secondChild:=state.secondChild
  firstPivot_owned:=⟨old_mem _ state.firstPivot_owned.1,disjoint⟩
  firstChild_owned:=⟨old_mem _ state.firstChild_owned.1,disjoint⟩
  secondPivot_owned:=⟨old_mem _ state.secondPivot_owned.1,disjoint⟩
  secondChild_owned:=⟨old_mem _ state.secondChild_owned.1,disjoint⟩ }

@[inline] def OwnerCutState.reframe {input : RetainedMSTSelectionInput G T root capacity live}
    (state : OwnerCutState input) (arena : ScalarArena capacity)
    (bounded : ∀span∈nextLive,span.limit≤arena.cursor) (disjoint : nextLive.Pairwise ScalarSpan.Disjoint)
    (old_mem : ∀span∈live,span∈nextLive) : OwnerCutState (input.reframe arena bounded disjoint old_mem) := {
  boundaries:=state.boundaries.reframe arena bounded disjoint old_mem
  boundaryBounds:=by intro row;exact state.boundaryBounds row
  boundaryPairs:=by
    intro row pivot
    constructor
    · intro seen
      obtain ⟨child,code,event⟩:=(state.boundaryPairs row pivot).1 seen
      exact ⟨child,code,event⟩
    · intro seen
      obtain ⟨child,code,event⟩:=(state.boundaryPairs row pivot).2 seen
      exact ⟨child,code,event⟩
  cuts:=state.cuts
  owned:=⟨old_mem _ state.owned.1,disjoint⟩ }

end SSSP.Local.RetainedOwnerResidual
