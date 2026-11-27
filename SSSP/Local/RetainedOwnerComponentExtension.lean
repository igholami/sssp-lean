import SSSP.Local.RetainedOwnerComponents

/-! Extend a live component-label state by a genuinely allocated scalar span.
This aliases existing fixed descriptors and preserves every current cell. -/
set_option autoImplicit false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace ComponentState
variable {input : RetainedMSTSelectionInput G T root capacity live}
@[inline] def extend {α : Type} {size : ℕ} (state : ComponentState input)
    (allocation : RetainedScalarAllocation α size input.graph.arena live) : ComponentState (input.extend allocation) := {
  source:=state.source.extend allocation
  labels:=state.labels
  labels_owned:=allocation.preserveOwnership state.labels state.labels_owned }
@[simp] theorem extend_labels {α : Type} {size : ℕ} (state : ComponentState input)
    (allocation : RetainedScalarAllocation α size input.graph.arena live) :
    (state.extend allocation).labels=state.labels :=rfl
@[simp] theorem extend_marked {α : Type} {size : ℕ} (state : ComponentState input)
    (allocation : RetainedScalarAllocation α size input.graph.arena live) :
    (state.extend allocation).source.marked=state.source.marked :=rfl
end ComponentState
end SSSP.Local.RetainedOwnerResidual
