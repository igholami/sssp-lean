import SSSP.Primitives.RetainedScalarArray
import SSSP.Primitives.ScalarGeneration

/-! Indexed scalar production in the caller's bounded arena. The source
callback is actually invoked at every output index. No list projection,
fallback scalar or second private reservation is executed. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- Frame bounds for the complete live inventory after an allocation. -/
theorem RetainedScalarAllocation.live_bounded {capacity : ℕ} {α : Type} {n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (allocation : RetainedScalarAllocation α n before live) :
    ∀span∈allocation.table.span::live,span.limit≤allocation.after.cursor :=by
  intro span member
  rcases List.mem_cons.mp member with same|old
  · subst span;rw [allocation.cursor_eq]
  · have prior:=allocation.old_before span old
    rw [allocation.cursor_eq,allocation.table.span.limit_eq,allocation.table.span.payload_eq]
    omega

@[simp] theorem RetainedScalarAllocation.after_cursor {capacity : ℕ} {α : Type} {n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (allocation : RetainedScalarAllocation α n before live) :
    allocation.after.cursor=before.cursor+3+n :=by
  rw [allocation.cursor_eq,allocation.table.span.limit_eq,allocation.table.span.payload_eq,
    allocation.header_eq,allocation.table.span_length_eq]

noncomputable def initializeGeneratedScalars {α : Type} {capacity : ℕ}
    (kind : ScalarCell α) (span : ScalarSpan capacity) (n : ℕ)
    (lengthEq : span.length=n) (build : Fin n→Comp α) : Comp (InitializedScalarArray α n) :=by
  let run:=generateScalarsInSpanWithoutFallback kind span n lengthEq build
  exact ⟨{
    cells:=run.val
    size_eq:=generateScalarsInSpanWithoutFallback_size kind span n lengthEq build
    initialized:=by
      have full:=generateScalarsInSpanWithoutFallback_initialized kind span n lengthEq build
      have view:=generateScalarsInSpanWithoutFallback_toList kind span n lengthEq build
      rw [←view] at full
      exact full },run.trace⟩

@[simp] theorem initializeGeneratedScalars_at {α : Type} {capacity : ℕ}
    (kind : ScalarCell α) (span : ScalarSpan capacity) (n : ℕ)
    (lengthEq : span.length=n) (build : Fin n→Comp α) (i : Fin n) :
    (initializeGeneratedScalars kind span n lengthEq build).val.cells[i.val]'
      (by rw [(initializeGeneratedScalars kind span n lengthEq build).val.size_eq];exact i.isLt)=
      (build i).val :=generateScalarsInSpanWithoutFallback_at kind span n lengthEq build i

/-- The callback cost is not assumed by this constructor: its whole trace is
retained. Bounds on those actual callback computations can be applied below. -/
noncomputable def generateRetainedScalarArray {capacity : ℕ} {α : Type} (kind : ScalarCell α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (n : ℕ) (space : before.cursor+3+n≤capacity) (build : Fin n→Comp α) :
    Comp (RetainedScalarAllocation α n before live) :=
  allocateRetainedScalarArray kind before live bounded disjoint n space
    (fun span lengthEq=>initializeGeneratedScalars kind span n lengthEq build)

@[simp] theorem generateRetainedScalarArray_at {capacity : ℕ} {α : Type} (kind : ScalarCell α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (n : ℕ) (space : before.cursor+3+n≤capacity) (build : Fin n→Comp α) (i : Fin n) :
    (generateRetainedScalarArray kind before live bounded disjoint n space build).val.table.cells[i.val]'
      (by rw [(generateRetainedScalarArray kind before live bounded disjoint n space build).val.table.size_eq];exact i.isLt)=
      (build i).val :=by
  unfold generateRetainedScalarArray allocateRetainedScalarArray
  exact initializeGeneratedScalars_at kind (allocateScalarSpan before n space).val.span n
    (allocateScalarSpan before n space).val.length_eq build i

theorem generateRetainedScalarArray_cost_exact {capacity : ℕ} {α : Type} (kind : ScalarCell α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (n : ℕ) (space : before.cursor+3+n≤capacity) (build : Fin n→Comp α) :
    (generateRetainedScalarArray kind before live bounded disjoint n space build).cost=
      11+(generateScalarsInSpanWithoutFallback kind
        (allocateScalarSpan before n space).val.span n
        (allocateScalarSpan before n space).val.length_eq build).cost :=by
  unfold generateRetainedScalarArray
  rw [allocateRetainedScalarArray_cost]
  rfl

theorem generateRetainedScalarArray_cost {capacity : ℕ} {α : Type} (kind : ScalarCell α)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (n : ℕ) (space : before.cursor+3+n≤capacity) (build : Fin n→Comp α)
    (B : ℕ) (body : ∀i,(build i).cost≤B) :
    (generateRetainedScalarArray kind before live bounded disjoint n space build).cost≤(9+B)*n+15 :=by
  rw [generateRetainedScalarArray_cost_exact]
  have actual:=generateScalarsInSpanWithoutFallback_cost kind
    (allocateScalarSpan before n space).val.span n
    (allocateScalarSpan before n space).val.length_eq build B body
  omega
end SSSP.Primitives
