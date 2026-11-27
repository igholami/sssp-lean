import SSSP.Primitives.RegisterSFMState
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Model.ControlPrimitives

/-! Bounded word-handle columns initialized in distinct retained arena spans. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] initializeRetainedScalarArray

namespace RetainedScalarAllocation

theorem sfm_cursor {capacity n : ℕ} {α : Type} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : RetainedScalarAllocation α n before live) :
    allocation.after.cursor = before.cursor + 3 + n := by
  rw [allocation.cursor_eq, allocation.table.span.limit_eq, allocation.table.span.payload_eq,
    allocation.table.span_length_eq, allocation.header_eq]

theorem sfm_live_bound {capacity n : ℕ} {α : Type} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : RetainedScalarAllocation α n before live) :
    ∀ span ∈ allocation.table.span :: live, span.limit ≤ allocation.after.cursor := by
  intro span membership
  rcases List.mem_cons.mp membership with rfl | older
  · exact allocation.cursor_eq.symm.le
  · have ho := allocation.old_before span older
    have hh := allocation.header_eq
    have he := allocation.table.span.payload_eq
    have hl := allocation.table.span.limit_eq
    have hc := allocation.cursor_eq
    omega

end RetainedScalarAllocation

structure SFMHandleAllocation {capacity : ℕ} (slots limit : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  raw : RetainedScalarAllocation ℕ slots before live
  bounded : ∀ i : Fin slots, raw.table.cells[i.val]'(by rw [raw.table.size_eq]; exact i.isLt) < limit

namespace SFMHandleAllocation

/-- Group the existing table handle and its erased validity certificate. -/
def column {capacity slots limit : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : SFMHandleAllocation slots limit before live) :
    SFMHandleColumn capacity slots limit (allocation.raw.table.span :: live) := {
  table := allocation.raw.table
  owned := allocation.raw.owned
  valid := fun i hi => allocation.bounded ⟨i, hi⟩ }

end SFMHandleAllocation

@[inline] def initializeSFMHandleColumn {capacity : ℕ} (slots limit : ℕ) (positive : 0 < limit)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor + 3 + slots ≤ capacity) :
    Comp (SFMHandleAllocation slots limit before live) :=
  (Comp.invoke fun _ => initializeRetainedScalarArray ScalarCell.word 0 before live
    bounded disjoint slots space).bindCertified fun raw equality =>
    Comp.pure {
      raw := raw
      bounded := by
        cases equality
        intro i
        have hz := initializeRetainedScalarArray_at ScalarCell.word 0 before live
          bounded disjoint slots space i
        change (initializeRetainedScalarArray ScalarCell.word 0 before live
          bounded disjoint slots space).val.table.cells[i.val]'_ < limit
        rw [hz]
        exact positive }

theorem initializeSFMHandleColumn_at {capacity : ℕ} (slots limit : ℕ) (positive : 0<limit)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+slots≤capacity) (i : Fin slots) :
    (initializeSFMHandleColumn slots limit positive before live bounded disjoint space).val.raw.table.cells[i.val]'
      (by rw [(initializeSFMHandleColumn slots limit positive before live bounded disjoint space).val.raw.table.size_eq];exact i.isLt)=0 := by
  simp only [initializeSFMHandleColumn,Comp.bindCertified_val,Comp.pure_val,Comp.invoke_val]
  exact initializeRetainedScalarArray_at ScalarCell.word 0 before live bounded disjoint slots space i

theorem initializeSFMHandleColumn_cost {capacity : ℕ} (slots limit : ℕ) (positive : 0 < limit)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor + 3 + slots ≤ capacity) :
    (initializeSFMHandleColumn slots limit positive before live bounded disjoint space).cost =
      8 * slots + 16 := by
  simp only [initializeSFMHandleColumn, Comp.bindCertified_cost, Comp.invoke_cost,
    initializeRetainedScalarArray_cost, Comp.pure_cost]
  omega

end SSSP.Primitives
