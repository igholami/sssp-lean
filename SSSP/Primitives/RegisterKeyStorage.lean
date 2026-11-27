import SSSP.Primitives.RegisterKeyColumns
import SSSP.Primitives.SFMRetainedInitialization
import SSSP.Model.ControlPrimitives

/-! Four distinct initialized key columns allocated in a caller-owned arena.
The allocation records contain the computed handles; ghost live inventories
occur only in their permission indices and correctness certificates.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] initializeRetainedScalarArray


structure RegisterKeyAllocation {capacity : ℕ} (slots k : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  flags : RetainedScalarAllocation Bool slots before live
  positive : RetainedScalarAllocation ℝ slots flags.after (flags.table.span :: live)
  negative : RetainedScalarAllocation ℝ slots positive.after (positive.table.span :: flags.table.span :: live)
  indices : RetainedScalarAllocation ℕ slots negative.after
    (negative.table.span :: positive.table.span :: flags.table.span :: live)
  nonempty : 0 < k
  flags_false : ∀ i : Fin slots, flags.table.cells[i.val]'(by rw [flags.table.size_eq]; exact i.isLt) = false
  indices_zero : ∀ i : Fin slots, indices.table.cells[i.val]'(by rw [indices.table.size_eq]; exact i.isLt) = 0

namespace RegisterKeyAllocation

/-- Group already computed handles. This does not allocate another stored
record or copy any payload cells; its inventory is a proof index. -/
def columns {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : RegisterKeyAllocation slots k before live) :
    RegisterKeyColumns capacity slots k
      (allocation.indices.table.span :: allocation.negative.table.span ::
        allocation.positive.table.span :: allocation.flags.table.span :: live) where
  finite := allocation.flags.table
  positive := allocation.positive.table
  negative := allocation.negative.table
  index := allocation.indices.table
  finite_owned := allocation.indices.preserveOwnership _
    (allocation.negative.preserveOwnership _
      (allocation.positive.preserveOwnership _ allocation.flags.owned))
  positive_owned := allocation.indices.preserveOwnership _
    (allocation.negative.preserveOwnership _ allocation.positive.owned)
  negative_owned := allocation.indices.preserveOwnership _ allocation.negative.owned
  index_owned := allocation.indices.owned
  index_bound := by
    intro i hi
    rw [allocation.indices_zero ⟨i, hi⟩]
    exact allocation.nonempty
  disjoint := by
    apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, by simp⟩⟩⟩
    · intro span hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact Or.inl (allocation.positive.old_before _ (List.mem_cons_self))
      · exact Or.inl (allocation.negative.old_before _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
      · exact Or.inl (allocation.indices.old_before _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
    · intro span hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact Or.inl (allocation.negative.old_before _ (List.mem_cons_self))
      · exact Or.inl (allocation.indices.old_before _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
    · intro span hm
      have he : span = allocation.indices.table.span := List.mem_singleton.mp hm
      subst span
      exact Or.inl (allocation.indices.old_before _ (List.mem_cons_self))

theorem columns_infinite {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : RegisterKeyAllocation slots k before live)
    (i : Fin slots) : (allocation.columns.entry i).value = none := by
  simp only [columns, RegisterKeyColumns.entry, allocation.flags_false, Bool.false_eq_true, ite_false]

end RegisterKeyAllocation

noncomputable def initializeRegisterKeyColumns {capacity : ℕ} (slots k : ℕ) (hk : 0 < k)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor + 4 * (slots + 3) ≤ capacity) :
    Comp (RegisterKeyAllocation slots k before live) := by
  let zero := Comp.emit .realZero (0 : ℝ)
  let infinity := Comp.emit .realInf false
  let flags := Comp.invoke fun _ => initializeRetainedScalarArray ScalarCell.bit infinity.val
    before live bounded disjoint slots (by omega)
  have hf := flags.val.sfm_cursor
  let positive := Comp.invoke fun _ => initializeRetainedScalarArray ScalarCell.real zero.val
    flags.val.after (flags.val.table.span :: live) flags.val.sfm_live_bound flags.val.owned.2
    slots (by rw [hf]; omega)
  have hp := positive.val.sfm_cursor
  let negative := Comp.invoke fun _ => initializeRetainedScalarArray ScalarCell.real zero.val
    positive.val.after (positive.val.table.span :: flags.val.table.span :: live)
    positive.val.sfm_live_bound positive.val.owned.2 slots (by rw [hp, hf]; omega)
  have hn := negative.val.sfm_cursor
  let indices := Comp.invoke fun _ => initializeRetainedScalarArray ScalarCell.word 0
    negative.val.after (negative.val.table.span :: positive.val.table.span :: flags.val.table.span :: live)
    negative.val.sfm_live_bound negative.val.owned.2 slots (by rw [hn, hp, hf]; omega)
  have hflags : ∀ i : Fin slots, flags.val.table.cells[i.val]'(by rw [flags.val.table.size_eq]; exact i.isLt) = false := by
    intro i
    exact initializeRetainedScalarArray_at ScalarCell.bit false before live bounded disjoint slots _ i
  have hindices : ∀ i : Fin slots, indices.val.table.cells[i.val]'(by rw [indices.val.table.size_eq]; exact i.isLt) = 0 := by
    intro i
    exact initializeRetainedScalarArray_at ScalarCell.word 0 _ _ _ _ slots _ i
  exact {
    val := ⟨flags.val, positive.val, negative.val, indices.val, hk, hflags, hindices⟩
    trace := zero.trace ++ infinity.trace ++ flags.trace ++ positive.trace ++ negative.trace ++ indices.trace }

private theorem registeredTraceLength {α : Type} (run : Comp α) :
    run.trace.length = run.cost := rfl

theorem initializeRegisterKeyColumns_cost {capacity : ℕ} (slots k : ℕ) (hk : 0 < k)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor + 4 * (slots + 3) ≤ capacity) :
    (initializeRegisterKeyColumns slots k hk before live bounded disjoint space).cost =
      32 * slots + 66 := by
  simp only [initializeRegisterKeyColumns, Comp.cost, List.length_append, Comp.invoke_trace,
    List.length_cons, List.length_nil, Comp.emit]
  simp only [registeredTraceLength, initializeRetainedScalarArray_cost]
  omega

end SSSP.Primitives
