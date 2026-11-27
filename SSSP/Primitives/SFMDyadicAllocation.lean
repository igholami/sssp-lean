import SSSP.Primitives.SFMRetainedInitialization
import SSSP.Primitives.SFMDyadicRouting
import SSSP.Primitives.SFMLayoutParameters

/-! Allocate four disjoint scalar routing columns, then populate their actual
complete-tree entries. Reservations remain live in the caller's arena.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] initializeSFMHandleColumn

structure DyadicRoutingAllocation {capacity : ℕ} (nodes padded : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  lower : SFMHandleAllocation nodes (padded + 1) before live
  upper : SFMHandleAllocation nodes (padded + 1) lower.raw.after (lower.raw.table.span :: live)
  left : SFMHandleAllocation nodes nodes upper.raw.after
    (upper.raw.table.span :: lower.raw.table.span :: live)
  right : SFMHandleAllocation nodes nodes left.raw.after
    (left.raw.table.span :: upper.raw.table.span :: lower.raw.table.span :: live)

namespace DyadicRoutingAllocation

def columns {capacity nodes padded : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (allocation : DyadicRoutingAllocation nodes padded before live) :
    DyadicRoutingColumns capacity nodes padded
      (allocation.right.raw.table.span :: allocation.left.raw.table.span ::
        allocation.upper.raw.table.span :: allocation.lower.raw.table.span :: live) where
  lower := {
    table := allocation.lower.raw.table
    owned := allocation.right.raw.preserveOwnership _
      (allocation.left.raw.preserveOwnership _
        (allocation.upper.raw.preserveOwnership _ allocation.lower.raw.owned))
    valid := fun i hi => allocation.lower.bounded ⟨i,hi⟩ }
  upper := {
    table := allocation.upper.raw.table
    owned := allocation.right.raw.preserveOwnership _
      (allocation.left.raw.preserveOwnership _ allocation.upper.raw.owned)
    valid := fun i hi => allocation.upper.bounded ⟨i,hi⟩ }
  left := {
    table := allocation.left.raw.table
    owned := allocation.right.raw.preserveOwnership _ allocation.left.raw.owned
    valid := fun i hi => allocation.left.bounded ⟨i,hi⟩ }
  right := allocation.right.column
  disjoint := by
    apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, by simp⟩⟩⟩
    · intro span hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact Or.inl (allocation.upper.raw.old_before _ List.mem_cons_self)
      · exact Or.inl (allocation.left.raw.old_before _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact Or.inl (allocation.right.raw.old_before _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · intro span hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact Or.inl (allocation.left.raw.old_before _ List.mem_cons_self)
      · exact Or.inl (allocation.right.raw.old_before _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · intro span hm
      have he : span = allocation.right.raw.table.span := List.mem_singleton.mp hm
      subst span
      exact Or.inl (allocation.right.raw.old_before _ List.mem_cons_self)

end DyadicRoutingAllocation

@[inline] noncomputable def allocateDyadicRouting {capacity : ℕ} (nodes padded : ℕ) (positive : 0 < nodes)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor + 4 * (nodes + 3) ≤ capacity) :
    Comp (DyadicRoutingAllocation nodes padded before live) := by
  let lower := initializeSFMHandleColumn nodes (padded + 1) (Nat.zero_lt_succ _)
    before live bounded disjoint (by omega)
  have hl := lower.val.raw.sfm_cursor
  let upper := initializeSFMHandleColumn nodes (padded + 1) (Nat.zero_lt_succ _)
    lower.val.raw.after (lower.val.raw.table.span :: live) lower.val.raw.sfm_live_bound
    lower.val.raw.owned.2 (by rw [hl]; omega)
  have hu := upper.val.raw.sfm_cursor
  let left := initializeSFMHandleColumn nodes nodes positive upper.val.raw.after
    (upper.val.raw.table.span :: lower.val.raw.table.span :: live)
    upper.val.raw.sfm_live_bound upper.val.raw.owned.2 (by rw [hu,hl]; omega)
  have hleft := left.val.raw.sfm_cursor
  let right := initializeSFMHandleColumn nodes nodes positive left.val.raw.after
    (left.val.raw.table.span :: upper.val.raw.table.span :: lower.val.raw.table.span :: live)
    left.val.raw.sfm_live_bound left.val.raw.owned.2 (by rw [hleft,hu,hl]; omega)
  exact {
    val := ⟨lower.val,upper.val,left.val,right.val⟩
    trace := lower.trace ++ upper.trace ++ left.trace ++ right.trace }

private theorem routingTraceLength {α : Type} (run : Comp α) : run.trace.length = run.cost := rfl

theorem allocateDyadicRouting_cost {capacity : ℕ} (nodes padded : ℕ) (positive : 0 < nodes)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor + 4 * (nodes + 3) ≤ capacity) :
    (allocateDyadicRouting nodes padded positive before live bounded disjoint space).cost =
      32 * nodes + 64 := by
  simp only [allocateDyadicRouting, Comp.cost, List.length_append]
  simp only [routingTraceLength, initializeSFMHandleColumn_cost]
  omega

/-- Runtime routing plus the four live allocation handles used to build it.
The equality of spans is a permission certificate, not a replayed construction. -/
structure BuiltDyadicRouting {capacity nodes padded : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) where
  allocation : DyadicRoutingAllocation nodes padded before live
  routing : DyadicRoutingColumns capacity nodes padded
    (allocation.right.raw.table.span :: allocation.left.raw.table.span ::
      allocation.upper.raw.table.span :: allocation.lower.raw.table.span :: live)

noncomputable def buildCompleteDyadicRouting {capacity : ℕ} (padded height : ℕ)
    (positive : 0 < padded) (power : padded = 2 ^ height)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor + 4 * ((2 * padded - 1) + 3) ≤ capacity) :
    Comp (BuiltDyadicRouting (nodes := 2 * padded - 1) (padded := padded) before live) :=
  (allocateDyadicRouting (2 * padded - 1) padded (by omega)
    before live bounded disjoint space).bindCertified fun allocation equality =>
  Comp.bind (Comp.invoke fun _ => allocation.columns.populate ⟨0,by omega⟩ 0 padded positive
    ⟨height,power⟩ (by omega) (by change 0 + (2 * padded - 1) ≤ 2 * padded - 1; omega)) fun routing =>
    Comp.pure ⟨allocation,routing⟩

theorem buildCompleteDyadicRouting_cost {capacity : ℕ} (padded height : ℕ)
    (positive : 0 < padded) (power : padded = 2 ^ height)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span ∈ live, span.limit ≤ before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor + 4 * ((2 * padded - 1) + 3) ≤ capacity) :
    (buildCompleteDyadicRouting padded height positive power before live bounded disjoint space).cost ≤
      106 * padded + 4 := by
  simp only [buildCompleteDyadicRouting, Comp.bindCertified_cost, Comp.bind_cost',
    Comp.invoke_cost, Comp.pure_cost, allocateDyadicRouting_cost,
    DyadicRoutingColumns.populate_cost]
  omega

end SSSP.Primitives
