import SSSP.Primitives.RetainedLCAFrontTablesCost
import SSSP.Primitives.RetainedEulerArena

/-! Complete retained front end: linked children, Euler traversal, earliest
occurrences, floor logarithms, and a computed micro-block width. The cursor
bound covers both the temporary traversal peak and the final live columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedLCAFront {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live) where
  traversal : RetainedAugmentedEuler tree
  tables : RetainedLCAFrontTables traversal

noncomputable def buildRetainedLCAFront {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live)
    (space : tree.after.cursor+8*tree.sizeWord+20≤capacity) :
    Comp (RetainedLCAFront tree) :=by
  let traversalCall:=Comp.emit .call ()
  let traversal:=buildRetainedAugmentedEuler tree (by
    have positive : 0<tree.sizeWord :=by rw [tree.size_eq];omega
    omega)
  let tableCall:=Comp.emit .call ()
  let tables:=buildRetainedLCAFrontTables traversal.val (by rw [traversal.val.tour_cursor];omega)
  exact ⟨⟨traversal.val,tables.val⟩,traversalCall.trace++traversal.trace++tableCall.trace++tables.trace⟩

theorem buildRetainedLCAFront_cost {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (tree : RetainedAugmentedTree forest before live)
    (space : tree.after.cursor+8*tree.sizeWord+20≤capacity) :
    (buildRetainedLCAFront tree space).cost≤400*tree.sizeWord+150 :=by
  have positive : 0<tree.sizeWord :=by rw [tree.size_eq];omega
  have tourCost:=buildRetainedAugmentedEuler_cost tree (by omega :
    tree.after.cursor+3+(tree.sizeWord+1)+3+tree.sizeWord+
      3+(2*tree.sizeWord-1)+3+tree.sizeWord+3+tree.sizeWord≤capacity)
  have tableBound : ∀(traversal : RetainedAugmentedEuler tree)
      (room : traversal.tour.after.cursor+3+tree.sizeWord+3+(2*tree.sizeWord+1)≤capacity),
      (buildRetainedLCAFrontTables traversal room).cost≤70*tree.sizeWord+80 :=by
    intro traversal room
    exact buildRetainedLCAFrontTables_cost traversal room
  unfold buildRetainedLCAFront Comp.cost
  simp only [List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.emit_cost]
  apply Nat.le_trans (Nat.add_le_add_left (tableBound ..) _)
  omega
end SSSP.Primitives
