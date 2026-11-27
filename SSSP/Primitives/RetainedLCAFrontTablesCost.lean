import SSSP.Primitives.RetainedLCAFrontTables

/-! Costs of the actual occurrence/logarithm columns and cached block width.
The component bounds below are proved from their executed implementations. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

theorem buildRetainedLCAFrontTables_cost {capacity n : ℕ} {forest : RootedForest n}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    {tree : RetainedAugmentedTree forest before live} (traversal : RetainedAugmentedEuler tree)
    (space : traversal.tour.after.cursor+3+tree.sizeWord+3+(2*tree.sizeWord+1)≤capacity) :
    (buildRetainedLCAFrontTables traversal space).cost≤70*tree.sizeWord+80 :=by
  have firstBound : ∀(cursor : ScalarArena capacity) (inventory : List (ScalarSpan capacity))
      (permission : ScalarArrayOwnership inventory traversal.tour.column)
      (hb : ∀span∈inventory,span.limit≤cursor.cursor) (hd : inventory.Pairwise ScalarSpan.Disjoint)
      (room : cursor.cursor+3+tree.sizeWord≤capacity),
      (buildRetainedFirstOccurrences tree.sizeWord traversal.tour.column cursor inventory permission
        traversal.tour.entry_lt (traversal.tour.covers tree.root_all_ancestors) hb hd room).cost≤36*tree.sizeWord+22 :=by
    intro cursor inventory permission hb hd room
    have actual:=buildRetainedFirstOccurrences_cost tree.sizeWord traversal.tour.column cursor inventory permission
      traversal.tour.entry_lt (traversal.tour.covers tree.root_all_ancestors) hb hd room
    have count:=traversal.tour.total_eq
    omega
  have logBound : ∀(length : ℕ) (same : length=2*tree.sizeWord+1) (minimum : 2≤length)
      (cursor : ScalarArena capacity) (inventory : List (ScalarSpan capacity))
      (hb : ∀span∈inventory,span.limit≤cursor.cursor) (hd : inventory.Pairwise ScalarSpan.Disjoint)
      (room : cursor.cursor+3+length≤capacity),
      (buildRetainedFloorLog length minimum cursor inventory hb hd room).cost≤32*tree.sizeWord+44 :=by
    intro length same minimum cursor inventory hb hd room
    have actual:=buildRetainedFloorLog_cost length minimum cursor inventory hb hd room
    omega
  have combine (a b : ℕ) (ha : a≤36*tree.sizeWord+22) (hb : b≤32*tree.sizeWord+44) :
      1+a+1+1+1+b+1+9≤70*tree.sizeWord+80 :=by omega
  unfold buildRetainedLCAFrontTables Comp.cost
  simp only [List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.emit_cost,Comp.wordAdd_cost,buildRetainedBlockParameter_cost]
  apply combine
  · exact firstBound ..
  · exact logBound _ (by simp only [Comp.wordAdd_val,two_mul]) ..
end SSSP.Primitives
