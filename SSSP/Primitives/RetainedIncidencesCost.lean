import SSSP.Primitives.RetainedIncidences

/-! Linear cost of the actual incidence construction, including both input
count copies, all bucket writes, reader invocations and loop controls. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

theorem buildRetainedIncidences_cost {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (space : input.arena.cursor+3+G.n+3+2*G.m≤capacity) :
    (buildRetainedIncidences input space).cost≤8*G.n+66*G.m+39 :=by
  have buildBound : ∀(inventory : List (ScalarSpan capacity))
      (borrowed : ReadonlyGraphInput capacity G inventory) (count nodes : ℕ)
      (nodeEq : nodes=G.n) (countEq : count=2*G.m)
      (buckets : RetainedHandleBuckets capacity count nodes inventory)
      (above : buckets.HeadsAbove count),
      (RetainedHandleBuckets.build (retainedIncidenceKey borrowed nodes nodeEq countEq)
        count (le_refl _) buckets above).cost≤25*count+2 :=by
    intro inventory borrowed count nodes nodeEq countEq buckets above
    have readers : ∀h,(retainedIncidenceKey borrowed nodes nodeEq countEq h).cost≤8 :=by
      intro h
      exact (retainedIncidenceKey_cost borrowed nodes nodeEq countEq h).le
    exact RetainedHandleBuckets.build_cost (retainedIncidenceKey borrowed nodes nodeEq countEq)
      8 readers count (le_refl _) buckets above
  unfold buildRetainedIncidences Comp.cost
  simp only [List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,ReadonlyGraphInput.readNodeCount_cost,ReadonlyGraphInput.readEdgeCount_cost,
    Comp.wordAdd_cost,Comp.emit_cost,allocateRetainedBuckets_cost]
  apply Nat.le_trans (Nat.add_le_add_left (buildBound ..) _)
  simp only [ReadonlyGraphInput.readNodeCount_val,ReadonlyGraphInput.readEdgeCount_val,Comp.wordAdd_val]
  omega
end SSSP.Primitives
