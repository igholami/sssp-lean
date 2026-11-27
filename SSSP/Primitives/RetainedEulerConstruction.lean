import SSSP.Primitives.RetainedEulerInitialization

/-! An actual owned Euler-tour constructor. Output cells are written by the
DFS loop. Its temporary traversal stacks are released before returning the
current output column and the caller's original child-list storage. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedEulerResult {capacity n : ℕ} {parents : RetainedScalarArray capacity ℕ n}
    {childBefore : ScalarArena capacity} {childLive : List (ScalarSpan capacity)}
    (forest : RootedForest n) (children : RetainedChildLists parents childBefore childLive) (root : Fin n) where
  after : ScalarArena capacity
  totalWord : ℕ
  total_eq : totalWord=2*n-1
  column : RetainedScalarArray capacity ℕ totalWord
  owned : ScalarArrayOwnership (column.span::children.next.span::children.heads.span::childLive) column
  bounded : ∀span∈column.span::children.next.span::children.heads.span::childLive,span.limit≤after.cursor
  header_eq : column.span.header=children.after.cursor
  cursor_eq : after.cursor=column.span.limit
  correct : column.cells.toList=(eulerSubtree forest root).map Fin.val

noncomputable def buildRetainedEuler {capacity : ℕ} (size : ℕ) {forest : RootedForest size}
    {parents : RetainedScalarArray capacity ℕ size} {childBefore : ScalarArena capacity}
    {childLive : List (ScalarSpan capacity)}
    (children : RetainedChildLists parents childBefore childLive) (root : Fin size)
    (rootDepth : forest.depth root=0) (allAncestor : ∀v,forest.IsAncestor root v)
    (childCorrect : ∀v : Fin size,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (space : children.after.cursor+3+(2*size-1)+3+size+3+size≤capacity) :
    Comp (RetainedEulerResult forest children root) :=by
  let initial:=initializeRetainedEuler size children root rootDepth allAncestor childCorrect space
  let call:=Comp.emit .call ()
  let traversal:=initial.val.state.run initial.val.expected_length childCorrect
  let kept:=initial.val.outputSpan::children.next.span::children.heads.span::childLive
  let restored:=restoreScalarArena initial.val.after initial.val.checkpoint
    (by have cursor:=initial.val.cursor_eq;omega) kept initial.val.kept_bounded
  have currentSpan : traversal.val.column.span=initial.val.outputSpan :=traversal.val.span_eq
  have separate : (traversal.val.column.span::children.next.span::children.heads.span::childLive).Pairwise ScalarSpan.Disjoint :=by
    rw [currentSpan]
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp traversal.val.owned.2).2).2
  let result : RetainedEulerResult forest children root := {
    after:=restored.val
    totalWord:=initial.val.totalWord
    total_eq:=initial.val.total_eq
    column:=traversal.val.column
    owned:=⟨List.mem_cons_self ..,separate⟩
    bounded:=by
      rw [currentSpan]
      intro span member
      exact initial.val.kept_bounded span member
    header_eq:=by rw [currentSpan];exact initial.val.output_header
    cursor_eq:=by
      change initial.val.checkpoint.saved=traversal.val.column.span.limit
      rw [currentSpan,initial.val.saved_eq]
    correct:=traversal.val.correct }
  exact ⟨result,initial.trace++call.trace++traversal.trace++restored.trace⟩

theorem buildRetainedEuler_cost {capacity : ℕ} (size : ℕ) {forest : RootedForest size}
    {parents : RetainedScalarArray capacity ℕ size} {childBefore : ScalarArena capacity}
    {childLive : List (ScalarSpan capacity)}
    (children : RetainedChildLists parents childBefore childLive) (root : Fin size)
    (rootDepth : forest.depth root=0) (allAncestor : ∀v,forest.IsAncestor root v)
    (childCorrect : ∀v : Fin size,children.buckets.chainFrom (children.first v).val=SSSP.Primitives.children forest v)
    (space : children.after.cursor+3+(2*size-1)+3+size+3+size≤capacity) :
    (buildRetainedEuler size children root rootDepth allAncestor childCorrect space).cost≤250*size :=by
  let initial:=initializeRetainedEuler size children root rootDepth allAncestor childCorrect space
  have setup:=initializeRetainedEuler_cost size children root rootDepth allAncestor childCorrect space
  have loop:=initial.val.state.run_cost initial.val.expected_length childCorrect
  have measure:=initial.val.measure_le
  have positive:=root.isLt
  unfold buildRetainedEuler Comp.cost
  simp only [List.length_append]
  change initial.cost+1+(initial.val.state.run initial.val.expected_length childCorrect).cost+2≤250*size
  change initial.cost=61 at setup
  omega
end SSSP.Primitives
