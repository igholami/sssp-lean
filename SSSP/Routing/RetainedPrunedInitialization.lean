import SSSP.Routing.RetainedPrunedState
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Primitives.RetainedScalarGeneration

/-! One allocation for all pruned-center scalar state. Timestamp changes
reuse the columns; the constructor does not initialize an n-row table per center. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedPrunedAllocation {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  stampSpan : ScalarSpan capacity
  settledSpan : ScalarSpan capacity
  tentativeSpan : ScalarSpan capacity
  bestSeenSpan : ScalarSpan capacity
  bestSpan : ScalarSpan capacity
  firstCenterSpan : ScalarSpan capacity
  after : ScalarArena capacity
  countWord : ℕ
  count_eq : countWord=n
  current : RetainedPrunedState capacity n (firstCenterSpan::bestSpan::bestSeenSpan::tentativeSpan::settledSpan::stampSpan::live)
  bounded : ∀span∈firstCenterSpan::bestSpan::bestSeenSpan::tentativeSpan::settledSpan::stampSpan::live,span.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+18+6*n

noncomputable def buildRetainedPrunedState {capacity n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+18+6*sizeWord≤capacity) : Comp (RetainedPrunedAllocation n before live) :=by
  subst n
  let falseBit:=Comp.wordEq 0 1
  let zeroReal:=Comp.emit .realZero (0:ℝ)
  let zeroWord:=Comp.wordAdd 0 0
  let stamp:=Comp.invoke fun _=>initializeRetainedScalarArray .word zeroWord.val before
    (live) bounded disjoint sizeWord (by omega)
  let settled:=Comp.invoke fun _=>initializeRetainedScalarArray .bit falseBit.val stamp.val.after
    (stamp.val.table.span::live) stamp.val.live_bounded stamp.val.owned.2 sizeWord (by have h0:=stamp.val.after_cursor;omega)
  let tentative:=Comp.invoke fun _=>initializeRetainedScalarArray .real zeroReal.val settled.val.after
    (settled.val.table.span::stamp.val.table.span::live) settled.val.live_bounded settled.val.owned.2 sizeWord (by have h0:=stamp.val.after_cursor;have h1:=settled.val.after_cursor;omega)
  let bestSeen:=Comp.invoke fun _=>initializeRetainedScalarArray .bit falseBit.val tentative.val.after
    (tentative.val.table.span::settled.val.table.span::stamp.val.table.span::live) tentative.val.live_bounded tentative.val.owned.2 sizeWord (by have h0:=stamp.val.after_cursor;have h1:=settled.val.after_cursor;have h2:=tentative.val.after_cursor;omega)
  let best:=Comp.invoke fun _=>initializeRetainedScalarArray .real zeroReal.val bestSeen.val.after
    (bestSeen.val.table.span::tentative.val.table.span::settled.val.table.span::stamp.val.table.span::live) bestSeen.val.live_bounded bestSeen.val.owned.2 sizeWord (by have h0:=stamp.val.after_cursor;have h1:=settled.val.after_cursor;have h2:=tentative.val.after_cursor;have h3:=bestSeen.val.after_cursor;omega)
  let firstCenter:=Comp.invoke fun _=>initializeRetainedScalarArray .word zeroWord.val best.val.after
    (best.val.table.span::bestSeen.val.table.span::tentative.val.table.span::settled.val.table.span::stamp.val.table.span::live) best.val.live_bounded best.val.owned.2 sizeWord (by have h0:=stamp.val.after_cursor;have h1:=settled.val.after_cursor;have h2:=tentative.val.after_cursor;have h3:=bestSeen.val.after_cursor;have h4:=best.val.after_cursor;omega)
  let heap:=CountedFibHeap.create sizeWord (n:=sizeWord) rfl
  let current : RetainedPrunedState capacity sizeWord (firstCenter.val.table.span::best.val.table.span::bestSeen.val.table.span::tentative.val.table.span::settled.val.table.span::stamp.val.table.span::live) := {
    stamp:=stamp.val.table
    stampOwned:=firstCenter.val.preserveOwnership _ (best.val.preserveOwnership _ (bestSeen.val.preserveOwnership _ (tentative.val.preserveOwnership _ (settled.val.preserveOwnership _ (stamp.val.owned)))))
    settled:=settled.val.table
    settledOwned:=firstCenter.val.preserveOwnership _ (best.val.preserveOwnership _ (bestSeen.val.preserveOwnership _ (tentative.val.preserveOwnership _ (settled.val.owned))))
    tentative:=tentative.val.table
    tentativeOwned:=firstCenter.val.preserveOwnership _ (best.val.preserveOwnership _ (bestSeen.val.preserveOwnership _ (tentative.val.owned)))
    bestSeen:=bestSeen.val.table
    bestSeenOwned:=firstCenter.val.preserveOwnership _ (best.val.preserveOwnership _ (bestSeen.val.owned))
    best:=best.val.table
    bestOwned:=firstCenter.val.preserveOwnership _ (best.val.owned)
    firstCenter:=firstCenter.val.table
    firstCenterOwned:=firstCenter.val.owned
    heap:=heap.val
    epoch:=zeroWord.val }
  exact ⟨{
    stampSpan:=stamp.val.table.span
    settledSpan:=settled.val.table.span
    tentativeSpan:=tentative.val.table.span
    bestSeenSpan:=bestSeen.val.table.span
    bestSpan:=best.val.table.span
    firstCenterSpan:=firstCenter.val.table.span
    after:=firstCenter.val.after
    countWord:=heap.val.capacityWord
    count_eq:=heap.val.capacity_eq
    current:=current
    bounded:=firstCenter.val.live_bounded
    cursor_eq:=by
      have h0:=stamp.val.after_cursor
      have h1:=settled.val.after_cursor
      have h2:=tentative.val.after_cursor
      have h3:=bestSeen.val.after_cursor
      have h4:=best.val.after_cursor
      have h5:=firstCenter.val.after_cursor
      omega },falseBit.trace++zeroReal.trace++zeroWord.trace++stamp.trace++settled.trace++tentative.trace++bestSeen.trace++best.trace++firstCenter.trace++heap.trace⟩

end SSSP.Routing
