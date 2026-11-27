import SSSP.Routing.RetainedDijkstraState
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Primitives.RetainedScalarGeneration

/-! Actual Dijkstra label columns in the caller's arena. The source is queued
using the returned real-zero register and counted heap methods. Four fixed
scalar columns are initialized; no function-valued label store is created. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedDijkstraAllocation {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  reachedSpan : ScalarSpan capacity
  settledSpan : ScalarSpan capacity
  distanceSpan : ScalarSpan capacity
  predecessorSpan : ScalarSpan capacity
  after : ScalarArena capacity
  countWord : ℕ
  count_eq : countWord=n
  current : RetainedDijkstraState capacity n (predecessorSpan::distanceSpan::settledSpan::reachedSpan::live)
  current_spans : [current.predecessor.span,current.distance.span,current.settled.span,current.reached.span]=
    [predecessorSpan,distanceSpan,settledSpan,reachedSpan]
  bounded : ∀span∈predecessorSpan::distanceSpan::settledSpan::reachedSpan::live,span.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+12+4*n

noncomputable def buildRetainedDijkstraState {capacity n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (source : Fin n) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+12+4*sizeWord≤capacity) : Comp (RetainedDijkstraAllocation n before live) :=by
  subst n
  let falseBit:=Comp.wordEq 0 1
  let trueBit:=Comp.wordEq 0 0
  let zeroReal:=Comp.emit .realZero (0:ℝ)
  let zeroWord:=Comp.wordAdd 0 0
  let reached:=Comp.invoke fun _=>initializeRetainedScalarArray .bit falseBit.val before live bounded disjoint sizeWord (by omega)
  let settled:=Comp.invoke fun _=>initializeRetainedScalarArray .bit falseBit.val reached.val.after
    (reached.val.table.span::live) reached.val.live_bounded reached.val.owned.2 sizeWord
    (by have:=reached.val.after_cursor;omega)
  let distance:=Comp.invoke fun _=>initializeRetainedScalarArray .real zeroReal.val settled.val.after
    (settled.val.table.span::reached.val.table.span::live) settled.val.live_bounded settled.val.owned.2 sizeWord
    (by have r:=reached.val.after_cursor;have s:=settled.val.after_cursor;omega)
  let predecessor:=Comp.invoke fun _=>initializeRetainedScalarArray .word zeroWord.val distance.val.after
    (distance.val.table.span::settled.val.table.span::reached.val.table.span::live)
    distance.val.live_bounded distance.val.owned.2 sizeWord
    (by have r:=reached.val.after_cursor;have s:=settled.val.after_cursor;have d:=distance.val.after_cursor;omega)
  have reachedOwned := predecessor.val.preserveOwnership _
    (distance.val.preserveOwnership _ (settled.val.preserveOwnership _ reached.val.owned))
  let sourceReached:=writeRetainedScalar reached.val.table reachedOwned source trueBit.val
  let heap:=CountedFibHeap.create sizeWord (n:=sizeWord) rfl
  let queued:=heap.val.insert ⟨zeroReal.val,source.val⟩ source
  let current : RetainedDijkstraState capacity sizeWord
      (predecessor.val.table.span::distance.val.table.span::settled.val.table.span::reached.val.table.span::live) := {
    reached:=sourceReached.val
    settled:=settled.val.table
    distance:=distance.val.table
    predecessor:=predecessor.val.table
    reachedOwned:=writeRetainedScalar_owned _ _ _ _
    settledOwned:=predecessor.val.preserveOwnership _ (distance.val.preserveOwnership _ settled.val.owned)
    distanceOwned:=predecessor.val.preserveOwnership _ distance.val.owned
    predecessorOwned:=predecessor.val.owned
    heap:=queued.val
    separate:=by
      simp only [sourceReached,writeRetainedScalar_span]
      exact predecessor.val.owned.2.sublist (List.sublist_append_left _ live) }
  exact ⟨{
    reachedSpan:=reached.val.table.span
    settledSpan:=settled.val.table.span
    distanceSpan:=distance.val.table.span
    predecessorSpan:=predecessor.val.table.span
    after:=predecessor.val.after
    countWord:=queued.val.capacityWord
    count_eq:=queued.val.capacity_eq
    current:=current
    current_spans:=by simp only [current,sourceReached,writeRetainedScalar_span]
    bounded:=predecessor.val.live_bounded
    cursor_eq:=by
      have r:=reached.val.after_cursor
      have s:=settled.val.after_cursor
      have d:=distance.val.after_cursor
      have p:=predecessor.val.after_cursor
      omega },falseBit.trace++trueBit.trace++zeroReal.trace++zeroWord.trace++reached.trace++settled.trace++
    distance.trace++predecessor.trace++sourceReached.trace++heap.trace++queued.trace⟩

end SSSP.Routing
