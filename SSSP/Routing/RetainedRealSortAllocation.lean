import SSSP.Routing.RetainedRealSortPasses
import SSSP.Primitives.RetainedScalarGeneration

/-! Allocate both fixed sorting columns in the caller arena, initialize row
indices with executed word copies, then run forward width-doubling passes.
Only the final current versions and immutable span receipts are returned. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedRealSortAllocation {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  firstSpan : ScalarSpan capacity
  secondSpan : ScalarSpan capacity
  after : ScalarArena capacity
  columns : RetainedRealSortColumns n (secondSpan::firstSpan::live)
  bounded : ∀span∈secondSpan::firstSpan::live,span.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+6+2*n

noncomputable def buildRetainedRealSort {capacity : ℕ} (n : ℕ)
    (readWeight : Fin n→Comp ℝ) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) : Comp (RetainedRealSortAllocation n before live) :=by
  let first:=Comp.invoke fun _=>generateRetainedScalarArray (.index n) before live bounded disjoint n
    (by omega) (fun i=>Comp.emit .wordAdd i)
  let second:=Comp.invoke fun _=>generateRetainedScalarArray (.index n) first.val.after
    (first.val.table.span::live) first.val.live_bounded first.val.owned.2 n
    (by have:=first.val.after_cursor;omega) (fun i=>Comp.emit .wordAdd i)
  let columns : RetainedRealSortColumns n (second.val.table.span::first.val.table.span::live):={
    current:=first.val.table
    auxiliary:=second.val.table
    currentOwned:=second.val.preserveOwnership _ first.val.owned
    auxiliaryOwned:=second.val.owned
    separate:=Or.inl (second.val.old_before _ (List.mem_cons_self ..)) }
  let width:=Comp.emit .wordAdd (1:ℕ)
  let run:=Comp.invoke fun _=>runRealSortPasses readWeight width.val (by change 0<1;omega) columns
  exact ⟨{
    firstSpan:=first.val.table.span
    secondSpan:=second.val.table.span
    after:=second.val.after
    columns:=run.val
    bounded:=second.val.live_bounded
    cursor_eq:=by have f:=first.val.after_cursor;have s:=second.val.after_cursor;omega },
    first.trace++second.trace++width.trace++run.trace⟩

end SSSP.Routing
