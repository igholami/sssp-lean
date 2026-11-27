import SSSP.Routing.RetainedRealSortAllocation
import SSSP.Routing.RetainedRealSortProperties

/-! The actual allocated order is sorted and contains every input row once. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem generateRealSortIdentity_contents {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+n≤capacity) :
    (generateRetainedScalarArray (.index n) before live bounded disjoint n space (fun i=>Comp.emit .wordAdd i)).val.table.cells.toList=
      List.finRange n :=by
  apply List.ext_getElem
  · simp only [Array.length_toList,RetainedScalarArray.size_eq,List.length_finRange]
  · intro i left right
    have bound : i<n :=by simpa only [List.length_finRange] using right
    have actual:=generateRetainedScalarArray_at (.index n) before live bounded disjoint n space
      (fun i=>Comp.emit .wordAdd i) ⟨i,bound⟩
    apply Fin.ext
    simpa only [Array.getElem_toList,List.getElem_finRange,Fin.val_cast,Comp.emit_val] using congrArg Fin.val actual

theorem buildRetainedRealSort_sorted {capacity : ℕ} (n : ℕ)
    (readWeight : Fin n→Comp ℝ) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) :
    (buildRetainedRealSort n readWeight before live bounded disjoint space).val.columns.current.cells.toList.Pairwise
      (fun a b=>(readWeight a).val≤(readWeight b).val) :=by
  unfold buildRetainedRealSort
  simp only [Comp.invoke_val,Comp.emit_val]
  apply runRealSortPasses_sorted
  exact RealSortedRuns.one _ _

theorem buildRetainedRealSort_perm {capacity : ℕ} (n : ℕ)
    (readWeight : Fin n→Comp ℝ) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) :
    (buildRetainedRealSort n readWeight before live bounded disjoint space).val.columns.current.cells.toList.Perm (List.finRange n) :=by
  let first:=generateRetainedScalarArray (.index n) before live bounded disjoint n
    (by omega) (fun i=>Comp.emit .wordAdd i)
  let second:=generateRetainedScalarArray (.index n) first.val.after
    (first.val.table.span::live) first.val.live_bounded first.val.owned.2 n
    (by have:=first.val.after_cursor;omega) (fun i=>Comp.emit .wordAdd i)
  let columns : RetainedRealSortColumns n (second.val.table.span::first.val.table.span::live):={
    current:=first.val.table
    auxiliary:=second.val.table
    currentOwned:=second.val.preserveOwnership _ first.val.owned
    auxiliaryOwned:=second.val.owned
    separate:=Or.inl (second.val.old_before _ (List.mem_cons_self ..)) }
  have perm:=runRealSortPasses_perm readWeight 1 (by omega) columns
  have initial:=generateRealSortIdentity_contents n before live bounded disjoint (by omega)
  have result:=perm.trans (List.Perm.of_eq initial)
  unfold buildRetainedRealSort
  simp only [Comp.invoke_val,Comp.emit_val]
  dsimp only [columns,first,second] at result
  exact result

end SSSP.Routing
