import SSSP.Routing.RetainedRealSortAllocation
import SSSP.Routing.RetainedRealSortPassesCost

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem buildRetainedRealSort_cost_raw {capacity : ℕ} (n : ℕ)
    (readWeight : Fin n→Comp ℝ) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) (B : ℕ) (body : ∀row,(readWeight row).cost≤B) :
    (buildRetainedRealSort n readWeight before live bounded disjoint space).cost≤
      20*n+36+((2*B+38)*n+8)*Nat.clog 2 (n+1) :=by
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
  have firstCost:=generateRetainedScalarArray_cost (.index n) before live bounded disjoint n
    (by omega) (fun i=>Comp.emit .wordAdd i) 1 (fun _=>le_rfl)
  have secondCost:=generateRetainedScalarArray_cost (.index n) first.val.after
    (first.val.table.span::live) first.val.live_bounded first.val.owned.2 n
    (by have:=first.val.after_cursor;omega) (fun i=>Comp.emit .wordAdd i) 1 (fun _=>le_rfl)
  have powered : n≤1*2^(Nat.clog 2 (n+1)) :=by
    simpa only [Nat.one_mul] using (Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1<2) (n+1))
  have runCost:=runRealSortPasses_cost readWeight 1 (by omega) columns B body _ powered
  dsimp only [first,second,columns] at secondCost runCost
  have widthTrace : (Comp.emit Op.wordAdd (1:ℕ)).trace.length=1 :=rfl
  unfold buildRetainedRealSort
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,Comp.invoke_val,Comp.emit_val,widthTrace,
    List.length_cons,List.length_nil]
  simp only [Comp.cost,Comp.invoke_val] at firstCost secondCost runCost
  omega

theorem buildRetainedRealSort_cost {capacity : ℕ} (n : ℕ)
    (readWeight : Fin n→Comp ℝ) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) (B : ℕ) (body : ∀row,(readWeight row).cost≤B) :
    (buildRetainedRealSort n readWeight before live bounded disjoint space).cost≤
      (2*B+82)*(n+1)*(Nat.clog 2 (n+1)+1) :=by
  have raw:=buildRetainedRealSort_cost_raw n readWeight before live bounded disjoint space B body
  have identity : (2*B+82)*(n+1)*(Nat.clog 2 (n+1)+1)=
      (20*n+36+((2*B+38)*n+8)*Nat.clog 2 (n+1))+
      (44*n*Nat.clog 2 (n+1)+2*B*n+62*n+2*B*Nat.clog 2 (n+1)+74*Nat.clog 2 (n+1)+2*B+46) :=by ring
  rw [identity]
  omega

end SSSP.Routing
