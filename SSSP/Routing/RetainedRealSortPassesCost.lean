import SSSP.Routing.RetainedRealSortPasses
import SSSP.Routing.RetainedRealMergePassCost

/-! The power is a proof-only bound on the number of actual width doublings;
no logarithm/power is evaluated by the sorting driver. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem runRealSortPasses_cost {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (columns : RetainedRealSortColumns n live) (B : ℕ) (body : ∀row,(readWeight row).cost≤B)
    (rounds : ℕ) (powered : n≤width*2^rounds) :
    (runRealSortPasses readWeight width positiveWidth columns).cost≤((2*B+38)*n+8)*rounds+2 :=by
  induction rounds generalizing width columns with
  | zero=>
    have done : n≤width :=by simpa using powered
    rw [runRealSortPasses]
    simp only [Comp.emit_val,done,decide_true,↓reduceDIte,Comp.cost,List.length_append,Comp.emit,
      List.length_cons,List.length_nil,Comp.pure,Nat.mul_zero,Nat.zero_add]
    omega
  | succ rounds ih=>
    by_cases done : n≤width
    · rw [runRealSortPasses]
      simp only [Comp.emit_val,done,decide_true,↓reduceDIte,Comp.cost,List.length_append,Comp.emit,
        List.length_cons,List.length_nil,Comp.pure]
      omega
    · have short : width<n :=by omega
      let zero:=Comp.emit .wordAdd (0:ℕ)
      let pass:=Comp.invoke fun _=>mergeRealPass columns.current columns.currentOwned readWeight width positiveWidth
        zero.val (by change 0≤n;omega) columns.auxiliary columns.auxiliaryOwned columns.separate
      let next : RetainedRealSortColumns n live:={
        current:=pass.val.val
        auxiliary:=columns.current
        currentOwned:=by refine ⟨?_,columns.auxiliaryOwned.2⟩;rw [pass.val.property];exact columns.auxiliaryOwned.1
        auxiliaryOwned:=columns.currentOwned
        separate:=by
          rw [pass.val.property]
          rcases columns.separate with forward|backward
          · exact Or.inr forward
          · exact Or.inl backward }
      have nextPower : n≤(width+width)*2^rounds :=by
        have identity : width*2^(rounds+1)=(width+width)*2^rounds :=by rw [pow_succ];ring
        exact identity ▸ powered
      have tail:=ih (width+width) (by omega) next nextPower
      have passCost:=mergeRealPass_cost columns.current columns.currentOwned readWeight width positiveWidth
        0 (by omega) columns.auxiliary columns.auxiliaryOwned columns.separate B body
      rw [runRealSortPasses]
      simp only [Comp.emit_val,done,decide_false,Bool.false_eq_true,↓reduceDIte]
      rw [Nat.mul_succ]
      dsimp only [next,pass,zero] at tail
      simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,Comp.invoke_trace,Comp.invoke_val]
      simp only [Comp.cost,Comp.invoke_val,Comp.emit_val,Nat.sub_zero] at tail passCost
      omega

end SSSP.Routing
