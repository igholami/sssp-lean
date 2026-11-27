import SSSP.Routing.RetainedRealRowsCopy

/-! Prefix correctness of the actual forward nested row copy. Flattened lists
are erased specifications; the implementation reads row headers and cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem copyRetainedRealRows_correct {capacity B T : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (base fuel rowCursor targetCursor : ℕ)
    (out : Array ℝ) (size : out.size=T) (rowBudget : rowCursor+fuel=B)
    (targetEq : targetCursor=realRowPrefix rows rowCursor) (totalEq : T=rows.flattened.length)
    (old : ∀i,∀hi : i<out.size,i<targetCursor → out[i]'hi=(rows.flattened[i]?).getD 0) :
    let result:=(copyRetainedRealRows rows base fuel rowCursor targetCursor out size rowBudget targetEq totalEq).val
    result.1.size=T ∧result.2=T ∧
      ∀i,∀hi : i<result.1.size,result.1[i]'hi=(rows.flattened[i]?).getD 0 :=by
  induction fuel generalizing rowCursor targetCursor out with
  | zero=>
    have rowEnd : rowCursor=B :=by omega
    have targetEnd : targetCursor=T :=by
      rw [targetEq,rowEnd,totalEq]
      simp only [realRowPrefix,RetainedRealRows.flattened_length]
      rw [List.take_of_length_le (by simp)]
    rw [copyRetainedRealRows]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val]
    exact ⟨size,targetEnd,fun i hi=>old i hi (by omega)⟩
  | succ fuel ih=>
    rw [copyRetainedRealRows]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel]
    let row : Fin B:=⟨rowCursor,by omega⟩
    have sourceBudget : 0+(rows.readSize row).val=rows.length row :=by simp
    have targetBudget : targetCursor+(rows.readSize row).val≤T :=by
      rw [RetainedRealRows.readSize_val,totalEq,targetEq]
      exact RetainedRealRows.prefix_row_le_total rows row
    let copied:=copyRetainedRealRow (T:=T) rows row base (rows.readSize row).val 0 targetCursor out size sourceBudget targetBudget
    have correct:=copyRetainedRealRow_correct rows row base (rows.readSize row).val 0 targetCursor out size
      sourceBudget targetBudget (fun i=>(rows.flattened[i]?).getD 0) old ?_
    · have nextTarget : copied.val.2=realRowPrefix rows (rowCursor+1) :=by
        rw [correct.2.1,RetainedRealRows.readSize_val,targetEq]
        exact (realRowPrefix_succ rows rowCursor (by omega)).symm
      exact ih (rowCursor+1) copied.val.2 copied.val.1 correct.1 (by omega) nextTarget correct.2.2
    · intro j hj
      rw [RetainedRealRows.readSize_val] at hj
      simpa only [Nat.zero_add,targetEq,RetainedRealRows.readCell_val] using
        (RetainedRealRows.flattened_cell rows row ⟨j,hj⟩).symm

end SSSP.Routing
