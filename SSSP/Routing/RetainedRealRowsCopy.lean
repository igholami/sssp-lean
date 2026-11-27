import SSSP.Routing.RetainedRealRowCopy
import SSSP.Routing.RetainedRealRowsSpec

/-! A nested scan copies row payloads in order. Both loop bounds and cursors
come from returned word registers; native division, flatMap, List.length and
searches for a row do not occur in the program. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def copyRetainedRealRows {capacity B T : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (base fuel rowCursor targetCursor : ℕ)
    (out : Array ℝ) (size : out.size=T) (rowBudget : rowCursor+fuel=B)
    (targetEq : targetCursor=realRowPrefix rows rowCursor) (totalEq : T=rows.flattened.length) :
    Comp (Array ℝ×ℕ) :=
  Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
  if stopped : guard.val=true then Comp.pure (out,targetCursor) else
    have positive : 0<fuel :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    let row : Fin B:=⟨rowCursor,by omega⟩
    let length:=rows.readSize row
    let localCursor:=Comp.emit .wordAdd (0:ℕ)
    have sourceBudget : localCursor.val+length.val=rows.length row :=by
      simpa only [localCursor,length,Comp.emit_val,Nat.zero_add] using RetainedRealRows.readSize_val rows row
    have targetBudget : targetCursor+length.val≤T :=by
      rw [RetainedRealRows.readSize_val,totalEq,targetEq]
      exact RetainedRealRows.prefix_row_le_total rows row
    let copied:=copyRetainedRealRow (T:=T) rows row base length.val localCursor.val targetCursor out size
      sourceBudget targetBudget
    have shape:=copyRetainedRealRow_shape rows row base length.val localCursor.val targetCursor out size
      sourceBudget targetBudget
    let nextRow:=Comp.emit .wordAdd (rowCursor+1)
    let remaining:=Comp.emit .wordSub (fuel-1)
    have nextTarget : copied.val.2=realRowPrefix rows nextRow.val :=by
      rw [shape.2,RetainedRealRows.readSize_val,targetEq]
      exact (realRowPrefix_succ rows rowCursor (by omega)).symm
    let rest:=copyRetainedRealRows (T:=T) rows base remaining.val nextRow.val copied.val.2 copied.val.1 shape.1
      (by change rowCursor+1+(fuel-1)=B;omega) nextTarget totalEq
    ⟨rest.val,length.trace++localCursor.trace++[Op.call]++copied.trace++nextRow.trace++remaining.trace++[Op.call]++rest.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega

theorem copyRetainedRealRows_cost {capacity B T : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (base fuel rowCursor targetCursor : ℕ)
    (out : Array ℝ) (size : out.size=T) (rowBudget : rowCursor+fuel=B)
    (targetEq : targetCursor=realRowPrefix rows rowCursor) (totalEq : T=rows.flattened.length) :
    (copyRetainedRealRows rows base fuel rowCursor targetCursor out size rowBudget targetEq totalEq).cost≤
      15*fuel+17*(T-targetCursor)+2 :=by
  induction fuel generalizing rowCursor targetCursor out with
  | zero=>
    rw [copyRetainedRealRows]
    simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    rw [copyRetainedRealRows,Comp.bind_cost']
    simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel]
    let row : Fin B:=⟨rowCursor,by omega⟩
    have sourceBudget : 0+(rows.readSize row).val=rows.length row :=by simp
    have targetBudget : targetCursor+(rows.readSize row).val≤T :=by
      rw [RetainedRealRows.readSize_val,totalEq,targetEq]
      exact RetainedRealRows.prefix_row_le_total rows row
    let copied:=copyRetainedRealRow (T:=T) rows row base (rows.readSize row).val 0 targetCursor out size sourceBudget targetBudget
    have shape:=copyRetainedRealRow_shape rows row base (rows.readSize row).val 0 targetCursor out size sourceBudget targetBudget
    have nextTarget : copied.val.2=realRowPrefix rows (rowCursor+1) :=by
      rw [shape.2,RetainedRealRows.readSize_val,targetEq]
      exact (realRowPrefix_succ rows rowCursor (by omega)).symm
    have rest:=ih (rowCursor+1) copied.val.2 copied.val.1 shape.1 (by omega) nextTarget
    have cellCost:=copyRetainedRealRow_cost rows row base (rows.readSize row).val 0 targetCursor out size sourceBudget targetBudget
    let tail:=copyRetainedRealRows (T:=T) rows base fuel (rowCursor+1) copied.val.2 copied.val.1 shape.1
      (by omega) nextTarget totalEq
    have tailBound : tail.trace.length≤15*fuel+17*(T-copied.val.2)+2 :=rest
    have copiedBound : copied.trace.length≤17*(rows.readSize row).val+2 :=cellCost
    have rowCost : (rows.readSize row).trace.length=6 :=RetainedRealRows.readSize_cost rows row
    change 2+((rows.readSize row).trace++[Op.wordAdd]++[Op.call]++copied.trace++[Op.wordAdd]++
      [Op.wordSub]++[Op.call]++tail.trace).length≤_
    simp only [List.length_append,List.length_cons,List.length_nil]
    have copiedCursor : copied.val.2=targetCursor+(rows.readSize row).val :=shape.2
    omega

end SSSP.Routing
