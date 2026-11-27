import SSSP.Routing.RetainedRoutingThresholdReference

/-! Output-sensitive accounting for the monotone quotient cursor. A stopped
scan inspects at most one boundary row beyond the rows it removes. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model

 theorem runRoutingBelowCursor_cost_removed {n : ℕ} (readWeight : Fin n→Comp ℝ)
    (exponent : ℕ) (lower : ℝ) (fuel cursor : ℕ) (bounds : cursor+fuel≤n)
    (B : ℕ) (readerCost : ∀i,(readWeight i).cost≤B) :
    (runRoutingBelowCursor readWeight exponent lower fuel cursor bounds).cost≤
      (B+5*exponent+12)*
        ((runRoutingBelowCursor readWeight exponent lower fuel cursor bounds).val-cursor+1)+2 :=by
  rw [runRoutingBelowCursor_val]
  induction fuel generalizing cursor with
  | zero =>rw [runRoutingBelowCursor];simp [Comp.bind_cost',Comp.wordZeroGuard_val,
      Comp.wordZeroGuard_cost,routingBelowCursorReference]
  | succ fuel ih =>
    rw [runRoutingBelowCursor]
    dsimp only [Comp.realLt,Comp.emit]
    simp only [Comp.bind_cost',Comp.bind_val',Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost,
      Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.emit_cost,Comp.emit_val,Comp.invoke_val,routingBelowCursorReference]
    by_cases below : (2:ℝ)^exponent*(readWeight ⟨cursor,by omega⟩).val<lower
    · have tail:=ih (cursor+1) (by omega)
      have reader:=readerCost ⟨cursor,by omega⟩
      have nextBound:=routingBelowCursorReference_bounds readWeight exponent lower fuel (cursor+1) (by omega)
      have gap : routingBelowCursorReference readWeight exponent lower fuel (cursor+1) (by omega)-cursor=
          routingBelowCursorReference readWeight exponent lower fuel (cursor+1) (by omega)-(cursor+1)+1 :=by omega
      simp only [Comp.doubleReal_val,below,decide_true,↓reduceIte,Nat.add_sub_cancel,
        Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,Comp.emit] at *
      have scaled:=Comp.doubleReal_cost exponent (readWeight ⟨cursor,by omega⟩).val
      simp only [Comp.cost] at scaled
      rw [gap]
      nlinarith
    · have reader:=readerCost ⟨cursor,by omega⟩
      simp only [Comp.doubleReal_val,below,decide_false,Bool.false_eq_true,↓reduceIte,
        Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,
        Comp.emit,Comp.pure,Nat.sub_self] at *
      have scaled:=Comp.doubleReal_cost exponent (readWeight ⟨cursor,by omega⟩).val
      simp only [Comp.cost] at scaled
      nlinarith

 theorem scanRoutingBelowCursor_cost_removed {n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ) (lower : ℝ)
    (cursor : ℕ) (bounds : cursor≤n) (B : ℕ) (readerCost : ∀i,(readWeight i).cost≤B) :
    (scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower cursor bounds).cost≤
      (B+5*exponent+12)*
        ((scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower cursor bounds).val-cursor+1)+4 :=by
  have result:=runRoutingBelowCursor_cost_removed readWeight exponent lower (sizeWord-cursor) cursor (by omega) B readerCost
  unfold scanRoutingBelowCursor
  dsimp only [Comp.emit]
  simp only [Comp.invoke_val]
  simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil,Comp.invoke_trace] at *
  omega

end SSSP.Routing
