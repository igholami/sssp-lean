import SSSP.Model.WhileRefinement
import SSSP.Model.CompLoopLaws

/-! Erased reference loops omit controls; actual loops retain and pay them. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model
variable {α β : Type}

def slotBareLoop (step : α → Comp (β ⊕ α)) (zero : α → Comp β) : ℕ → α → Comp β
  | 0,s => zero s
  | n+1,s => Comp.bind (step s) fun result =>
    match result with
    | .inl result => Comp.pure result
    | .inr next => slotBareLoop step zero n next

def slotStepCredit : β ⊕ α → ℕ
  | .inl _ => 5
  | .inr _ => 3

theorem slotControlled_refines
    (actual reference : α → Comp (β ⊕ α)) (actualZero referenceZero : α → Comp β)
    (step : ∀s, Comp.RefinesWith 8 slotStepCredit (actual s) (reference s))
    (zero : ∀s, Comp.RefinesWith 8 (fun _ => 3) (actualZero s) (referenceZero s)) :
    ∀n s, Comp.RefinesWith 8 (fun _ => 3)
      (Comp.whileFuel actual actualZero n s) (slotBareLoop reference referenceZero n s) := by
  intro n
  induction n with
  | zero => exact zero
  | succ n ih =>
    intro s
    have hv := (step s).val_eq
    cases hs : (reference s).val with
    | inl result =>
      have ha := hv.trans hs
      constructor
      · simp only [Comp.whileFuel, slotBareLoop, Comp.bind_val', Comp.emit_val, ha, hs, Comp.pure_val]
      · have hc := (step s).cost_le
        simp only [slotStepCredit, ha] at hc
        simp only [Comp.whileFuel, slotBareLoop, Comp.cost, Comp.bind, Comp.emit,
          ha, hs, Comp.pure, List.length_append, List.length_cons, List.length_nil,
          Nat.add_zero, Nat.zero_add]
        simp only [Comp.cost] at hc
        omega
    | inr next =>
      have ha := hv.trans hs
      constructor
      · simpa only [Comp.whileFuel, slotBareLoop, Comp.bind_val', Comp.emit_val, ha, hs] using (ih next).val_eq
      · have hc := (step s).cost_le
        simp only [slotStepCredit, ha] at hc
        have hn := (ih next).cost_le
        simp only [Comp.whileFuel, slotBareLoop, Comp.cost, Comp.bind, Comp.emit,
          ha, hs, List.length_append, List.length_cons, List.length_nil,
          Nat.add_zero, Nat.zero_add]
        simp only [Comp.cost] at hc hn
        omega
end SSSP.Evaluation
