import SSSP.Primitives.WordMultiply

/-! Counted word powers, used for the fixed polynomial branch threshold. -/
/- Scalar entry wrappers and primitive compositions are inline blocks. A
recursive transition is an algorithm invocation and has an explicit call
operation; bind/map/proof transport are accounting composition, not additional
runtime subroutine invocations. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def wordPower (a fuel : ℕ) : Comp ℕ :=
  Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
  if stopped : guard.val=true then Comp.pure 1 else
    have positive : 0<fuel :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    (Comp.emit .wordSub (fuel-1)).bindCertified fun remaining equality=>
    Comp.bind (Comp.emit .call ()) fun _=>
    Comp.bind (wordPower a remaining) fun previous=>wordMultiply previous a
termination_by fuel
decreasing_by
  simp only [Comp.emit_val] at equality
  omega

theorem wordPower_val (a fuel : ℕ) : (wordPower a fuel).val = a ^ fuel := by
  induction fuel with
  | zero => rw [wordPower];simp [Comp.bind_val',Comp.bind_cost',Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost]
  | succ fuel ih =>
    rw [wordPower]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
      decide_false,Bool.false_eq_true,↓reduceDIte]
    dsimp only [Comp.bind, Comp.emit, Comp.bindCertified, Comp.pure]
    simp only [Nat.add_sub_cancel]
    rw [wordMultiply_val, ih, pow_succ]

theorem wordPower_cost (a fuel : ℕ) :
    (wordPower a fuel).cost ≤ fuel * (18 * Nat.clog 2 (a + 1) + 11) + 2 := by
  induction fuel with
  | zero => rw [wordPower];simp [Comp.bind_val',Comp.bind_cost',Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost]
  | succ fuel ih =>
    rw [wordPower]
    simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,↓reduceDIte]
    dsimp only [Comp.bind, Comp.emit, Comp.bindCertified, Comp.pure, Comp.cost]
    simp only [Nat.add_sub_cancel]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hm := wordMultiply_cost (wordPower a fuel).val a
    dsimp only [Comp.cost] at hm ih
    simp only [Nat.add_mul, Nat.one_mul]
    omega

end SSSP.Primitives
