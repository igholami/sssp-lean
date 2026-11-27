import SSSP.Primitives.IntegerRealScaling
import SSSP.Model.ControlPrimitives

/-! Integer powers by a forward tail loop over a single real register.
Loop tests, predecessor, recursive transition and integer-scaling work are all
counted. No deferred stack of real-scaling continuations is constructed. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def scaleRealByNatPower (factor power : ℕ) (value : ℝ) : Comp ℝ :=
  Comp.bind (Comp.wordZeroGuard power) fun guard=>
  if stopped : guard.val=true then Comp.pure value else
    have positive : 0<power :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    let remaining:=Comp.emit .wordSub (power-1)
    let scaled:=scaleRealByNat factor value
    let rest:=scaleRealByNatPower factor remaining.val scaled.val
    ⟨rest.val,remaining.trace++scaled.trace++[.call]++rest.trace⟩
termination_by power
decreasing_by change power-1<power;omega

@[simp] theorem scaleRealByNatPower_val (factor power : ℕ) (value : ℝ) :
    (scaleRealByNatPower factor power value).val=(factor : ℝ)^power*value :=by
  induction power generalizing value with
  | zero=>
    rw [scaleRealByNatPower]
    simp [Comp.bind_val',Comp.wordZeroGuard_val]
  | succ power ih=>
    rw [scaleRealByNatPower]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel]
    rw [ih,scaleRealByNat_val,pow_succ]
    ring

theorem scaleRealByNatPower_cost (factor power : ℕ) (value : ℝ) :
    (scaleRealByNatPower factor power value).cost≤power*(10*(Nat.log 2 factor+1)+7)+2 :=by
  induction power generalizing value with
  | zero=>
    rw [scaleRealByNatPower]
    simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ power ih=>
    rw [scaleRealByNatPower,Comp.bind_cost']
    simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel]
    have step:=scaleRealByNat_cost factor value
    have rest:=ih (scaleRealByNat factor value).val
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    unfold Comp.cost at step rest
    nlinarith

end SSSP.Primitives
