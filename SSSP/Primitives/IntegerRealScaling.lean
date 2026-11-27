import SSSP.Model.ControlPrimitives
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Binary integer-to-real scaling by a forward tail loop. Two real registers
hold the current source and accumulator. No parity stack or uncharged real
multiplication is used. Scalar compositions are inline blocks; the tail
transition has its explicit call instruction. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

private noncomputable def scaleRealByNatLoop (factor : ℕ) (value accumulator : ℝ) : Comp ℝ :=
  Comp.bind (Comp.wordZeroGuard factor) fun guard=>
  if stopped : guard.val=true then Comp.pure accumulator else
    have positive : 0<factor :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    let bit:=Comp.emit .wordBit (factor%2)
    let odd:=Comp.emit .wordCmp (decide (bit.val=1))
    let selected:=Comp.emit .branch odd.val
    let added:=if selected.val then Comp.realAdd accumulator value else Comp.pure accumulator
    let doubled:=Comp.realAdd value value
    let quotient:=Comp.emit .wordShift (factor/2)
    let rest:=scaleRealByNatLoop quotient.val doubled.val added.val
    ⟨rest.val,bit.trace++odd.trace++selected.trace++added.trace++doubled.trace++quotient.trace++[.call]++rest.trace⟩
termination_by factor
decreasing_by change factor/2<factor;exact Nat.div_lt_self positive (by decide)

private theorem scaleRealByNatLoop_val (factor : ℕ) (value accumulator : ℝ) :
    (scaleRealByNatLoop factor value accumulator).val=accumulator+(factor : ℝ)*value :=by
  induction factor using Nat.strong_induction_on generalizing value accumulator with
  | h factor ih=>
    rw [scaleRealByNatLoop]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Comp.emit_val,decide_eq_true_eq]
    by_cases zero : factor=0
    · simp [zero]
    · simp only [zero,↓reduceDIte]
      rw [ih (factor/2) (Nat.div_lt_self (by omega) (by decide))]
      simp only [Comp.realAdd_val]
      have parity:=Nat.mod_add_div factor 2
      have bitBound:=Nat.mod_lt factor (by decide : 0<2)
      by_cases odd : factor%2=1
      · have number : factor=2*(factor/2)+1 :=by omega
        have cast : (factor : ℝ)=2*((factor/2 : ℕ) : ℝ)+1 :=by exact_mod_cast number
        simp only [odd,decide_true,ite_true,Comp.realAdd_val]
        rw [cast]
        ring
      · have number : factor=2*(factor/2) :=by omega
        have cast : (factor : ℝ)=2*((factor/2 : ℕ) : ℝ) :=by exact_mod_cast number
        simp only [odd,decide_false,Bool.false_eq_true,ite_false,Comp.pure_val]
        rw [cast]
        ring

private theorem scaleRealByNatLoop_zero_cost (value accumulator : ℝ) :
    (scaleRealByNatLoop 0 value accumulator).cost=2 :=by
  rw [scaleRealByNatLoop,Comp.bind_cost']
  simp [Comp.wordZeroGuard_val]

private theorem scaleRealByNatLoop_cost (factor : ℕ) (value accumulator : ℝ) :
    (scaleRealByNatLoop factor value accumulator).cost≤9*(Nat.log 2 factor+1)+2 :=by
  induction factor using Nat.strong_induction_on generalizing value accumulator with
  | h factor ih=>
    rw [scaleRealByNatLoop,Comp.bind_cost']
    simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Comp.emit_val]
    by_cases zero : factor=0
    · simp [zero]
    · simp only [zero,decide_false,Bool.false_eq_true,↓reduceDIte]
      by_cases one : factor=1
      · subst factor
        have base:=scaleRealByNatLoop_zero_cost (value+value) (accumulator+value)
        simp only [Comp.cost] at base
        norm_num only [Nat.reduceDiv,Nat.reduceMod,decide_true,ite_true,Nat.log_one_right,
          Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,Comp.realAdd,Comp.pure]
        omega
      · have quotient : factor/2<factor :=Nat.div_lt_self (by omega) (by decide)
        have logEq : Nat.log 2 factor=Nat.log 2 (factor/2)+1 :=
          Nat.log_of_one_lt_of_le (by decide) (by omega)
        have rest:=ih (factor/2) quotient (value+value)
          (if decide (factor%2=1) then accumulator+value else accumulator)
        rw [logEq]
        simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,
          Comp.realAdd,Comp.pure] at *
        clear ih
        by_cases bitOne : factor%2=1 <;>
          simp only [bitOne,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,
            ↓reduceIte,List.length_cons,List.length_nil] at rest ⊢ <;>omega

noncomputable def scaleRealByNat (factor : ℕ) (value : ℝ) : Comp ℝ :=
  let zero:=Comp.emit .realZero (0 : ℝ)
  let run:=scaleRealByNatLoop factor value zero.val
  ⟨run.val,zero.trace++run.trace⟩

@[simp] theorem scaleRealByNat_val (factor : ℕ) (value : ℝ) :
    (scaleRealByNat factor value).val=(factor : ℝ)*value :=by
  simp only [scaleRealByNat,Comp.emit_val,scaleRealByNatLoop_val,zero_add]

theorem scaleRealByNat_cost (factor : ℕ) (value : ℝ) :
    (scaleRealByNat factor value).cost≤10*(Nat.log 2 factor+1)+3 :=by
  have run:=scaleRealByNatLoop_cost factor value 0
  unfold scaleRealByNat
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_singleton]
  unfold Comp.cost at run
  omega

noncomputable def scaleRealByNatCube (factor : ℕ) (value : ℝ) : Comp ℝ :=
  Comp.bind (scaleRealByNat factor value) fun first =>
  Comp.bind (scaleRealByNat factor first) fun second =>
    scaleRealByNat factor second

@[simp] theorem scaleRealByNatCube_val (factor : ℕ) (value : ℝ) :
    (scaleRealByNatCube factor value).val=(factor : ℝ)^3*value := by
  simp only [scaleRealByNatCube,Comp.bind_val',scaleRealByNat_val]
  ring

theorem scaleRealByNatCube_cost (factor : ℕ) (value : ℝ) :
    (scaleRealByNatCube factor value).cost≤30*(Nat.log 2 factor+1)+9 := by
  have h1:=scaleRealByNat_cost factor value
  have h2:=scaleRealByNat_cost factor (scaleRealByNat factor value).val
  have h3:=scaleRealByNat_cost factor (scaleRealByNat factor (scaleRealByNat factor value).val).val
  simp only [scaleRealByNatCube,Comp.bind_cost']
  omega

end SSSP.Primitives
