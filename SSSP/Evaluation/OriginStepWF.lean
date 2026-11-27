import SSSP.Model.CostModel
import Mathlib.Tactic

/-! Successive signed-real subtraction with proof-only termination measure.
No division, floor, or ceiling is evaluated by the returned algorithm. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model
open scoped Classical

/-- Used only by the well-founded termination proof and comparison theorems. -/
noncomputable def originBackMeasure (D0 nu : ℝ) (cur : Comp.SignedReal) : ℕ :=
  Nat.ceil ((cur.val-D0)/nu)

theorem originBackMeasure_step (D0 nu : ℝ) (hnu : 0<nu) (cur : Comp.SignedReal)
    (hcur : D0<cur.val) :
    originBackMeasure D0 nu (Comp.signedAdd cur (0,nu)).val<originBackMeasure D0 nu cur := by
  have hv : (Comp.signedAdd cur (0,nu)).val.val=cur.val-nu := by
    rw [Comp.signedAdd_val]
    simp only [Comp.SignedReal.val,zero_sub]
    ring
  have hq : ((Comp.signedAdd cur (0,nu)).val.val-D0)/nu=(cur.val-D0)/nu-1 := by
    rw [hv]
    field_simp
    ring
  unfold originBackMeasure
  rw [hq,Nat.ceil_sub_one]
  have hp := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hcur) hnu)
  omega

/-- A signed comparison and signed subtraction are the only arithmetic steps.
The positive-unit proof and the termination measure are erased. -/
noncomputable def stepOriginBackUnbounded (D0 nu : ℝ) (hnu : 0<nu)
    (cur : Comp.SignedReal) : Comp ℝ :=
  let test := Comp.signedLe cur (D0,0)
  if hs : test.val=true then ⟨cur.val,test.trace⟩ else
    let next := Comp.signedAdd cur (0,nu)
    let rest := stepOriginBackUnbounded D0 nu hnu next.val
    ⟨rest.val,test.trace++next.trace++rest.trace⟩
termination_by originBackMeasure D0 nu cur
decreasing_by
  apply originBackMeasure_step D0 nu hnu cur
  apply lt_of_not_ge
  intro hle
  apply hs
  exact (Comp.signedLe_val cur (D0,0)).mpr (by simpa only [Comp.SignedReal.val,sub_zero] using hle)

/-- Bounded mathematical reference, with identical emitted operations. -/
noncomputable def originBackBounded (D0 nu : ℝ) : ℕ→Comp.SignedReal→Comp ℝ
  | 0,cur =>Comp.pure cur.val
  | fuel+1,cur =>
    let test := Comp.signedLe cur (D0,0)
    if test.val=true then ⟨cur.val,test.trace⟩ else
      let next := Comp.signedAdd cur (0,nu)
      let rest := originBackBounded D0 nu fuel next.val
      ⟨rest.val,test.trace++next.trace++rest.trace⟩

theorem originBackBounded_eq_unbounded (D0 nu : ℝ) (hnu : 0<nu) :
    ∀fuel cur,originBackMeasure D0 nu cur+1≤fuel →
      originBackBounded D0 nu fuel cur=stepOriginBackUnbounded D0 nu hnu cur := by
  intro fuel
  induction fuel with
  | zero => intro cur h;omega
  | succ fuel ih =>
    intro cur hbound
    rw [originBackBounded,stepOriginBackUnbounded]
    by_cases hs : (Comp.signedLe cur (D0,0)).val=true
    · simp only [hs,dite_true,dite_false,ite_true,ite_false,Bool.false_eq_true]
    · simp only [hs,dite_true,dite_false,ite_true,ite_false,Bool.false_eq_true]
      have hcur : D0<cur.val := by
        apply lt_of_not_ge
        intro hle
        exact hs ((Comp.signedLe_val cur (D0,0)).mpr (by simpa only [Comp.SignedReal.val,sub_zero] using hle))
      have hm := originBackMeasure_step D0 nu hnu cur hcur
      have hf : originBackMeasure D0 nu (Comp.signedAdd cur (0,nu)).val+1≤fuel := by omega
      rw [ih _ hf]
end SSSP.Evaluation
