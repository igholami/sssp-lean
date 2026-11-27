import SSSP.Model.While
import SSSP.Evaluation.OriginStepWF
import SSSP.Evaluation.SlotDefs

/-! Actual origin alignment never initializes a quotient/floor fuel.
The old bounded loop is used only as a mathematical reference. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem stepOriginBack_eq_bounded (D0 nu : ℝ) :
    ∀fuel cur,stepOriginBack D0 nu fuel cur=originBackBounded D0 nu fuel cur := by
  intro fuel
  induction fuel with
  | zero => intro cur;rfl
  | succ fuel ih =>
    intro cur
    rw [stepOriginBack,originBackBounded]
    cases ht : (Comp.signedLe cur (D0,0)).val with
    | false =>
      simp only [Comp.bind,ht,Bool.false_eq_true,ite_false]
      rw [ih]
      simp only [List.append_assoc]
    | true => simp only [Comp.bind,ht,ite_true,Comp.pure,List.append_nil]

noncomputable def originBackRuntime (D0 nu b : ℝ) : Comp ℝ :=
  let positive := Comp.realLt 0 nu
  let loop := if h : positive.val=true then
      stepOriginBackUnbounded D0 nu (of_decide_eq_true h) (b,0)
    else originBackBounded D0 nu 2 (b,0)
  ⟨loop.val,positive.trace++loop.trace⟩

/-- The bounded reference is sufficiently long whenever stepping was selected. -/
theorem originBackRuntime_spec (D0 S nu b : ℝ) (hb : b≤D0+S) :
    (originBackRuntime D0 nu b).val=(stepOriginBack D0 nu (Nat.floor (S/nu)+2) (b,0)).val ∧
    (originBackRuntime D0 nu b).cost=(stepOriginBack D0 nu (Nat.floor (S/nu)+2) (b,0)).cost+1 := by
  rw [stepOriginBack_eq_bounded]
  have hloop : (if h : (Comp.realLt 0 nu).val=true then
      stepOriginBackUnbounded D0 nu (of_decide_eq_true h) (b,0)
      else originBackBounded D0 nu 2 (b,0))=
        originBackBounded D0 nu (Nat.floor (S/nu)+2) (b,0) := by
    by_cases hp : 0<nu
    · have ht : (Comp.realLt 0 nu).val=true := decide_eq_true hp
      simp only [ht,dite_true]
      apply (originBackBounded_eq_unbounded D0 nu hp _ _ ?_).symm
      have hq : ((b : ℝ)-D0)/nu≤S/nu := div_le_div_of_nonneg_right (by linarith) hp.le
      have hc := (Nat.ceil_mono hq).trans (Nat.ceil_le_floor_add_one (S/nu))
      simpa only [originBackMeasure,Comp.SignedReal.val,sub_zero] using (by omega : Nat.ceil ((b-D0)/nu)+1≤Nat.floor (S/nu)+2)
    · have ht : (Comp.realLt 0 nu).val=false := decide_eq_false hp
      simp only [ht,Bool.false_eq_true,dite_false]
      by_cases hs : 0≤S
      · have hq : S/nu≤0 := div_nonpos_of_nonneg_of_nonpos hs (le_of_not_gt hp)
        have hf : Nat.floor (S/nu)=0 := Nat.floor_eq_zero.mpr (by linarith)
        rw [hf]
      · have hb0 : b≤D0 := by linarith
        have hstop : (Comp.signedLe (b,0) (D0,0)).val=true :=
          (Comp.signedLe_val _ _).mpr (by simpa only [Comp.SignedReal.val,sub_zero] using hb0)
        rw [show Nat.floor (S/nu)+2=(Nat.floor (S/nu)+1)+1 by omega]
        rw [originBackBounded,originBackBounded]
        simp only [hstop,ite_true]
  constructor
  · dsimp only [originBackRuntime]
    rw [hloop]
  · dsimp only [originBackRuntime,Comp.cost]
    rw [hloop,List.length_append]
    change 1+_=_+1
    omega

noncomputable def computeSlotOriginRuntime (D0 S nu : ℝ) (parentB : Option ℝ) : Comp ℝ :=
  match parentB with
  | none =>Comp.pure D0
  | some b =>
    Comp.bind (Comp.realAdd D0 S) fun expiry =>
    Comp.bind (Comp.realLt expiry b) fun before =>
      if before then Comp.pure D0 else originBackRuntime D0 nu b
theorem computeSlotOriginRuntime_spec (D0 S nu : ℝ) (parentB : Option ℝ) :
    (computeSlotOriginRuntime D0 S nu parentB).val=(computeSlotOrigin D0 S nu parentB).val ∧
    (computeSlotOriginRuntime D0 S nu parentB).cost≤(computeSlotOrigin D0 S nu parentB).cost+1 := by
  cases parentB with
  | none =>
    simp only [computeSlotOriginRuntime,computeSlotOrigin,Comp.pure_val,Comp.pure_cost]
    exact ⟨True.intro,by omega⟩
  | some b =>
    simp only [computeSlotOriginRuntime,computeSlotOrigin,Comp.bind_val',Comp.bind_cost',Comp.realAdd_val,
      Comp.realAdd_cost]
    by_cases hlt : D0+S<b
    · have ht : (Comp.realLt (D0+S) b).val=true := decide_eq_true hlt
      simp only [ht,↓reduceIte,Comp.pure_val,Comp.pure_cost]
      exact ⟨True.intro,by omega⟩
    · have ht : (Comp.realLt (D0+S) b).val=false := decide_eq_false hlt
      simp only [ht,Bool.false_eq_true,↓reduceIte]
      have hs := originBackRuntime_spec D0 S nu b (le_of_not_gt hlt)
      exact ⟨hs.1,by omega⟩

theorem computeSlotOriginRuntime_refines (D0 S nu : ℝ) (parentB : Option ℝ) :
    Comp.Refines 2 (computeSlotOriginRuntime D0 S nu parentB) (computeSlotOrigin D0 S nu parentB) := by
  have hs := computeSlotOriginRuntime_spec D0 S nu parentB
  refine ⟨hs.1,?_⟩
  cases parentB with
  | none =>simp only [computeSlotOriginRuntime,computeSlotOrigin,Comp.pure_cost];omega
  | some b =>
    have hp : 2≤(computeSlotOrigin D0 S nu (some b)).cost := by
      simp only [computeSlotOrigin,Comp.bind_cost',Comp.realAdd_cost,Comp.realAdd_val]
      have hcompare : (Comp.realLt (D0+S) b).cost=1 := rfl
      rw [hcompare]
      omega
    omega
end SSSP.Evaluation
