import SSSP.Model.CostModel
import Mathlib.Tactic

/-! Successive doubling with an erased termination measure. Divisions and
ceilings occur only in the proof bound used to compare with the old traversal. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model
open scoped Classical

noncomputable def doublingTableMeasure (unit top cur : ℝ) : ℕ :=Nat.ceil ((top-cur)/unit)

theorem doublingTableMeasure_decreases (unit top cur : ℝ) (hunit : 0<unit)
    (hcur : unit≤cur) (hnext : cur+cur≤top) :
    doublingTableMeasure unit top (cur+cur)<doublingTableMeasure unit top cur :=by
  have hq : (top-(cur+cur))/unit≤(top-cur)/unit-1 :=by
    have hh :=div_le_div_of_nonneg_right (show top-(cur+cur)≤top-cur-unit by linarith) hunit.le
    have he : (top-cur-unit)/unit=(top-cur)/unit-1 :=by field_simp
    simpa only [he] using hh
  have hc :=Nat.ceil_mono hq
  rw [Nat.ceil_sub_one] at hc
  have hp : 0<Nat.ceil ((top-cur)/unit) :=Nat.ceil_pos.mpr (div_pos (by linarith) hunit)
  unfold doublingTableMeasure
  omega

noncomputable def doublingTableUnbounded (unit top : ℝ) (hunit : 0<unit)
    (cur : ℝ) (hcur : unit≤cur) (acc : List ℝ) : Comp (List ℝ) :=
  let next :=Comp.realAdd cur cur
  let test :=Comp.realLe next.val top
  if ht : test.val=true then
    let rest :=doublingTableUnbounded unit top hunit next.val
      (by change unit≤cur+cur;linarith) (next.val::acc)
    ⟨rest.val,next.trace++test.trace++rest.trace⟩
  else
    let last :=Comp.emitN .arrayRead acc.length acc.reverse
    ⟨last.val,next.trace++test.trace++last.trace⟩
termination_by doublingTableMeasure unit top cur
decreasing_by
  change doublingTableMeasure unit top (cur+cur)<doublingTableMeasure unit top cur
  apply doublingTableMeasure_decreases unit top cur hunit hcur
  exact of_decide_eq_true ht

/-- Mathematical bounded reference with the identical primitive operations. -/
noncomputable def doublingTableBounded (top : ℝ) : ℕ→ℝ→List ℝ→Comp (List ℝ)
  | 0,_,acc =>Comp.pure acc.reverse
  | fuel+1,cur,acc =>
    let next :=Comp.realAdd cur cur
    let test :=Comp.realLe next.val top
    let rest :=if test.val=true then doublingTableBounded top fuel next.val (next.val::acc)
      else Comp.emitN .arrayRead acc.length acc.reverse
    ⟨rest.val,next.trace++test.trace++rest.trace⟩

theorem doublingTableBounded_eq_unbounded (unit top : ℝ) (hunit : 0<unit) :
    ∀fuel cur (hcur : unit≤cur) acc,
    doublingTableMeasure unit top cur+1≤fuel →
    doublingTableBounded top fuel cur acc=doublingTableUnbounded unit top hunit cur hcur acc :=by
  intro fuel
  induction fuel with
  | zero =>intro cur hcur acc hbound;omega
  | succ fuel ih =>
    intro cur hcur acc hbound
    rw [doublingTableBounded,doublingTableUnbounded]
    by_cases ht : (Comp.realLe (Comp.realAdd cur cur).val top).val=true
    · simp only [ht,ite_true,dite_true]
      have hnext : cur+cur≤top :=of_decide_eq_true ht
      have hd :=doublingTableMeasure_decreases unit top cur hunit hcur hnext
      have hc : unit≤(Comp.realAdd cur cur).val :=by change unit≤cur+cur;linarith
      have hb : doublingTableMeasure unit top (Comp.realAdd cur cur).val+1≤fuel :=by
        change doublingTableMeasure unit top (cur+cur)+1≤fuel
        omega
      rw [ih _ hc _ hb]
    · simp only [ht,Bool.false_eq_true,ite_false,dite_false]

noncomputable def runtimeDoublingTable (unit top : ℝ) (hunit : 0<unit) : Comp (List ℝ) :=
  doublingTableUnbounded unit top hunit unit (le_refl _) [unit]

theorem runtimeDoublingTable_eq_bounded (unit top : ℝ) (hunit : 0<unit) :
    runtimeDoublingTable unit top hunit=
      doublingTableBounded top (Nat.ceil (top/unit)+1) unit [unit] :=by
  apply (doublingTableBounded_eq_unbounded unit top hunit _ _ (le_refl _) _ ?_).symm
  have hq : (top-unit)/unit≤top/unit :=div_le_div_of_nonneg_right (by linarith) hunit.le
  exact Nat.add_le_add_right (Nat.ceil_mono hq) 1
end SSSP.Evaluation
