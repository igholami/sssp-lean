import SSSP.Model.CostModel
import Mathlib.Data.Finset.Lattice.Fold
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def wordMaximum {α : Type} (key : α → ℕ) : List α → Comp ℕ
 | [] => Comp.pure 0
 | x::xs => Comp.bind (wordMaximum key xs) fun previous =>
   Comp.bind (Comp.emit .arrayRead (key x)) fun value =>
   Comp.bind (Comp.emit .wordCmp (decide (previous≤value))) fun greater =>
   Comp.bind (Comp.emit .branch greater) fun greater =>
     Comp.emit .arrayWrite (if greater then value else previous)

theorem wordMaximum_val {α : Type} [DecidableEq α] (key : α → ℕ) (xs : List α) :
 (wordMaximum key xs).val=xs.toFinset.sup key := by
 induction xs with
 | nil => rfl
 | cons x xs ih =>
   simp only [wordMaximum,Comp.bind_val',Comp.emit_val,ih,List.toFinset_cons,Finset.sup_insert]
   by_cases h : xs.toFinset.sup key≤key x
   · simp only [h,decide_true,↓reduceIte,max_eq_left h]
   · have hh : key x≤xs.toFinset.sup key := le_of_lt (lt_of_not_ge h)
     simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,max_eq_right hh]

theorem wordMaximum_cost {α : Type} (key : α → ℕ) (xs : List α) :
 (wordMaximum key xs).cost=4*xs.length := by
 induction xs with
 | nil => rfl
 | cons x xs ih =>
   simp only [wordMaximum,Comp.bind_cost',Comp.emit_cost,ih,List.length_cons]
   omega

end SSSP.Primitives
