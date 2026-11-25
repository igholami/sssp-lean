import SSSP.Model.CostModel
import Mathlib.Tactic

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model

/-- Write one block's actual computed local labels back to the global state array. -/
noncomputable def scatterBlockLabels {n k : ℕ} (embed : Fin k → Fin n)
    (localValues : Fin k → WithTop ℝ) : List (Fin k) →
    (Fin n → WithTop ℝ) → Comp (Fin n → WithTop ℝ)
  | [], labels => Comp.pure labels
  | i :: rest, labels =>
      Comp.bind (Comp.emit .arrayRead (embed i)) fun x =>
      Comp.bind (Comp.emit .arrayRead (localValues i)) fun value =>
      Comp.bind (Comp.emit .arrayWrite (Function.update labels x value)) fun labels' =>
        scatterBlockLabels embed localValues rest labels'

theorem scatterBlockLabels_cost {n k : ℕ} (embed : Fin k → Fin n)
    (localValues : Fin k → WithTop ℝ) (is : List (Fin k)) (labels : Fin n → WithTop ℝ) :
    (scatterBlockLabels embed localValues is labels).cost = 3 * is.length := by
  induction is generalizing labels with
  | nil => rfl
  | cons i rest ih =>
    simp only [scatterBlockLabels, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, ih, List.length_cons]
    omega

theorem scatterBlockLabels_outside {n k : ℕ} (embed : Fin k → Fin n)
    (localValues : Fin k → WithTop ℝ) (is : List (Fin k)) (labels : Fin n → WithTop ℝ)
    (x : Fin n) (hx : ∀ i ∈ is, embed i ≠ x) :
    (scatterBlockLabels embed localValues is labels).val x = labels x := by
  induction is generalizing labels with
  | nil => rfl
  | cons i rest ih =>
    simp only [scatterBlockLabels, Comp.bind_val', Comp.emit_val]
    rw [ih _ (fun j hj => hx j (List.mem_cons_of_mem _ hj))]
    exact Function.update_of_ne (Ne.symm (hx i (List.mem_cons_self ..))) _ _

theorem scatterBlockLabels_hit {n k : ℕ} (embed : Fin k → Fin n) (hinj : Function.Injective embed)
    (localValues : Fin k → WithTop ℝ) (is : List (Fin k)) (labels : Fin n → WithTop ℝ)
    (i : Fin k) (hi : i ∈ is) :
    (scatterBlockLabels embed localValues is labels).val (embed i) = localValues i := by
  induction is generalizing labels with
  | nil => cases hi
  | cons j rest ih =>
    simp only [scatterBlockLabels, Comp.bind_val', Comp.emit_val]
    by_cases hir : i ∈ rest
    · exact ih _ hir
    · have hij : i = j := (List.mem_cons.mp hi).resolve_right hir
      subst j
      rw [scatterBlockLabels_outside embed localValues rest _ (embed i) (by
        intro j hj heq
        exact hir (hinj heq ▸ hj))]
      exact Function.update_self _ _ _

/-- Arbitrary pointwise semantic lower bounds survive the actual scatter. -/
theorem scatterBlockLabels_preserves {n k : ℕ} (embed : Fin k → Fin n)
    (localValues : Fin k → WithTop ℝ) (is : List (Fin k))
    (P : Fin n → WithTop ℝ → Prop) (labels : Fin n → WithTop ℝ)
    (hlabels : ∀ x, P x (labels x)) (hlocal : ∀ i ∈ is, P (embed i) (localValues i)) :
    ∀ x, P x ((scatterBlockLabels embed localValues is labels).val x) := by
  induction is generalizing labels with
  | nil => exact hlabels
  | cons i rest ih =>
    simp only [scatterBlockLabels, Comp.bind_val', Comp.emit_val]
    apply ih
    · intro x
      by_cases hx : x = embed i
      · subst x; rw [Function.update_self]; exact hlocal i (List.mem_cons_self ..)
      · rw [Function.update_of_ne hx]; exact hlabels x
    · intro j hj; exact hlocal j (List.mem_cons_of_mem _ hj)

end SSSP.Outer
