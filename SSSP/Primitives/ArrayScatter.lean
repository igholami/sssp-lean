import SSSP.Model.CostModel
import Mathlib.Data.List.Nodup
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

def scatterArray {α β : Type} {n : ℕ} (key : α → Fin n) (value : α → β) :
    List α → (Fin n → β) → Comp (Fin n → β)
  | [], out => Comp.pure out
  | x :: rest, out =>
    Comp.bind (Comp.emit .arrayRead (key x)) fun k =>
    Comp.bind (Comp.emit .arrayRead (value x)) fun v =>
    Comp.bind (Comp.emit .arrayWrite (Function.update out k v)) fun out' => scatterArray key value rest out'

theorem scatterArray_cost {α β : Type} {n : ℕ} (key : α → Fin n) (value : α → β)
    (xs : List α) (out : Fin n → β) : (scatterArray key value xs out).cost = 3 * xs.length := by
  induction xs generalizing out with
  | nil => rfl
  | cons x rest ih => simp only [scatterArray,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]; omega

theorem scatterArray_outside {α β : Type} {n : ℕ} (key : α → Fin n) (value : α → β)
    (xs : List α) (out : Fin n → β) (i : Fin n) (ho : ∀ x ∈ xs, i ≠ key x) :
    (scatterArray key value xs out).val i = out i := by
  induction xs generalizing out with
  | nil => rfl
  | cons x rest ih =>
    simp only [scatterArray,Comp.bind_val',Comp.emit_val]
    rw [ih _ (fun y hy => ho y (List.mem_cons_of_mem _ hy)),Function.update_of_ne (ho x (List.mem_cons_self ..))]

theorem scatterArray_member {α β : Type} {n : ℕ} [DecidableEq α]
    (key : α → Fin n) (value : α → β) (xs : List α) (out : Fin n → β)
    (hn : xs.Nodup) (hi : Function.Injective key) (x : α) (hx : x ∈ xs) :
    (scatterArray key value xs out).val (key x) = value x := by
  induction xs generalizing out with
  | nil => cases hx
  | cons y rest ih =>
    have hd := List.nodup_cons.mp hn
    simp only [scatterArray,Comp.bind_val',Comp.emit_val]
    rcases List.mem_cons.mp hx with hxy | hx
    · subst x
      rw [scatterArray_outside key value rest _ (key y) (by
        intro z hz heq
        exact hd.1 (hi heq ▸ hz)),Function.update_self]
    · exact ih _ hd.2 hx
end SSSP.Primitives
