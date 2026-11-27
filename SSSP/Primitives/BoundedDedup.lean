import SSSP.Model.CostModel
import Mathlib.Data.List.Dedup

/-! Rightmost-occurrence deduplication by one bounded-ID flag array. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

def boundedDedupAux {n : ℕ} : List (Fin n) → (Fin n → Bool) → Comp (List (Fin n) × (Fin n → Bool))
  | [], seen => Comp.pure ([],seen)
  | x::rest, seen =>
    Comp.bind (boundedDedupAux rest seen) fun tail =>
    Comp.bind (Comp.emit .arrayRead (tail.2 x)) fun present =>
    Comp.bind (Comp.emit .branch present) fun present =>
      if present then Comp.pure tail else
        Comp.bind (Comp.emit .arrayWrite (Function.update tail.2 x true)) fun flags =>
          Comp.emit .arrayWrite (x::tail.1,flags)

theorem boundedDedupAux_flags {n : ℕ} (xs : List (Fin n)) (seen : Fin n → Bool) (v : Fin n) :
    (boundedDedupAux xs seen).val.2 v=true ↔ v∈xs ∨ seen v=true := by
  induction xs generalizing v with
  | nil => simp [boundedDedupAux]
  | cons x rest ih =>
    simp only [boundedDedupAux,Comp.bind_val',Comp.emit_val]
    cases hp : (boundedDedupAux rest seen).val.2 x with
    | true =>
      simp only [ite_true,Comp.pure_val]
      have hx := (ih x).mp hp
      rw [ih v]
      simp only [List.mem_cons]
      constructor
      · tauto
      · rintro ((rfl | hv) | hv)
        · exact hx
        · exact Or.inl hv
        · exact Or.inr hv
    | false =>
      simp only [Bool.false_eq_true,ite_false,Comp.bind_val',Comp.emit_val]
      by_cases hv : v=x
      · subst v
        simp only [Function.update_self,List.mem_cons_self,true_or]
      · rw [Function.update_of_ne hv,ih v]
        simp only [List.mem_cons,hv,false_or]

theorem boundedDedupAux_values {n : ℕ} (xs : List (Fin n)) (seen : Fin n → Bool) :
    (boundedDedupAux xs seen).val.1=xs.dedup.filter (fun v => !(seen v)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [boundedDedupAux,Comp.bind_val',Comp.emit_val]
    by_cases hm : x∈rest
    · have hp : (boundedDedupAux rest seen).val.2 x=true :=
        (boundedDedupAux_flags rest seen x).mpr (Or.inl hm)
      simp only [hp,ite_true,Comp.pure_val,ih,List.dedup_cons_of_mem hm]
    · rw [List.dedup_cons_of_notMem hm]
      cases hs : seen x with
      | true =>
        have hp : (boundedDedupAux rest seen).val.2 x=true :=
          (boundedDedupAux_flags rest seen x).mpr (Or.inr hs)
        simp only [hp,ite_true,Comp.pure_val,ih,List.filter_cons,hs,Bool.not_true,Bool.false_eq_true,ite_false]
      | false =>
        have hp : (boundedDedupAux rest seen).val.2 x=false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          rcases (boundedDedupAux_flags rest seen x).mp ht with ht | ht
          · exact hm ht
          · rw [hs] at ht;cases ht
        simp only [hp,Bool.false_eq_true,ite_false,Comp.bind_val',Comp.emit_val,ih,List.filter_cons,
          hs,Bool.not_false,ite_true]

theorem boundedDedupAux_cost {n : ℕ} (xs : List (Fin n)) (seen : Fin n → Bool) :
    (boundedDedupAux xs seen).cost≤4*xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [boundedDedupAux,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost]
    by_cases hp : (boundedDedupAux rest seen).val.2 x=true
    all_goals simp only [hp,Bool.false_eq_true,↓reduceIte,Comp.pure_cost,Comp.bind_cost',Comp.emit_cost,List.length_cons] <;> omega

def boundedDedup {n : ℕ} (xs : List (Fin n)) : Comp (List (Fin n)) :=
  Comp.bind (Comp.emitN .arrayWrite n (fun _ => false)) fun initial =>
  Comp.bind (boundedDedupAux xs initial) fun result => Comp.pure result.1

theorem boundedDedup_val {n : ℕ} (xs : List (Fin n)) : (boundedDedup xs).val=xs.dedup := by
  simp only [boundedDedup,Comp.bind_val',Comp.emitN_val,Comp.pure_val,boundedDedupAux_values,
    Bool.not_false,List.filter_true]

theorem boundedDedup_cost {n : ℕ} (xs : List (Fin n)) : (boundedDedup xs).cost≤n+4*xs.length := by
  have h := boundedDedupAux_cost xs (fun _ => false)
  simp only [boundedDedup,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,Comp.pure_cost,Nat.add_zero]
  omega

end SSSP.Primitives
