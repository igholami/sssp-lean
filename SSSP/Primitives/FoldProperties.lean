import SSSP.Model.CostModel
import Mathlib.Tactic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.Fold
open SSSP.Model

@[simp] theorem nil_val {α C : Type} (step : C→α→Comp C) (out : C) :
    (Comp.foldlM step out []).val=out :=by
  simp only [Comp.foldlM,Comp.bind_val',Comp.emit_val,Comp.pure_val]

@[simp] theorem cons_val {α C : Type} (step : C→α→Comp C) (out : C) (x : α) (xs : List α) :
    (Comp.foldlM step out (x::xs)).val=(Comp.foldlM step (step out x).val xs).val :=by
  rw [Comp.foldlM]
  simp only [Comp.bind_val',Comp.emit_bindProduced_val,Comp.emit_val]

theorem preserves {α C : Type} (step : C→α→Comp C) (items : List α) (P : C→Prop)
    (hstep : ∀x∈items,∀out,P out→P (step out x).val) (out : C) (hout : P out) :
    P (Comp.foldlM step out items).val := by
  induction items generalizing out with
  | nil=>simpa only [nil_val] using hout
  | cons x xs ih=>
      rw [cons_val]
      exact ih (fun y hy=>hstep y (List.mem_cons_of_mem _ hy)) (step out x).val
        (hstep x List.mem_cons_self out hout)

theorem eventually {α C : Type} (step : C→α→Comp C) (items : List α) (P : C→Prop)
    (hstep : ∀x∈items,∀out,P out→P (step out x).val) (out : C)
    (hout : P out ∨ ∃x∈items,∀cache,P (step cache x).val) :
    P (Comp.foldlM step out items).val := by
  induction items generalizing out with
  | nil=>simpa only [nil_val,List.not_mem_nil,false_and,exists_false,or_false] using hout
  | cons x xs ih=>
      rw [cons_val]
      apply ih (fun y hy=>hstep y (List.mem_cons_of_mem _ hy))
      rcases hout with hout|⟨y,hy,hyP⟩
      · exact Or.inl (hstep x List.mem_cons_self out hout)
      · rcases List.mem_cons.mp hy with rfl|hy
        · exact Or.inl (hyP out)
        · exact Or.inr ⟨y,hy,hyP⟩

theorem cost_le {α C : Type} (step : C→α→Comp C) (items : List α) (weight : α→ℕ)
    (hstep : ∀x∈items,∀out,(step out x).cost≤weight x) (out : C) :
    (Comp.foldlM step out items).cost≤(items.map weight).sum+5*items.length+1 := by
  induction items generalizing out with
  | nil=>simp [Comp.foldlM,Comp.bind_cost',Comp.emit_cost,Comp.pure_cost]
  | cons x xs ih=>
      have hh:=hstep x List.mem_cons_self out
      have ht:=ih (fun y hy=>hstep y (List.mem_cons_of_mem _ hy)) (step out x).val
      rw [Comp.foldlM]
      simp only [Comp.bind_cost',Comp.emit_bindProduced_cost,Comp.emit_cost,Comp.emit_val,
        List.map_cons,List.sum_cons,List.length_cons]
      omega
end SSSP.Primitives.Fold
