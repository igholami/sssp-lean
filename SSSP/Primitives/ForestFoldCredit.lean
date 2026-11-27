import SSSP.Model.CostModel

/-! Exact absorption of the fold's five per-item control operations into a
recursive subtree credit. The final empty-list guard still costs one. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.Fold
open SSSP.Model

theorem cost_le_credit {α C : Type} (step : C→α→Comp C) (items : List α) (weight : α→ℕ)
    (hstep : ∀x∈items,∀out,(step out x).cost+5≤weight x) (out : C) :
    (Comp.foldlM step out items).cost≤(items.map weight).sum+1 := by
  induction items generalizing out with
  | nil => simp [Comp.foldlM,Comp.bind_cost',Comp.emit_cost,Comp.pure_cost]
  | cons x xs ih =>
    have hh := hstep x List.mem_cons_self out
    have ht := ih (fun y hy=>hstep y (List.mem_cons_of_mem _ hy)) (step out x).val
    rw [Comp.foldlM]
    simp only [Comp.bind_cost',Comp.emit_bindProduced_cost,Comp.emit_cost,Comp.emit_val,
      List.map_cons,List.sum_cons]
    omega

end SSSP.Primitives.Fold
