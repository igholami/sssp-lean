import SSSP.Primitives.FoldProperties

/-! Full trace congruence for equal callbacks on the processed items. The
charged branch, two list reads, callback call and recursive call are preserved. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Evaluation
open SSSP.Model

private theorem computation_eq {α : Type} {left right : Comp α}
    (value : left.val=right.val) (trace : left.trace=right.trace) : left=right := by
  cases left
  cases right
  cases value
  cases trace
  rfl

theorem foldlM_cons_trace {α β : Type} (step : β→α→Comp β) (initial : β) (item : α) (rest : List α) :
    (Comp.foldlM step initial (item::rest)).trace=
      [.branch,.arrayRead,.arrayRead,.call]++(step initial item).trace++[.call]++
        (Comp.foldlM step (step initial item).val rest).trace := by
  rw [Comp.foldlM]
  simp only [Comp.bind,Comp.bindProduced,Comp.emit,List.append_assoc,List.cons_append,List.nil_append]

theorem foldlM_congr_on {α β : Type} (left right : β→α→Comp β) (items : List α)
    (initial : β) (same : ∀ item∈items,∀ state,left state item=right state item) :
    Comp.foldlM left initial items=Comp.foldlM right initial items := by
  induction items generalizing initial with
  | nil => rw [Comp.foldlM,Comp.foldlM]
  | cons item rest ih =>
    have head := same item List.mem_cons_self initial
    have tail := ih (right initial item).val (fun x hx=>same x (List.mem_cons_of_mem _ hx))
    apply computation_eq
    · rw [SSSP.Primitives.Fold.cons_val,SSSP.Primitives.Fold.cons_val,head,tail]
    · rw [foldlM_cons_trace,foldlM_cons_trace,head,tail]

end SSSP.Evaluation
