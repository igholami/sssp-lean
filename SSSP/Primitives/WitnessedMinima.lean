import SSSP.Primitives.SplitFindmin

/-! Minimum registers carrying the actual attaining record pointer. A missing
pointer denotes infinity. Ties retain the left input pointer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

abbrev WitnessedMinimum (α : Type) :=Option (ℝ×α)

def WitnessedMinimum.value {α : Type} : WitnessedMinimum α → WithTop ℝ
  | none =>⊤
  | some record =>(record.1 : WithTop ℝ)

noncomputable def compWitnessMin {α : Type} (left right : WitnessedMinimum α) :
    Comp (WitnessedMinimum α) :=
  Comp.bind (Comp.emit .branch left) fun left =>
  Comp.bind (Comp.emit .branch right) fun right =>
    match left,right with
    | none,_ =>Comp.emit .arrayRead right
    | _,none =>Comp.emit .arrayRead left
    | some a,some b =>
      Comp.bind (Comp.emit .arrayRead a.1) fun x =>
      Comp.bind (Comp.emit .arrayRead b.1) fun y =>
      Comp.bind (Comp.realLe x y) fun le =>
      Comp.bind (Comp.emit .branch le) fun pick =>
        if pick then Comp.emit .arrayRead (some a) else Comp.emit .arrayRead (some b)

theorem compWitnessMin_selects {α : Type} (left right : WitnessedMinimum α) :
    (compWitnessMin left right).val=left ∨(compWitnessMin left right).val=right := by
  cases left with
  | none =>right;rfl
  | some a =>
    cases right with
    | none =>left;rfl
    | some b =>
      simp only [compWitnessMin,Comp.bind_val',Comp.emit_val,Comp.realLe]
      by_cases h : a.1≤b.1 <;> simp [h]

@[simp] theorem compWitnessMin_value {α : Type} (left right : WitnessedMinimum α) :
    WitnessedMinimum.value (compWitnessMin left right).val=
      min (WitnessedMinimum.value left) (WitnessedMinimum.value right) := by
  cases left with
  | none =>simp [compWitnessMin,Comp.bind_val',Comp.emit_val,WitnessedMinimum.value]
  | some a =>
    cases right with
    | none =>simp [compWitnessMin,Comp.bind_val',Comp.emit_val,WitnessedMinimum.value]
    | some b =>
      simp only [compWitnessMin,Comp.bind_val',Comp.emit_val,Comp.realLe]
      by_cases h : a.1≤b.1
      · simp only [h,decide_true,ite_true,Comp.emit_val,WitnessedMinimum.value]
        exact (min_eq_left (WithTop.coe_le_coe.mpr h)).symm
      · simp only [h,decide_false,Bool.false_eq_true,ite_false,Comp.emit_val,WitnessedMinimum.value]
        exact (min_eq_right (WithTop.coe_le_coe.mpr (le_of_not_ge h))).symm

theorem compWitnessMin_cost {α : Type} (left right : WitnessedMinimum α) :
    (compWitnessMin left right).cost≤7 := by
  cases left with
  | none =>cases right <;> norm_num [compWitnessMin,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  | some a =>
    cases right with
    | none =>norm_num [compWitnessMin,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    | some b =>
      have hc : (if (Comp.realLe a.1 b.1).val then Comp.emit .arrayRead (some a)
          else Comp.emit .arrayRead (some b)).cost=1 :=by
        cases (Comp.realLe a.1 b.1).val <;> rfl
      simp only [compWitnessMin,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realLe_cost]
      rw [hc]

theorem compWitnessMin_origin {α : Type} (valid : ℝ → α → Prop)
    (left right : WitnessedMinimum α)
    (hl : ∀w id,left=some (w,id) →valid w id)
    (hr : ∀w id,right=some (w,id) →valid w id) :
    ∀w id,(compWitnessMin left right).val=some (w,id) →valid w id := by
  intro w id h
  rcases compWitnessMin_selects left right with he|he
  · exact hl w id (he.symm.trans h)
  · exact hr w id (he.symm.trans h)

end SSSP.Primitives
