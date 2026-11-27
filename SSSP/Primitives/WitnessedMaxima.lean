import SSSP.Primitives.WitnessedMinima
import SSSP.Primitives.DependentTable

/-! Pointwise maxima retaining the actual larger finite input's origin pointer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def compWitnessMax {α : Type} (left right : WitnessedMinimum α) :
    Comp (WitnessedMinimum α) :=
  Comp.bind (Comp.emit .branch left) fun left =>
  Comp.bind (Comp.emit .branch right) fun right =>
    match left,right with
    | none,_ =>Comp.emit .arrayRead none
    | _,none =>Comp.emit .arrayRead none
    | some a,some b =>
      Comp.bind (Comp.emit .arrayRead a.1) fun x =>
      Comp.bind (Comp.emit .arrayRead b.1) fun y =>
      Comp.bind (Comp.realLe y x) fun le =>
      Comp.bind (Comp.emit .branch le) fun pick =>
        if pick then Comp.emit .arrayRead (some a) else Comp.emit .arrayRead (some b)

theorem compWitnessMax_selects {α : Type} (left right : WitnessedMinimum α) :
    (compWitnessMax left right).val=left ∨(compWitnessMax left right).val=right := by
  cases left with
  | none =>left;rfl
  | some a =>
    cases right with
    | none =>right;rfl
    | some b =>
      simp only [compWitnessMax,Comp.bind_val',Comp.emit_val,Comp.realLe]
      by_cases h : b.1≤a.1 <;> simp [h]

@[simp] theorem compWitnessMax_value {α : Type} (left right : WitnessedMinimum α) :
    WitnessedMinimum.value (compWitnessMax left right).val=
      max (WitnessedMinimum.value left) (WitnessedMinimum.value right) := by
  cases left with
  | none =>simp [compWitnessMax,Comp.bind_val',Comp.emit_val,WitnessedMinimum.value]
  | some a =>
    cases right with
    | none =>simp [compWitnessMax,Comp.bind_val',Comp.emit_val,WitnessedMinimum.value]
    | some b =>
      simp only [compWitnessMax,Comp.bind_val',Comp.emit_val,Comp.realLe]
      by_cases h : b.1≤a.1
      · simp only [h,decide_true,ite_true,Comp.emit_val,WitnessedMinimum.value]
        exact (max_eq_left (WithTop.coe_le_coe.mpr h)).symm
      · simp only [h,decide_false,Bool.false_eq_true,ite_false,Comp.emit_val,WitnessedMinimum.value]
        exact (max_eq_right (WithTop.coe_le_coe.mpr (le_of_not_ge h))).symm

theorem compWitnessMax_cost {α : Type} (left right : WitnessedMinimum α) :
    (compWitnessMax left right).cost ≤ 7 := by
  cases left with
  | none =>cases right <;> norm_num [compWitnessMax,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  | some a =>
    cases right with
    | none =>norm_num [compWitnessMax,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    | some b =>
      have hc : (if (Comp.realLe b.1 a.1).val then Comp.emit .arrayRead (some a)
          else Comp.emit .arrayRead (some b)).cost=1 :=by
        cases (Comp.realLe b.1 a.1).val <;> rfl
      simp only [compWitnessMax,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realLe_cost]
      rw [hc]

noncomputable def readWitnessMaxRow {α : Type} {n : ℕ}
    (left right : Fin n → WitnessedMinimum α) (v : Fin n) :
    Comp {out : WitnessedMinimum α // (out=left v ∨out=right v) ∧
      WitnessedMinimum.value out=max (WitnessedMinimum.value (left v)) (WitnessedMinimum.value (right v))} := by
  let a:=Comp.emit .arrayRead (left v)
  let b:=Comp.emit .arrayRead (right v)
  let run:=compWitnessMax a.val b.val
  exact {
    val :=⟨run.val,compWitnessMax_selects a.val b.val,compWitnessMax_value a.val b.val⟩
    trace :=a.trace++b.trace++run.trace }

theorem readWitnessMaxRow_cost {α : Type} {n : ℕ}
    (left right : Fin n → WitnessedMinimum α) (v : Fin n) :
    (readWitnessMaxRow left right v).cost ≤ 9 := by
  have h:=compWitnessMax_cost (left v) (right v)
  unfold readWitnessMaxRow
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+1+(compWitnessMax (left v) (right v)).cost ≤ _
  omega

noncomputable def buildWitnessMaxTable {α : Type} {n : ℕ}
    (left right : Fin n → WitnessedMinimum α) :
    Comp (∀v : Fin n,{out : WitnessedMinimum α // (out=left v ∨out=right v) ∧
      WitnessedMinimum.value out=max (WitnessedMinimum.value (left v)) (WitnessedMinimum.value (right v))}) :=
  buildDependentTable (readWitnessMaxRow left right)

theorem buildWitnessMaxTable_cost {α : Type} {n : ℕ}
    (left right : Fin n → WitnessedMinimum α) :
    (buildWitnessMaxTable left right).cost ≤ 11*n := by
  rw [buildWitnessMaxTable,buildDependentTable_cost]
  have h : ((List.finRange n).map (fun v =>(readWitnessMaxRow left right v).cost)).sum ≤
      ((List.finRange n).map (fun _ =>9)).sum :=
    List.sum_le_sum (fun v hv =>readWitnessMaxRow_cost left right v)
  simp only [List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul] at h
  omega

end SSSP.Primitives
