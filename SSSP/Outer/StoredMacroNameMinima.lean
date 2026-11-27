import SSSP.Outer.StoredPrunedEdgeRecords
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model
open scoped Classical

 def insertNameMinimum (weight : ℝ) : Option ℝ→Option ℝ
  | none=>some weight
  | some old=>some (min weight old)

noncomputable def updateNameMinimum {names : ℕ} (table : Fin names→Option ℝ)
    (idx : Fin names) (weight : ℝ) : Comp (Fin names→Option ℝ) :=
  Comp.bind (Comp.emit .arrayRead (table idx)) fun old=>
  Comp.bind (Comp.emit .branch old.isSome) fun _=>
    match old with
    | none=>Comp.emit .arrayWrite (Function.update table idx (some weight))
    | some value=>Comp.bind (Comp.realLe weight value) fun keepNew=>
        Comp.bind (Comp.emit .branch keepNew) fun keepNew=>
          Comp.emit .arrayWrite (Function.update table idx (some (if keepNew then weight else value)))

@[simp] theorem updateNameMinimum_val {names : ℕ} (table : Fin names→Option ℝ)
    (idx : Fin names) (weight : ℝ) : (updateNameMinimum table idx weight).val=
    Function.update table idx (insertNameMinimum weight (table idx)) := by
  cases h:table idx with
  | none=>simp [updateNameMinimum,Comp.bind_val',Comp.emit_val,h,insertNameMinimum]
  | some old=>
    simp only [updateNameMinimum,Comp.bind_val',Comp.emit_val,h,insertNameMinimum]
    change Function.update table idx (some (if decide (weight≤old)=true then weight else old))=
      Function.update table idx (some (min weight old))
    by_cases hw:weight≤old
    · simp [hw,min_eq_left hw]
    · simp [hw,min_eq_right (le_of_not_ge hw)]

theorem updateNameMinimum_cost {names : ℕ} (table : Fin names→Option ℝ)
    (idx : Fin names) (weight : ℝ) : (updateNameMinimum table idx weight).cost≤5 := by
  cases h:table idx <;> simp [updateNameMinimum,Comp.bind_cost',Comp.emit_val,Comp.emit_cost,
    h,Comp.realLe_cost]

/-- Proof-only specification of the minimum of used physical macro names. -/
noncomputable def storedNameMinimum {vertices edges names : ℕ} :
    List (StoredOuterEdge vertices edges names)→Fin names→Option ℝ
  | [],_=>none
  | edge::rest,idx=>
      if edge.macroFlag=true ∧ edge.name=some idx then
        insertNameMinimum edge.weight (storedNameMinimum rest idx)
      else storedNameMinimum rest idx

/-- One linear pass computes one optional minimum register per dictionary name;
only actual returned macro flags, name pointers and physical weights are read. -/
noncomputable def buildStoredNameMinima {vertices edges names : ℕ} :
    List (StoredOuterEdge vertices edges names)→Comp (Fin names→Option ℝ)
  | []=>Comp.emitN .arrayWrite names (fun _=>none)
  | edge::rest=>
      Comp.bind (buildStoredNameMinima rest) fun table=>
      Comp.bind (Comp.emit .arrayRead edge.macroFlag) fun macroFlag=>
      Comp.bind (Comp.emit .branch macroFlag) fun macroFlag=>
        if macroFlag then
          Comp.bind (Comp.emit .arrayRead edge.name) fun name=>
          Comp.bind (Comp.emit .branch name.isSome) fun _=>
            match name with
            | none=>Comp.pure table
            | some idx=>Comp.bind (Comp.emit .arrayRead edge.weight) fun weight=>updateNameMinimum table idx weight
        else Comp.pure table

@[simp] theorem buildStoredNameMinima_val {vertices edges names : ℕ}
    (records : List (StoredOuterEdge vertices edges names)) (idx : Fin names) :
    (buildStoredNameMinima records).val idx=storedNameMinimum records idx := by
  induction records with
  | nil=>rfl
  | cons edge rest ih=>
    simp only [buildStoredNameMinima,Comp.bind_val',Comp.emit_val]
    cases hm:edge.macroFlag with
    | false=>simp [hm,Comp.pure_val,storedNameMinimum,ih]
    | true=>
      simp only [hm,↓reduceIte,Comp.bind_val',Comp.emit_val]
      cases hn:edge.name with
      | none=>simp [hn,Comp.pure_val,storedNameMinimum,hm,ih]
      | some j=>
        simp only [hn,Comp.bind_val',Comp.emit_val,updateNameMinimum_val]
        by_cases he:idx=j
        · subst j;simp [storedNameMinimum,hm,hn,ih]
        · simp [Function.update_of_ne he,storedNameMinimum,hm,hn,Ne.symm he,ih]

theorem buildStoredNameMinima_cost {vertices edges names : ℕ}
    (records : List (StoredOuterEdge vertices edges names)) :
    (buildStoredNameMinima records).cost≤names+10*records.length := by
  induction records with
  | nil=>simp [buildStoredNameMinima]
  | cons edge rest ih=>
    simp only [buildStoredNameMinima,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
    cases hm:edge.macroFlag with
    | false=>simp only [hm,Bool.false_eq_true,↓reduceIte,Comp.pure_cost,List.length_cons];omega
    | true=>
      simp only [hm,↓reduceIte,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
      cases hn:edge.name with
      | none=>simp only [hn,Comp.pure_cost,List.length_cons];omega
      | some idx=>
        have hu:=updateNameMinimum_cost (buildStoredNameMinima rest).val idx edge.weight
        simp only [hn,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
        omega
end SSSP.Outer
