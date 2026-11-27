import SSSP.Model.ControlPrimitives

/-! Register-level maximum-weight/minimum-original-ID comparison for the
paper's canonical corridor cut edge. No real subtraction or multiplication. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model

@[inline] noncomputable def preferCorridorRight (leftWeight rightWeight : ℝ) (leftID rightID : ℕ) : Comp Bool :=
  Comp.bind (Comp.realLe leftWeight rightWeight) fun le=>
  Comp.bind (Comp.branchValue le) fun takeRight=>
    if takeRight then
      Comp.bind (Comp.realLe rightWeight leftWeight) fun ge=>
      Comp.bind (Comp.branchValue ge) fun tied=>
        if tied then Comp.emit .wordCmp (decide (rightID≤leftID))
        else Comp.emit .wordCmp (decide (0=0))
    else Comp.emit .wordCmp (decide (0=1))

 theorem preferCorridorRight_cost (leftWeight rightWeight : ℝ) (leftID rightID : ℕ) :
    (preferCorridorRight leftWeight rightWeight leftID rightID).cost≤5 :=by
  unfold preferCorridorRight
  simp only [Comp.bind_cost',Comp.realLe_cost,Comp.branchValue_cost]
  split
  · simp only [Comp.bind_cost',Comp.realLe_cost,Comp.branchValue_cost]
    split <;> simp only [Comp.emit_cost] <;> omega
  · simp only [Comp.emit_cost];omega

 theorem preferCorridorRight_val (leftWeight rightWeight : ℝ) (leftID rightID : ℕ) :
    (preferCorridorRight leftWeight rightWeight leftID rightID).val=true ↔
      leftWeight<rightWeight ∨ leftWeight=rightWeight ∧rightID≤leftID :=by
  unfold preferCorridorRight
  simp only [Comp.bind_val',Comp.realLe,Comp.branchValue_val,Comp.emit_val]
  by_cases le : leftWeight≤rightWeight
  · simp only [le,decide_true,↓reduceIte]
    by_cases ge : rightWeight≤leftWeight
    · have same : leftWeight=rightWeight:=le_antisymm le ge
      simp [ge,same]
    · have strict : leftWeight<rightWeight:=lt_of_not_ge ge
      simp [ge,strict]
  · have neq : leftWeight≠rightWeight:=ne_of_gt (lt_of_not_ge le)
    simp [le,neq,not_lt_of_ge (le_of_lt (lt_of_not_ge le))]

end SSSP.Local
