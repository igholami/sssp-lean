import SSSP.Model.ControlPrimitives

/-! Counted word minimum used to clip the final packed component. The selected
word is copied into the returned register after the actual comparison/branch. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

@[inline] def packedWordMin (left right : ℕ) : Comp ℕ :=
  Comp.bind (Comp.wordLe left right) fun test=>
  Comp.bind (Comp.branchValue test) fun chosen=>
    if chosen then Comp.wordAdd left 0 else Comp.wordAdd right 0

theorem packedWordMin_val (left right : ℕ) : (packedWordMin left right).val=min left right := by
  by_cases small : left≤right
  · simp only [packedWordMin,Comp.bind_val',Comp.wordLe_val,Comp.branchValue_val,
      decide_eq_true small,ite_true,Comp.wordAdd_val,Nat.add_zero,min_eq_left small]
  · simp only [packedWordMin,Comp.bind_val',Comp.wordLe_val,Comp.branchValue_val,
      decide_eq_false small,Bool.false_eq_true,ite_false,Comp.wordAdd_val,Nat.add_zero,min_eq_right (by omega : right≤left)]

theorem packedWordMin_cost (left right : ℕ) : (packedWordMin left right).cost=3 := by
  simp only [packedWordMin,Comp.bind_cost',Comp.wordLe_cost,Comp.branchValue_cost]
  split <;> simp only [Comp.wordAdd_cost]

end SSSP.Primitives
