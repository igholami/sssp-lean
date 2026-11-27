import SSSP.Primitives.RegisterDyadicSplit

/-! Exact returned states and traces for the two legitimate no-op split cases. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem splitRegistered_zero {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots)
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (zero : position.val=0) :
    (state.splitRegistered position root fuel tree fuel_eq).val=some state ∧
      (state.splitRegistered position root fuel tree fuel_eq).cost=2 := by
  simp only [splitRegistered,Comp.bind_val',Comp.wordEq_val,Comp.branchValue_val,zero,
    decide_true,ite_true,Comp.pure_val,Comp.bind_cost',Comp.wordEq_cost,Comp.branchValue_cost,
    Comp.pure_cost]
  trivial

theorem splitRegistered_existing {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots)
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (positive : position.val≠0)
    (cut : state.cutFlag.cells[position.val]'(by rw [state.cutFlag.size_eq];exact position.isLt)=true) :
    (state.splitRegistered position root fuel tree fuel_eq).val=some state ∧
      (state.splitRegistered position root fuel tree fuel_eq).cost=8 := by
  simp only [splitRegistered,Comp.bind_val',Comp.wordEq_val,Comp.branchValue_val,
    decide_eq_false positive,Bool.false_eq_true,ite_false,Comp.invoke_val,
    readRetainedScalar_val,cut,ite_true,Comp.pure_val,Comp.bind_cost',Comp.wordEq_cost,
    Comp.branchValue_cost,Comp.invoke_cost,readRetainedScalar_cost,Comp.pure_cost]
  trivial

end RegisterDyadicState
end SSSP.Primitives
