import SSSP.Primitives.SFMStateDescriptor

/-! Counted descriptor traversal plus its actual endpoint stores. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem appendDescriptor_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (root : Fin state.layout.nodes) (lower upper fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1) :
    (state.appendDescriptor id root lower upper fuel tree fuel_eq).cost≤280*height+49 := by
  have traversal := buildRegisterDescriptor_cost state.layout.routing lower upper height root base tree state.arena.contents
  rw [appendDescriptor]
  simp only [Comp.bindCertified_cost,Comp.wordAdd_cost,Comp.invoke_cost,Comp.branchValue_cost]
  split
  · simp only [Comp.pure_cost]
    rw [fuel_eq]
    omega
  · simp only [Comp.bindCertified_cost,Comp.wordAdd_cost,RegisterDescriptorArena.store_cost,Comp.pure_cost]
    rw [fuel_eq]
    omega

end RegisterDyadicState
end SSSP.Primitives
