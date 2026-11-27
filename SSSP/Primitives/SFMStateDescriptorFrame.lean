import SSSP.Primitives.SFMStateDescriptorCorrectness

/-! A successful actual append mutates only its descriptor arena, independently
of whether a caller has established a sufficient-space precondition. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem appendDescriptor_frame {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (root : Fin state.layout.nodes) (lower upper fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.appendDescriptor id root lower upper fuel tree fuel_eq).val=some updated) :
    ArenaOnlyUpdate state updated := by
  unfold appendDescriptor at run
  simp only [Comp.bindCertified_val] at run
  split at run
  · simp only [Comp.pure_val,reduceCtorEq] at run
  · simp only [Comp.bindCertified_val,Comp.pure_val] at run
    cases run
    exact ⟨_,_,_,_,rfl⟩

end RegisterDyadicState
end SSSP.Primitives
