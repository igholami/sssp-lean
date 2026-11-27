import SSSP.Primitives.SFMComponentRebuild

/-! Complete physical initialization of one packed dyadic component. The
input frame already owns scalar storage and a populated routing tree. The
actual appended prefix is refreshed and folded, then its cache is installed;
no phase discards its computed arrays in favor of a semantic construction.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

noncomputable def initializeComponent {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1) :
    Comp (Option (RegisterDyadicState capacity slots k live)) :=
  state.rebuildComponent id high root fuel tree fuel_eq id.val high.val

end RegisterDyadicState
end SSSP.Primitives
