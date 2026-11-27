import SSSP.Primitives.RegisterDyadicSplit

/-! Splits inside one packed component. Both component boundaries come from
retained routing metadata. Boundary calls return immediately, including an
end boundary that lies inside the global key array of another component. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

noncomputable def splitRegisteredWithin {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots)
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (lowerWord upperWord : ℕ) :
    Comp (Option (RegisterDyadicState capacity slots k live)) :=
  Comp.bind (Comp.wordLe position.val lowerWord) fun before =>
  Comp.bind (Comp.branchValue before) fun chosen =>
    if chosen then Comp.pure (some state) else
      Comp.bind (Comp.wordLe upperWord position.val) fun after =>
      Comp.bind (Comp.branchValue after) fun chosen =>
        if chosen then Comp.pure (some state) else
          Comp.bind (Comp.invoke fun _=>readRetainedScalar state.cutFlag state.cutFlag_owned position) fun cut =>
          Comp.bind (Comp.branchValue cut) fun chosen =>
            if chosen then Comp.pure (some state) else
              Comp.bind (Comp.invoke fun _=>state.nodeOf.read position) fun node =>
              Comp.bind (Comp.invoke fun _=>state.nodeOwner.read node) fun owner =>
              Comp.bind (Comp.invoke fun _=>state.descriptorHigh.read owner) fun high =>
              Comp.bind (Comp.invoke fun _=>state.layout.lower.read node) fun lower =>
              Comp.bind (Comp.invoke fun _=>state.layout.upper.read node) fun upper =>
              Comp.bind (Comp.wordLt lower.val position.val) fun straddles =>
              Comp.bind (Comp.branchValue straddles) fun chosen =>
                if chosen then state.performRegisteredSplit position owner high root fuel tree fuel_eq lower.val upper.val
                else state.performRegisteredSplit position owner high root fuel tree fuel_eq lower.val lower.val


end RegisterDyadicState
end SSSP.Primitives
