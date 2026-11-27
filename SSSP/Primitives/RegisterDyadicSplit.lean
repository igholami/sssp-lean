import SSSP.Primitives.SFMComponentRebuildRouting
import SSSP.Primitives.SFMLayoutTransport
import SSSP.Primitives.SFMStoredCutFlag
import SSSP.Primitives.RegisterOptionDispatch

/-! Physical dyadic split. Both replacement descriptors are rebuilt from the
retained routing root. Only nodes exposed inside the old straddling interval
are rescanned. At an existing node boundary the scan interval is empty.
No mathematical interval decomposition or node choice is executed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

/-- The second rebuild and final cut store form an inline instruction block.
Keeping this block named also lets proofs check its layout frame against an
abstract incoming state, without normalizing the first rebuild's execution. -/
@[inline] noncomputable def finishRegisteredSplit {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (left : RegisterDyadicState capacity slots k live) (position : Fin slots)
    (high : Fin (slots+1)) (root : Fin left.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : left.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ) : Comp (Option (RegisterDyadicState capacity slots k live)) :=
  bindRegisteredOption (Comp.invoke fun _=>left.rebuildComponent position high root fuel tree fuel_eq clipLower clipUpper)
    (fun right _=>Comp.bind (Comp.invoke fun _=>right.markCut position) fun marked=>Comp.pure (some marked))

/-- Inline continuation after a successful first rebuild. Its proof argument
only transports the retained root's type; it is erased from execution. -/
@[inline] noncomputable def splitRegisteredFromLeft {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state left : RegisterDyadicState capacity slots k live) (position owner : Fin slots)
    (high : Fin (slots+1)) (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (leftRun : (state.rebuildComponent owner ⟨position.val,by omega⟩ root fuel tree fuel_eq clipLower clipUpper).val=some left) :
    Comp (Option (RegisterDyadicState capacity slots k live)) := by
  have layout:=state.rebuildComponent_routing owner ⟨position.val,by omega⟩ root fuel tree fuel_eq clipLower clipUpper left leftRun
  let leftRoot:=RegisterDyadicLayout.castNode layout root
  have leftTree : left.layout.routing.CompleteTree leftRoot base height:=
    RegisterDyadicLayout.castNode_tree layout root base height tree
  exact left.finishRegisteredSplit position high leftRoot fuel leftTree fuel_eq clipLower clipUpper

@[inline] noncomputable def performRegisteredSplit {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position owner : Fin slots)
    (high : Fin (slots+1)) (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ) : Comp (Option (RegisterDyadicState capacity slots k live)) :=
  bindRegisteredOption
    (Comp.invoke fun _=>state.rebuildComponent owner ⟨position.val,by omega⟩ root fuel tree fuel_eq clipLower clipUpper)
    (fun left firstRun=>state.splitRegisteredFromLeft left position owner high root fuel tree fuel_eq clipLower clipUpper
      (by simpa only [Comp.invoke_val] using firstRun))

noncomputable def splitRegistered {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots)
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1) :
    Comp (Option (RegisterDyadicState capacity slots k live)) :=
  Comp.bind (Comp.wordEq position.val 0) fun zero =>
  Comp.bind (Comp.branchValue zero) fun chosen =>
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
