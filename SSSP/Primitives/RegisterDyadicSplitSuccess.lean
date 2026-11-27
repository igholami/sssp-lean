import SSSP.Primitives.RegisterDyadicSplit
import SSSP.Primitives.SFMComponentRebuildSuccess
import SSSP.Primitives.SFMComponentPrefixGrowth
import SSSP.Primitives.SFMComponentCapacityFrame
import SSSP.Primitives.SFMComponentRebuildCost

/-! The two actual descriptor rebuilds of a proper split fit the retained
reservation and succeed. The trace bound includes both rebuilds, dispatches,
recursive calls and the stored cut flag. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 2400000
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem performRegisteredSplit_success_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position owner : Fin slots)
    (high : Fin (slots+1)) (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+2*(2*height+1) ≤ state.arenaCapacity)
    (leftNonempty : owner.val < position.val) (rightNonempty : position.val < high.val)
    (starts : base ≤ owner.val) (ends : high.val ≤ base+2^height) :
    (∃ finished,(state.performRegisteredSplit position owner high root fuel tree fuel_eq clipLower clipUpper).val=some finished) ∧
    (state.performRegisteredSplit position owner high root fuel tree fuel_eq clipLower clipUpper).cost ≤
      1100*height+124*(clipUpper-clipLower)+489 := by
  let cut : Fin (slots+1) := ⟨position.val,by omega⟩
  have firstSpace : state.arena.contents.table.written+(2*height+1) ≤ state.arenaCapacity := by omega
  obtain ⟨left,leftRun⟩ := state.rebuildComponent_success owner cut root fuel tree fuel_eq clipLower clipUpper
    firstSpace leftNonempty starts (by change position.val ≤ base+2^height;omega)
  have layout := state.rebuildComponent_routing owner cut root fuel tree fuel_eq clipLower clipUpper left leftRun
  let leftRoot := RegisterDyadicLayout.castNode layout root
  have leftTree : left.layout.routing.CompleteTree leftRoot base height :=
    RegisterDyadicLayout.castNode_tree layout root base height tree
  have growth := state.rebuildComponent_prefix_growth owner cut root fuel tree fuel_eq clipLower clipUpper firstSpace left leftRun
  have capacityEq := state.rebuildComponent_arenaCapacity owner cut root fuel tree fuel_eq clipLower clipUpper left leftRun
  have secondSpace : left.arena.contents.table.written+(2*height+1) ≤ left.arenaCapacity := by omega
  obtain ⟨right,rightRun⟩ := left.rebuildComponent_success position high leftRoot fuel leftTree fuel_eq clipLower clipUpper
    secondSpace rightNonempty (by omega) ends
  have firstBudget := state.rebuildComponent_cost owner cut root fuel tree fuel_eq clipLower clipUpper firstSpace
  have secondBudget := left.rebuildComponent_cost position high leftRoot fuel leftTree fuel_eq clipLower clipUpper secondSpace
  have firstFound : (Comp.invoke fun _=>state.rebuildComponent owner ⟨position.val,by omega⟩ root fuel tree fuel_eq clipLower clipUpper).val=some left := by
    simpa only [Comp.invoke_val,cut] using leftRun
  have secondFound : (Comp.invoke fun _=>left.rebuildComponent position high leftRoot fuel leftTree fuel_eq clipLower clipUpper).val=some right := by
    simpa only [Comp.invoke_val] using rightRun
  have finishValue : (left.finishRegisteredSplit position high leftRoot fuel leftTree fuel_eq clipLower clipUpper).val=
      some (right.markCut position).val := by
    unfold finishRegisteredSplit
    rw [bindRegisteredOption_val_of_some _ _ right secondFound]
    simp only [Comp.bind_val',Comp.invoke_val,Comp.pure_val]
  have finishCost : (left.finishRegisteredSplit position high leftRoot fuel leftTree fuel_eq clipLower clipUpper).cost=
      (left.rebuildComponent position high leftRoot fuel leftTree fuel_eq clipLower clipUpper).cost+7 := by
    unfold finishRegisteredSplit
    rw [bindRegisteredOption_cost_of_some _ _ right secondFound]
    simp only [Comp.invoke_cost,Comp.bind_cost',Comp.invoke_val,markCut_cost,Comp.pure_cost]
    omega
  constructor
  · refine ⟨(right.markCut position).val,?_⟩
    unfold performRegisteredSplit
    rw [bindRegisteredOption_val_of_some _ _ left firstFound]
    simpa only [splitRegisteredFromLeft] using finishValue
  · unfold performRegisteredSplit
    rw [bindRegisteredOption_cost_of_some _ _ left firstFound]
    dsimp only [splitRegisteredFromLeft]
    change (Comp.invoke fun _=>state.rebuildComponent owner cut root fuel tree fuel_eq clipLower clipUpper).cost+1+
      (left.finishRegisteredSplit position high leftRoot fuel leftTree fuel_eq clipLower clipUpper).cost ≤ _
    rw [Comp.invoke_cost,finishCost]
    omega

end RegisterDyadicState
end SSSP.Primitives
